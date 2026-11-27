"""
Point checks of the independent T3 cell bounds against the exact integrands of ../../exact_mp.py (mpmath, 30 digits).

By Proposition prop:cells3 (with Proposition prop:scale3), for every point (z, zeta) of the cell Z x [zeta_{l-1},
zeta_l] the cell value sum_k Psi^hi_{Z,l,k} is at most F3hi(z, zeta) = sum_k int_{r_min}^inf 2 r^4 P(gamma > x, Q_k,
tau_k >= nu_k) dr, and sum_k Psi^lo_{Z,l,k} is at most F3lo(z, zeta), the same integral over tau_k < nu_k (exact_mp.py,
module docstring).  The script draws random cells of the final grid and random points in them, and for the first
cells also the 8 corners moved inward by 1e-9 of the cell size, and checks fast value <= F - (quadrature error estimate).

  python3 test_exact.py <ncells> <npts> <ncorner_cells> <seed> <out.jsonl>
"""
import os
import sys
import json
import time

HERE = os.path.dirname(os.path.abspath(__file__))
os.environ.setdefault("NUMBA_CACHE_DIR", os.path.join(HERE, "numba_cache"))   # before numba is imported
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.normpath(os.path.join(HERE, "..", "..")))      # T2_T3: exact_mp.py, geom_mp.py
import numpy as np                     # noqa: E402
from mpmath import mp, mpf             # noqa: E402
import exact_mp as E                   # noqa: E402
import t3_cells as TC                  # noqa: E402

ncells, npts, ncorner, seed, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
mp.dps = 30
E.RTOL = mpf(10) ** -10
h = 2.0 ** -9
corners = TC.squares_inside(h)
edges = np.array([i * 0.00125 for i in range(0, 401)])
rng = np.random.default_rng(seed)
fo = open(out, "w")
t0 = time.time()
worst = {"high": (float("inf"), None), "low": (float("inf"), None)}
viol = {"high": 0, "low": 0}
npos = {"high": 0, "low": 0}
npoints = 0
for n in range(ncells):
    q = int(rng.integers(len(corners)))
    iz = int(rng.integers(1, 400))
    ix, ie = int(corners[q, 0]), int(corners[q, 1])
    x0, x1, e0, e1 = ix * h, (ix + 1) * h, ie * h, (ie + 1) * h
    z0, z1 = float(edges[iz]), float(edges[iz + 1])
    fast = {}
    for part, code in (("high", 0), ("low", 1)):
        v, cnt = TC.one_cell(code, ix, ie, h, z0, z1, 0.54, -0.08, 0.04, 0.005)
        fast[part] = float(v)
    pts = [(x0 + h * rng.random(), e0 + h * rng.random(), z0 + (z1 - z0) * rng.random(), "r") for _ in range(npts)]
    if n < ncorner:
        eps = 1e-9
        for a in (x0 + eps * h, x1 - eps * h):
            for b in (e0 + eps * h, e1 - eps * h):
                for zz in (z0 + eps * (z1 - z0), z1 - eps * (z1 - z0)):
                    pts.append((a, b, zz, "c"))
    rec = {"ix": ix, "ie": ie, "iz": iz, "fast": {k: float.hex(v) for k, v in fast.items()}, "pts": []}
    for (xi, eta, zeta, kind) in pts:
        pr = {"xi": xi, "eta": eta, "zeta": zeta, "kind": kind}
        for part, fn in (("high", E.F3hi), ("low", E.F3lo)):
            F, err, per_k = fn(xi, eta, zeta, n=10)
            pr[part] = [mp.nstr(F, 20), mp.nstr(err, 3)]
            if fast[part] > 0:
                npos[part] += 1
                margin = (F - err - mpf(fast[part])) / F if F > 0 else mpf(-1)
                if margin < 0:
                    viol[part] += 1
                if float(margin) < worst[part][0]:
                    worst[part] = (float(margin), (ix, ie, iz, xi, eta, zeta))
        rec["pts"].append(pr)
        npoints += 1
    fo.write(json.dumps(rec) + "\n")
    fo.flush()
    if (n + 1) % 100 == 0:
        print(f"{n + 1}/{ncells} cells, {npoints} points, {time.time() - t0:.0f} s", flush=True)
fo.close()
print(f"{ncells} cells, {npoints} points ({npts} random per cell, corners in {min(ncorner, ncells)} cells), seed {seed}, "
      f"{time.time() - t0:.0f} s", flush=True)
for part in ("high", "low"):
    print(f"[{part}] points with fast value > 0: {npos[part]}; fast value above F - err: {viol[part]}; smallest relative "
          f"margin (F - err - fast)/F = {worst[part][0]:.5f} at (ix, ie, iz, xi, eta, zeta) = {worst[part][1]}", flush=True)
