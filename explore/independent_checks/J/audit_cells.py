"""
Cell audit of the production cell routine G_upper (cert/verified.py; only its interface is used:
G_upper(k, s_min, s_max, t_min, t_max, rho_lo, rho_hi) = upper bound of P(d_k(o)>s, d_k(u)>t) over the box).

For random cells (i, j) of a grid of the routine J_upper (rho_i = 6i/M, sigma_j = j/K) the script builds the outer
box of the cell with the directed rounding of jind.py and compares
  gp = production G_upper(box),
  gu = jind.cell_upper(box)                (upper bound of the Proposition 5.3 value at the box corners),
  gb = jind.gbar_lo(...)                   (lower bound of the exact Proposition 5.3 value Gbar_ij at the exact corners),
  ge = exact G(s,t;rho) at random points of the cell, with mpmath at 40 digits (first n_mp cells only).
An error is gp < gb or gp < ge: then the production cell value is below the exact cell value of Proposition 5.3,
or below the exact integrand.  The script also reports the relative differences (gp - gu)/gu.
usage: python3 audit_cells.py <k> <kappa> <c> <kexp> <n_cells> <n_mp> [seed]
"""
import os, sys, time
import numpy as np
import mpmath as mp
from numba import njit
HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.normpath(os.path.join(HERE, '..', '..', '..', 'cert'))
assert os.environ.get('NUMBA_CACHE_DIR') and os.environ.get('PYTHONDONTWRITEBYTECODE') == '1'
sys.dont_write_bytecode = True
sys.path.insert(0, CERT)
from verified import G_upper
sys.path.pop(0)
import jind
from jind import ru, rd, a_bounds

mp.mp.dps = 40


@njit(error_model='numpy')
def box_full(kappa, c, r0, r1, sg0, sg1):
    """enclosures of the exact corners s- = a(r0) sg0, s+ = a(r1) sg1, t- = a(r0)(1-sg1), t+ = a(r1)(1-sg0)"""
    a0l, a0h = a_bounds(r0, kappa, c)
    a1l, a1h = a_bounds(r1, kappa, c)
    sml = max(rd(a0l * sg0), 0.0); smh = ru(a0h * sg0)
    spl = max(rd(a1l * sg1), 0.0); sph = ru(a1h * sg1)
    tml = max(rd(a0l * (1.0 - sg1)), 0.0); tmh = ru(a0h * (1.0 - sg1))
    tpl = max(rd(a1l * (1.0 - sg0)), 0.0); tph = ru(a1h * (1.0 - sg0))
    return sml, smh, spl, sph, tml, tmh, tpl, tph


def lens_mp(S, T, R):
    if S == 0 or T == 0:
        return mp.mpf(0)
    if R >= S + T:
        return mp.mpf(0)
    if R <= abs(S - T):
        return mp.pi * min(S, T) ** 2
    x1 = (R * R + S * S - T * T) / (2 * R * S)
    x2 = (R * R + T * T - S * S) / (2 * R * T)
    h = (S + T - R) * (R + S - T) * (R - S + T) * (R + S + T)
    return S * S * mp.acos(x1) + T * T * mp.acos(x2) - mp.sqrt(h) / 2


def G_point(k, s, t, rho):
    lam = lens_mp(s, t, rho)
    A1 = max(mp.pi * s ** 2 - lam, 0)
    A2 = max(mp.pi * t ** 2 - lam, 0)
    n1 = k - 1 - (1 if s > rho else 0)
    n2 = k - 1 - (1 if t > rho else 0)
    tot = mp.mpf(0)
    for m in range(k):
        if n1 - m < 0 or n2 - m < 0:
            continue
        q1 = sum(A1 ** l / mp.factorial(l) for l in range(n1 - m + 1))
        q2 = sum(A2 ** l / mp.factorial(l) for l in range(n2 - m + 1))
        tot += lam ** m / mp.factorial(m) * q1 * q2
    return mp.exp(-(lam + A1 + A2)) * tot


k = int(sys.argv[1]); kappa = float(sys.argv[2]); c = float(sys.argv[3]); kexp = int(sys.argv[4])
ncell = int(sys.argv[5]); nmp = int(sys.argv[6]); seed = int(sys.argv[7]) if len(sys.argv) > 7 else 1
M = 3 << kexp; K = 1 << (kexp + 1)
rng = np.random.default_rng(seed)
t0 = time.time()
n_err_b = n_err_e = 0
rel = []
worst_low = (np.inf, None)
n_tiny = 0
for q in range(ncell):
    if q % 2 == 0:          # uniform over the grid
        i = int(rng.integers(1, M + 1)); j = int(rng.integers(1, K + 1))
    else:                   # the part with rho <= 2.5 and 0.05 <= sigma <= 0.95, where the integrand is not small
        i = int(rng.integers(1, int(M * 2.5 / 6) + 1)); j = int(rng.integers(int(0.05 * K) + 1, int(0.95 * K) + 1))
    r0 = (i - 1) * (6.0 / M); r1 = i * (6.0 / M)
    sg0 = (j - 1) / K; sg1 = j / K
    sml, smh, spl, sph, tml, tmh, tpl, tph = box_full(kappa, c, r0, r1, sg0, sg1)
    gp = G_upper(k, sml, sph, tml, tph, r0, r1)
    gu = jind.cell_upper(k, sml, sph, tml, tph, r0, r1)
    gb = jind.gbar_lo(k, sml, smh, spl, sph, tml, tmh, tpl, tph, r0, r1)
    if gp < gb:
        n_err_b += 1
        if n_err_b <= 20:
            print("ERROR production below the exact cell value:", (i, j), gp, gb, gu, flush=True)
    if gu > 1e-12:
        rel.append((gp - gu) / gu)
        d = (gp - gb) / gb if gb > 0 else np.inf
        if d < worst_low[0]:
            worst_low = (d, (i, j, gp, gb, gu))
    else:
        n_tiny += 1
    if q < nmp:
        kap, cc = mp.mpf(kappa), mp.mpf(c)
        for _ in range(2):
            rr = mp.mpf(r0) + (mp.mpf(r1) - mp.mpf(r0)) * mp.mpf(float(rng.random()))
            ss = mp.mpf(sg0) + (mp.mpf(sg1) - mp.mpf(sg0)) * mp.mpf(float(rng.random()))
            a = (rr - cc) / kap
            ge = G_point(k, a * ss, a * (1 - ss), rr)
            if mp.mpf(gp) < ge:
                n_err_e += 1
                print("ERROR production below the exact integrand:", (i, j), gp, float(ge), flush=True)
rel = np.array(rel)
print(f"audit k={k} kappa={kappa!r} c={c!r} grid={M}x{K}: {ncell} cells ({n_tiny} with jind cell value <= 1e-12), "
      f"{min(ncell, nmp)} cells with 2 exact points each; production below the exact cell value: {n_err_b}, "
      f"below the exact integrand: {n_err_e}; (prod - jind)/jind over {rel.size} cells: min {rel.min():.3e} "
      f"median {np.median(rel):.3e} max {rel.max():.3e}; smallest (prod - exact lower)/exact lower {worst_low[0]:.3e} "
      f"at {worst_low[1]}; {time.time() - t0:.0f} s", flush=True)
sys.exit(1 if n_err_b or n_err_e else 0)
