"""
Calls the production routines of cert/verified_g4j.py through their interfaces only (V4_core, single_cell,
r_grid_geom), for comparisons on small grids.  No production routine body is read or copied.

  python3 -I -B prod_iface.py core <kappa> <c> <n> <q> <s> [<r_first> <r_last> <ratio>]
  python3 -I -B prod_iface.py edges <r_first> <r_last> <ratio>

Run with NUMBA_CACHE_DIR set to a folder of explore/independent_checks/W, so that the compiled code of the
production modules is cached there and nothing is written into cert/.
"""
import os, sys, time, json
HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.normpath(os.path.join(HERE, "..", "..", "..", "cert"))
assert os.environ.get("NUMBA_CACHE_DIR", "").startswith(HERE), "set NUMBA_CACHE_DIR inside the W folder"
sys.path.insert(0, CERT)
import numpy as np
import numba
from verified_g4j import V4_core, r_grid_geom, single_cell

numba.set_parallel_chunksize(1)


def prod_edges(rf, rl, ratio):
    return np.asarray(r_grid_geom(rf, rl, ratio), dtype=np.float64)


def prod_core(kappa, c, n, q, s, edges=None):
    if edges is None:
        re, rmode = np.array([0.0, 1.0]), 0
    else:
        re, rmode = np.asarray(edges, dtype=np.float64), 1
    t0 = time.time()
    v, info = V4_core(kappa, c, n, q, s, re, rmode, 1000)
    return float(v), [int(x) for x in info], time.time() - t0


def prod_cell(kappa, c, n, q, s, i, j, k, l, a, b, a2, b2, edges=None):
    if edges is None:
        re, rmode = np.array([0.0, 1.0]), 0
    else:
        re, rmode = np.asarray(edges, dtype=np.float64), 1
    dbg = np.zeros(8)
    val, N = single_cell(kappa, c, n, q, s, i, j, k, l, a, b, a2, b2, re, rmode, 1000, dbg)
    return float(val), int(N), [float(x) for x in dbg]


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[0] == "edges":
        e = prod_edges(float(a[1]), float(a[2]), float(a[3]))
        print(json.dumps({"n_edges": len(e), "hex": [float(x).hex() for x in e]}))
    elif a[0] == "core":
        kappa, c, n, q, s = float(a[1]), float(a[2]), int(a[3]), int(a[4]), int(a[5])
        edges = prod_edges(float(a[6]), float(a[7]), float(a[8])) if len(a) > 6 else None
        v, info, sec = prod_core(kappa, c, n, q, s, edges)
        print(json.dumps({"kappa": kappa, "c": c, "n": n, "q": q, "s": s, "rmode": 0 if edges is None else 1,
                          "intervals": 0 if edges is None else len(edges) - 1, "value": repr(v),
                          "value_hex": v.hex(), "info": info, "seconds": round(sec, 2)}), flush=True)
