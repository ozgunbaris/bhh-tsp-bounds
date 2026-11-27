"""Fixed computation for the rounding-direction test (test_mutation.py): imports the module given on the command
line (a copy of aoverified.py, possibly with one rounding step replaced by a much larger step in the same
direction) and prints every output with its direction: 'lo' outputs must not increase and 'hi' outputs must not
decrease when a correctly directed step is enlarged.

usage: python3 mut_harness.py module_dir module_name
"""
import sys
import importlib
import json
import numpy as np

sys.path.insert(0, sys.argv[1])
sys.path.insert(1, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
M = importlib.import_module(sys.argv[2])
from aogrid import vtable  # noqa: E402
from fractions import Fraction as Fr  # noqa: E402

out = []


def put(x, d):
    out.append((float(x).hex(), d))


SH = 262144
EPS = 1024
# lens: empty, containment both ways, generic
for d30, r30, v30 in ((5 * 2 ** 30, 2 ** 30, 2 ** 29), (2 ** 20, 3 * 2 ** 30, 2 ** 29), (2 ** 20, 2 ** 28, 2 ** 30),
                      (int(1.3 * 2 ** 30), int(0.9 * 2 ** 30), int(0.7 * 2 ** 30)),
                      (int(0.4 * 2 ** 30), int(1.1 * 2 ** 30), int(0.95 * 2 ** 30))):
    lo, hi = M.lens_enc30(d30, r30, v30)
    put(lo, 'lo'); put(hi, 'hi')
# corners: orders, ties, partner inside, nmax 1 and 2, no partner, infinite
rng = np.random.default_rng(7)
for it in range(40):
    ka = int(rng.integers(0, 6000)) // 16 * 16 if it % 5 else 0
    kb = int(rng.integers(0, 8000)) // 16 * 16
    kc = int(rng.integers(500, 10000)) // 16 * 16
    if it % 7 == 0:
        kb = ka
    if it % 9 == 0:
        kc = kb
    d30 = int(rng.integers(100, 9000)) // 16 * 16 * SH + EPS
    v30 = int(rng.integers(0, 3 * 2 ** 30))
    if it % 6 == 0:
        v30 = d30
    lo, hi = M.corner_full_v(ka, kb, kc, d30, v30, it % 4 != 0)
    put(lo, 'lo'); put(hi, 'hi')
for q in ((0.3, 1.2, 0.5, 0.6, 0.1, 0.2), (1.0, 1.0, 0.0, 0.0, 0.0, 0.0)):
    el, eh, gl, gh = M.exp_union(q[0], q[0], q[1], q[1] * (1 + 1e-15), q[2], q[2] * (1 + 1e-15), True)
    put(el, 'lo'); put(eh, 'hi'); put(gl, 'lo'); put(gh, 'hi')
# cell probabilities: interleaved and open cells
A = np.array([0, 1024, 2048, 3072, 4096, M.INFK], np.int64)
B = np.array([512, 1536, 2560, 3584, 4608, 5632], np.int64)
S = np.array([1024, 2048, 3072, 4096, 5120, 6144, M.INFK], np.int64)
mask = np.ones((5, 5, 6), np.bool_)
Plo, Phi = M.cell_probs_v(A, B, S, mask)
for x in Plo.ravel():
    put(x, 'lo')
for x in Phi.ravel():
    put(x, 'hi')
# level sums on a small partition with shared corners, two D_o cells
h_u = 64
A = np.array([2048, 2304, 2560, 2816], np.int64)
B = np.array([2304, 2560, 2816, 3072], np.int64)
S = np.array([3072, 3328, 3584], np.int64)
P2lo, _ = M.cell_probs_v(A, B, S, np.ones((3, 3, 2), np.bool_))
cand = np.zeros((3, 3, 2), np.bool_)
for i in range(3):
    for j in range(3):
        for k in range(2):
            cand[i, j, k] = A[i] < B[j + 1] and B[j] < S[k + 1]
t = Fr(1, 64)
dcut = np.array([3584 + 8 * 64, 3840 + 8 * 64], np.int64)
Fv = vtable(t, h_u, int(dcut.max() // h_u) + 2)
E = M.level_E_v(Fv, h_u, h_u, A, B, S, cand, dcut)
for x in E[cand]:
    put(x, 'hi')
Tk = np.array([M.tail_hi(dcut[0] / 4096, 3.9, 0.54), M.tail_hi(dcut[1] / 4096, 4.1, 0.54)])
for x in Tk:
    put(x, 'hi')
put(M.tail_hi(2.5, 0.7, 0.54), 'hi')
# level value: scale P so that some cells are positive and some are not
bj, npos, pos = M.level_value_v(P2lo * 3.0, E, Tk, cand)
put(bj, 'lo')
put(M.add_level(1e-4, 1.0 / 128, bj), 'lo')
print(json.dumps(out))
