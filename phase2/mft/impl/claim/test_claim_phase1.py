"""
Test (1) of task C1: with the new rules switched to the phase-1 rule (mode 0 of verified_claim.claim_lower), the
claim code reproduces the phase-1 verified M of verified_deg.M_lower (the unchanged phase-1 code, SHA-256 59bc8a7f...)
bit for bit.

  (a) the 8 runs of regress_deg.py (small grids, both sets of constants, whole lists and ranges of first squares):
      value, evaluated and positive cell events and completion counts equal;
  (b) the 24 single cells of regress_deg.py and 2,000 further random cells: claim_cell(mode 0) equals single_cell in
      value, radii and count limits;
  (c) the production grid of phase 1 (kappa = 0.54, c = -0.08, h = 2^-6, 60 level cells of 0.005 up to 0.3, tstep 0.005)
      on the ranges of two first squares that start at the indices given on the command line (default 5000 6400):
      value and events equal for each range.  The phase-1 run logged only ranges of 230 to 1,305 first squares (cert/results/merge_terms_log.txt,
      27,550 to 65,329 CPU seconds each on mlds-deepdish5), which are too long for the Mac; the G2 job of
      make_job_claim.py repeats the range 5223..6527 in mode 0 on the cluster and compares it with the logged value
      8.04934735020575e-05.

Usage: python3 test_claim_phase1.py [ia ...]
"""
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
import verified_deg as V
import verified_claim as VC

bad = 0


def fail(msg):
    global bad
    bad += 1
    print("FAIL " + msg, flush=True)


t0 = time.time()
# (a)
runs = [
    (0.5, 0.0, 2, 0.02, 0.3, 0.0, 0, -1),
    (0.5, 0.0, 3, 0.01, 0.3, 0.0, 0, -1),
    (0.5, 0.0, 4, 0.02, 0.3, 0.0, 100, 160),
    (0.5, 0.0, 5, 0.02, 0.2, 0.0, 700, 712),
    (0.54, -0.08, 2, 0.02, 0.3, 0.02, 0, -1),
    (0.54, -0.08, 3, 0.02, 0.3, 0.02, 0, -1),
    (0.54, -0.08, 4, 0.02, 0.3, 0.04, 200, 240),
    (0.55, -0.12, 3, 0.02, 0.3, 0.03, 0, -1),
]
for (kappa, c, k, zs, zm, ts, ia0, ia1) in runs:
    n = int(round(zm / zs))
    ze = np.array([i * zs for i in range(n + 1)])
    st = np.zeros(4)
    v = V.M_lower(kappa, c, k, ze, ts, ia0, ia1, st)
    s2 = np.zeros(VC.NSTATS)
    w = VC.claim_lower(0, kappa, c, k, ze, ts, 1, ia0, ia1, s2)
    same = (v == w and st[0] == s2[0] and st[1] == s2[1] and st[2] == s2[2] and st[3] == s2[3])
    print("(a) kappa=%r c=%r k=%d range=%d..%d  M_lower %r  claim_lower(mode 0) %r  events %d/%d positive %d/%d  %s"
          % (kappa, c, k, ia0, ia1, v, w, st[0], s2[0], st[1], s2[1], "equal" if same else "DIFFERENT"), flush=True)
    if not same:
        fail("(a) run %r" % ((kappa, c, k, ia0, ia1),))
# (b)
rng = np.random.default_rng(20261124)
info = np.zeros(13)
boxes = np.zeros((VC.NBOXMAX + 1, 17))
count = 0
tries = 0
ncell = 0
npos = 0
while ncell < 2024 and tries < 400000:
    tries += 1
    cneg = (tries % 2 == 1)
    kappa = 0.54 if cneg else 0.5
    k = 4 + (tries % 4)
    h = 1.0 / (1 << k)
    n = 1 << k
    i1, j1, i2, j2 = (int(x) for x in rng.integers(-n, n, 4))
    a1 = ((i1 + 0.5) * h, (j1 + 0.5) * h)
    a2 = ((i2 + 0.5) * h, (j2 + 0.5) * h)
    z1 = float(int(rng.integers(1, 30))) * 0.01
    if cneg:
        b = int(rng.integers(1, 30))
        D0 = float(V.dn(0.08 / V.up(V.up((2.0 * kappa) * b) * 0.005)))
        D1 = 1e300 if b == 1 else float(V.dn(0.08 / V.up(V.up((2.0 * kappa) * (b - 1)) * 0.005)))
        tsh = float(V.up(0.08 / V.dn(kappa * D0)))
        gm = 1
    else:
        D0 = 0.0; D1 = 1e300; tsh = 0.0; gm = 0
    v = V.single_cell(kappa, a1[0], a1[1], a2[0], a2[1], h, z1, tsh, gm, D0, D1, info)
    w = VC.claim_cell(0, kappa, a1[0], a1[1], a2[0], a2[1], h, z1, tsh, gm, D0, D1, boxes)
    if info[12] < 0:
        continue
    ncell += 1
    st_new = boxes[VC.NBOXMAX, 1]
    same = (v == w) and (st_new == info[12])
    if info[12] == 2:
        for j in range(3):
            if not (boxes[0, 4 + j] == info[j] and boxes[0, 7 + j] == info[3 + j] and boxes[0, 10 + j] == info[6 + j]
                    and boxes[0, 13 + j] == info[9 + j]):
                same = False
    if v > 0:
        npos += 1
    if not same:
        fail("(b) cell kappa=%r h=%r a1=%r a2=%r z1=%r t=%r: %r %r status %r %r" % (kappa, h, a1, a2, z1, tsh, v, w,
                                                                                   info[12], st_new))
print("(b) %d cells (%d with a positive value): value, status, radii and count limits %s" %
      (ncell, npos, "equal" if bad == 0 else "NOT ALL EQUAL"), flush=True)
# (c)
ias = [int(x) for x in sys.argv[1:]] or [5000, 6400]
ze = np.array([i * 0.005 for i in range(61)])
for ia in ias:
    st = np.zeros(4)
    t1 = time.time()
    v = V.M_lower(0.54, -0.08, 6, ze, 0.005, ia, ia + 2, st)
    t2 = time.time()
    s2 = np.zeros(VC.NSTATS)
    w = VC.claim_lower(0, 0.54, -0.08, 6, ze, 0.005, 1, ia, ia + 2, s2)
    t3 = time.time()
    same = v == w and st[0] == s2[0] and st[1] == s2[1] and st[3] == s2[3]
    print("(c) h=2^-6 first squares %d..%d: M_lower %r (%d events, %.0f s)  claim_lower(mode 0) %r (%d events, %.0f s)  %s"
          % (ia, ia + 1, v, st[0], t2 - t1, w, s2[0], t3 - t2, "equal" if same else "DIFFERENT"), flush=True)
    if not same:
        fail("(c) first square %d" % ia)
print("total %.0f s; %s" % (time.time() - t0, "all equal" if bad == 0 else "%d FAILURES" % bad))
sys.exit(1 if bad else 0)
