"""Combined statistics of several audit runs (logs/<tag>.npz written by audit.py).
usage: python3 audit_combine.py <tag> [<tag> ...]"""
import sys
import numpy as np

KAPPA = 0.54
keys = ["part", "IX", "IE", "cell", "ZA", "ZB", "prod", "M", "Xlo", "Xhi"]
data = {k: [] for k in keys}
for tag in sys.argv[1:]:
    z = np.load(f"logs/{tag}.npz")
    for k in keys:
        data[k].append(z[k])
d = {k: np.concatenate(v) for k, v in data.items()}
P = d["prod"][:, 1] * d["prod"][:, 0]
Pd = np.nextafter(P, -np.inf)
M, Xlo, Xhi = d["M"], d["Xlo"], d["Xhi"]
N = len(P)
keyset = set(zip(d["part"].tolist(), d["IX"].tolist(), d["IE"].tolist(), d["cell"].tolist()))
print(f"audited cells {N} (distinct {len(keyset)}), production value missing in {int(np.isnan(P).sum())}")
print(f"errors: production above upper enclosure {int(np.sum(Pd > Xhi))}, independent paper-mode value above upper "
      f"enclosure {int(np.sum(M > Xhi))}, lower enclosure above upper {int(np.sum(Xlo > Xhi))}")
pos = Xhi > 1e-250
r = P[pos] / Xhi[pos]
print(f"cells with Xhi > 1e-250: {int(pos.sum())}; P / Xhi max {r.max():.6f}, 99.9th percentile {np.percentile(r, 99.9):.6f}, "
      f"median {np.median(r):.6f}")
w = (Xhi[pos] - Xlo[pos]) / Xhi[pos]
print(f"relative width (Xhi - Xlo) / Xhi: median {np.median(w):.4e}, 90th percentile {np.percentile(w, 90):.4e}")
big = pos & (M > 1e-13)
rd = (P[big] - M[big]) / M[big]
print(f"(P - M) / M for {int(big.sum())} cells with M > 1e-13: min {rd.min():.3e}, median {np.median(np.abs(rd)):.3e} (absolute), "
      f"max {rd.max():.3e}; P > M in {int(np.sum(P[big] > M[big]))} cells")
small = pos & (M <= 1e-13) & (M > 0)
if small.sum():
    rs = (P[small] - M[small]) / M[small]
    print(f"cells with 0 < M <= 1e-13: {int(small.sum())}, (P - M) / M from {rs.min():.3e} to {rs.max():.3e}")
zero = (M == 0)
print(f"cells with M = 0: {int(zero.sum())}, of them with P > 0: {int(np.sum(zero & (P > 0)))}")
c4 = 4 * np.pi * KAPPA
print(f"sample sums times 4 pi kappa: P {c4 * np.nansum(P):.12e}, M {c4 * np.sum(M):.12e}, Xlo {c4 * np.sum(Xlo):.12e}, "
      f"Xhi {c4 * np.sum(Xhi):.12e}")
for p in (0, 1):
    s = pos & (d["part"] == p)
    print(f"  part {'h=2^-9, zeta <= 1.00049' if p == 0 else 'h=2^-8, zeta > 1.00049'}: {int(s.sum())} cells, "
          f"max P/Xhi {np.max(P[s] / Xhi[s]):.6f}, level range {d['ZA'][s].min():.5f} to {d['ZB'][s].max():.5f}")
# by level band
for a, b in ((0, 0.05), (0.05, 0.2), (0.2, 0.5), (0.5, 1.0005), (1.0005, 2.0), (2.0, 3.5), (3.5, 5.6)):
    s = pos & (d["ZA"] >= a) & (d["ZA"] < b)
    if s.sum():
        print(f"  levels [{a}, {b}): {int(s.sum())} cells, max P/Xhi {np.max(P[s] / Xhi[s]):.6f}, "
              f"median P/Xhi {np.median(P[s] / Xhi[s]):.6f}, median width {np.median((Xhi[s] - Xlo[s]) / Xhi[s]):.3e}")
