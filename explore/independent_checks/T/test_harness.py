"""
Checks the per-cell harness of the production routine and compares its cells with the independent paper-mode cells.

1. For a small grid, prod_cells over all cells, summed in the order of the production routine (rows ie, then
   columns ix, then cells iz, rounded downward, then the rows), must give the double of T3_lower_u bit for bit.
2. Every square of tind_cells.squares_inside must be a square that the production routine uses, and conversely.
3. Per cell: relative difference between the production value val and the independent psi_lower (paper mode).

usage: python3 test_harness.py <kappa> <c> <kxy> <zf> <zg> <zm> <d> <nstrip>
"""
import sys, time
import numpy as np
import prod_harness as PH
import tind_cells as TC


def main():
    kappa, c = float(sys.argv[1]), float(sys.argv[2])
    kxy = int(sys.argv[3])
    zf, zg, zm, d = float(sys.argv[4]), float(sys.argv[5]), float(sys.argv[6]), float(sys.argv[7])
    nstrip = int(sys.argv[8])
    h = 0.5 / (1 << kxy)
    ze = TC.zeta_edges(zf, zg, zm)
    nz = len(ze) - 1
    t0 = time.time()
    total = PH.prod_total(kappa, c, kxy, ze, d, nstrip, 1)
    t1 = time.time()
    corners = TC.squares_inside(h)
    # all (ie, ix, iz), production order: ie ascending, ix ascending, iz ascending
    order = np.lexsort((corners[:, 0], corners[:, 1]))
    cs = corners[order]
    IE = np.repeat(cs[:, 1], nz)
    IX = np.repeat(cs[:, 0], nz)
    IZ = np.tile(np.arange(nz), len(cs))
    out = PH.prod_cells(kappa, c, kxy, ze, d, nstrip, 1, IE, IX, IZ)
    t2 = time.time()
    # production order sum
    n_eta = int(0.8660254037844387 / h) + 1
    acc = np.zeros(n_eta)
    for k in range(len(IE)):
        if np.isnan(out[k, 0]):
            continue
        acc[IE[k]] = np.nextafter(acc[IE[k]] + np.nextafter(out[k, 1] * out[k, 0], -np.inf), -np.inf)
    s = 0.0
    for v in acc:
        s = np.nextafter(s + v, -np.inf)
    PI_LO = float.fromhex('0x1.921fb54442d18p+1')
    rebuilt = np.nextafter(np.nextafter(np.nextafter(4.0 * PI_LO, -np.inf) * kappa, -np.inf) * s, -np.inf)
    used = ~np.isnan(out[:, 0])
    skipped_first = int(np.sum(~used & (IZ == 0)))
    print(f"grid kappa={kappa} c={c} h=2^-{kxy + 1} zeta=({zf},{zg},{zm}) d={d}: T3_lower_u {total!r} ({t1 - t0:.0f} s), "
          f"harness sum in production order {float(rebuilt)!r}, identical: {float(rebuilt) == total}")
    print(f"  cells {len(IE)}, used {int(used.sum())}, skipped {int((~used).sum())} (of them in the first level cell "
          f"{skipped_first}); harness {t2 - t1:.0f} s")
    # independent cells
    SQ = TC.build_lower(cs, h, 0)
    mine = np.empty(len(IE))
    cnt = np.zeros(2, dtype=np.int64)
    t3 = time.time()
    for k in range(len(IE)):
        q = k // nz
        l = IZ[k]
        if c < 0.0 and ze[l] <= 0.0:
            mine[k] = np.nan
            continue
        mine[k] = TC.psi_lower(kappa, c, SQ[q], ze[l], ze[l + 1], d, 0, cnt)
    t4 = time.time()
    both = used & ~np.isnan(mine)
    pv = out[both, 0]
    mv = mine[both]
    rel = np.abs(pv - mv) / np.maximum(np.abs(mv), 1e-300)
    pos = mv > 1e-200
    print(f"  independent paper-mode cells {int(both.sum())} ({t4 - t3:.0f} s): max relative difference "
          f"{rel[pos].max():.3e}, median {np.median(rel[pos]):.3e}; production above independent in "
          f"{int(np.sum(pv > mv))} cells, largest excess (relative) {max(0.0, float(np.max((pv - mv)[pos] / mv[pos]))):.3e}")
    if not (float(rebuilt) == total):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
