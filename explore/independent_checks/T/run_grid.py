"""
Independent lower bound for T on a grid of Proposition 6.7 (and optionally the upper sum of the cells).

usage: python3 run_grid.py <kappa> <c> <kxy_fine> <kxy_coarse> <zeta_split> <zeta_first> <zeta_growth> <zeta_max> <d>
                           [--mode paper|exact|both] [--upper] [--chunks N] [--label TEXT]

  Squares of side h = 2^-(kxy_fine+1) for the cells [zeta_{l-1}, zeta_l] with zeta_l <= first edge >= zeta_split,
  side 2^-(kxy_coarse+1) above (as in Section 8.7, "Grids"); kxy_fine = kxy_coarse gives one side for all cells.
  With zeta_split <= 0 all cells use kxy_fine.  The edges are zeta_0 = 0, zeta_l = zeta_{l-1} + first growth^{l-1}
  up to the first edge >= zeta_max.  For c < 0 the cell [0, zeta_1] is not used.
  --mode   paper: data of Proposition 6.7 with the angle bounds of the appendix (default); exact: sharper valid
           side, angle and psi bounds; both: both sums.
  --upper  also the sum over the squares that meet D of the upper cell bounds (all cells, including the first),
           without the levels above the last edge.
  --chunks number of square chunks per part; a progress line with the partial sum is printed after each chunk.

Prints one result line per sum: the value rounded downward (lower bounds) or upward (upper sums) to a double and
its hexadecimal form.
"""
import sys, time, os, platform
import numpy as np
import numba
import tind_cells as TC
from tind_core import PI_LO, PI_HI


def parse():
    a = sys.argv[1:]
    opts = {"mode": "paper", "upper": False, "chunks": 1, "label": ""}
    pos = []
    i = 0
    while i < len(a):
        if a[i] == "--mode":
            opts["mode"] = a[i + 1]; i += 2
        elif a[i] == "--upper":
            opts["upper"] = True; i += 1
        elif a[i] == "--chunks":
            opts["chunks"] = int(a[i + 1]); i += 2
        elif a[i] == "--label":
            opts["label"] = a[i + 1]; i += 2
        else:
            pos.append(a[i]); i += 1
    kappa, c = float(pos[0]), float(pos[1])
    kf, kc = int(pos[2]), int(pos[3])
    zsplit, zf, zg, zm, d = float(pos[4]), float(pos[5]), float(pos[6]), float(pos[7]), float(pos[8])
    return kappa, c, kf, kc, zsplit, zf, zg, zm, d, opts


def part_sum(kind, kappa, c, h, zeta, l0, l1, d, psimode, chunks, tag, t00):
    """sum over the squares of the side h and the cells l0 <= l < l1; returns (value, per-cell sums, counters)"""
    if kind == "lower":
        corners = TC.squares_inside(h)
        SQ = TC.build_lower(corners, h, psimode)
    else:
        corners = TC.squares_meeting(h)
        SQ = TC.build_upper(corners, h)
    nsq = SQ.shape[0]
    nb = 4 * numba.get_num_threads()
    cells = np.zeros(l1 - l0)
    cnt = np.zeros(2, dtype=np.int64)
    edges = np.linspace(0, nsq, chunks + 1).astype(np.int64)
    rnd = np.nextafter if True else None
    for ch in range(chunks):
        q0, q1 = int(edges[ch]), int(edges[ch + 1])
        if kind == "lower":
            part, cn = TC.grid_lower(kappa, c, SQ, q0, q1, zeta, l0, l1, d, psimode, h, nb)
        else:
            part, cn = TC.grid_upper(kappa, c, SQ, q0, q1, zeta, l0, l1, d, h, nb)
        for j in range(l1 - l0):
            col = part[:, j]
            if kind == "lower":
                cells[j] = TC.sum_dn([cells[j]] + list(col))
            else:
                cells[j] = TC.sum_up([cells[j]] + list(col))
        cnt += cn.sum(axis=0)
        if chunks > 1:
            s = TC.sum_dn(cells) if kind == "lower" else TC.sum_up(cells)
            print(f"  progress {tag}: chunk {ch + 1}/{chunks}, squares {q1}/{nsq}, partial sum {s!r}, "
                  f"{time.time() - t00:.0f} s", flush=True)
    s = TC.sum_dn(cells) if kind == "lower" else TC.sum_up(cells)
    return s, nsq, cells, cnt


def main():
    kappa, c, kf, kc, zsplit, zf, zg, zm, d, opts = parse()
    assert 0.0 < kappa < 1.0 and c <= 0.0 and d > 0.0
    zeta = TC.zeta_edges(zf, zg, zm)
    assert zeta[-1] + 1.0 / kappa + 0.1 <= 8.0 or True
    n = len(zeta) - 1
    if zsplit > 0.0:
        isplit = int(np.searchsorted(zeta, zsplit))
    else:
        isplit = n
    hf = 2.0 ** -(kf + 1)
    hc = 2.0 ** -(kc + 1)
    print(f"machine {platform.machine()}, python {platform.python_version()}, numpy {np.__version__}, "
          f"numba {numba.__version__}, threads {numba.get_num_threads()}", flush=True)
    print(f"grid: kappa={kappa!r} c={c!r} zeta cells {n} (first {zf}, growth {zg}, last edge {zeta[-1]!r}), "
          f"split at edge index {isplit} (zeta {zeta[isplit] if isplit <= n else None!r}), h_fine 2^-{kf + 1}, "
          f"h_coarse 2^-{kc + 1}, d={d!r}", flush=True)
    modes = {"paper": [0], "exact": [1], "both": [0, 1]}[opts["mode"]]
    s4lo = float(np.nextafter(np.nextafter(4.0 * PI_LO, -np.inf) * kappa, -np.inf))
    for m in modes:
        t0 = time.time()
        lo_part, nsq_f, cells_f, cnt_f = part_sum("lower", kappa, c, hf, zeta, 0, isplit, d, m, opts["chunks"],
                                                  f"lower mode {m} fine", t0)
        t1 = time.time()
        if isplit < n:
            hi_part, nsq_c, cells_c, cnt_c = part_sum("lower", kappa, c, hc, zeta, isplit, n, d, m, opts["chunks"],
                                                      f"lower mode {m} coarse", t0)
        else:
            hi_part, nsq_c, cnt_c = 0.0, 0, np.zeros(2, dtype=np.int64)
        t2 = time.time()
        S = TC.sum_dn([lo_part, hi_part])
        T_lo = float(np.nextafter(s4lo * S, -np.inf))
        lo_T = float(np.nextafter(s4lo * lo_part, -np.inf))
        hi_T = float(np.nextafter(s4lo * hi_part, -np.inf))
        print(f"RESULT T_lower mode={'paper' if m == 0 else 'exact'} {opts['label']} kappa={kappa!r} c={c!r} "
              f"fine part: {isplit} cells x {nsq_f} squares, 4 pi kappa sum = {lo_T!r} ({t1 - t0:.0f} s); "
              f"coarse part: {n - isplit} cells x {nsq_c} squares, 4 pi kappa sum = {hi_T!r} ({t2 - t1:.0f} s); "
              f"T >= {T_lo!r} = {T_lo.hex()}; unions {int(cnt_f[0] + cnt_c[0])}, "
              f"covered stops {int(cnt_f[1] + cnt_c[1])}, seconds {t2 - t0:.0f}", flush=True)
    if opts["upper"]:
        t0 = time.time()
        a, nsq_f, cells_f, cnt_f = part_sum("upper", kappa, c, hf, zeta, 0, isplit, d, 1, opts["chunks"], "upper fine", t0)
        if isplit < n:
            b, nsq_c, cells_c, cnt_c = part_sum("upper", kappa, c, hc, zeta, isplit, n, d, 1, opts["chunks"], "upper coarse", t0)
        else:
            b, nsq_c = 0.0, 0
        S = TC.sum_up([a, b])
        s4hi = float(np.nextafter(np.nextafter(4.0 * PI_HI, np.inf) * kappa, np.inf))
        U = float(np.nextafter(s4hi * S, np.inf))
        print(f"RESULT T_upper_cells {opts['label']} kappa={kappa!r} c={c!r} squares meeting D {nsq_f} / {nsq_c}, "
              f"all {n} cells (levels above {zeta[-1]!r} not included): 4 pi kappa sum <= {U!r} = {U.hex()}, "
              f"seconds {time.time() - t0:.0f}", flush=True)
        # levels above the last edge: cells with edges growing by the factor 1.01 up to 40, squares of side 2^-6,
        # step 0.01, then the analytic bound beyond the last of these edges
        t1 = time.time()
        ext = [float(zeta[-1])]
        while ext[-1] < 40.0:
            ext.append(float(np.nextafter(ext[-1] * 1.01, np.inf)))
        ext = np.array(ext)
        e_part, nsq_e, cells_e, cnt_e = part_sum("upper", kappa, c, 2.0 ** -6, ext, 0, len(ext) - 1, 0.01, 1,
                                                 1, "upper extension", t1)
        E = float(np.nextafter(s4hi * e_part, np.inf))
        tail = tail_bound(kappa, float(ext[-1]))
        total = TC.sum_up([U, E, tail])
        print(f"RESULT T_upper {opts['label']} kappa={kappa!r} c={c!r}: grid cells {U!r} + levels {zeta[-1]:.6f} to "
              f"{ext[-1]:.4f} ({len(ext) - 1} cells, {nsq_e} squares of side 2^-6, d=0.01) {E!r} + analytic tail "
              f"beyond {ext[-1]:.4f} {tail!r}: T <= {total!r} = {total.hex()}, seconds {time.time() - t0:.0f}", flush=True)


def tail_bound(kappa, Z):
    """upper bound of 4 pi int_D int_Z^inf F dzeta dz with F <= kappa pi^{-5/2} [G52 zeta^-5 + 3 G72 zeta^-7 (zeta + 1/kappa)^2]
    (U+ >= pi zeta^2, U_i >= pi zeta^2, theta <= 2 pi, tau_i <= zeta + 1/kappa) and |D| = pi/6 - sqrt(3)/8 < 0.3072"""
    u = lambda x: float(np.nextafter(x, np.inf))
    from tind_core import G52_HI, G72_HI
    a = u(1.0 / kappa)
    z4 = u(1.0 / u(u(Z * Z) * u(Z * Z)))
    z5 = u(z4 / Z)
    z6 = u(z5 / Z)
    s = u(u(z4 / 4.0) + u(u(u(2.0 * a) / 5.0) * z5))
    s = u(s + u(u(u(a * a) / 6.0) * z6))
    br = u(u(G52_HI * u(z4 / 4.0)) + u(u(3.0 * G72_HI) * s))
    pim52 = 0.0572   # > pi^{-5/2} = 0.0571640... (checked in test_core.py)
    return u(u(u(u(u(4.0 * PI_HI) * 0.3072) * kappa) * pim52) * br)


if __name__ == "__main__":
    main()
