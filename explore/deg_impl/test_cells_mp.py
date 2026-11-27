"""
Single cells of verified_deg.py against 40-digit values.

For a cell (squares of side h around a1 and a2, upper level edge z1, shift t, size bin [D0, D1]) the script
computes the value of the cell event of Proposition "cells" of draft_section_degree.tex with mpmath at 40 digits
(the shift t enters the lower radii):
radii and count limits from the definitions (exact arithmetic on the doubles of the cell), union areas from the
boundary arcs (Green's formula, a method that differs from the power-diagram formula of the verified code), the
sums over counts and the incomplete gamma functions from mpmath.  It then checks
    verified value <= 40-digit value
and records the relative distance.  A cell whose count limits depend on a comparison within 1e-12 is skipped,
because there the rounded radii of the verified code may give other count limits.
With h = 0 the cell is a point, and the 40-digit value is the exact integrand.

Usage: python3 test_cells_mp.py ncells seed
"""
import sys
import math
import numpy as np
import mpmath as mp
import verified_deg as V

mp.mp.dps = 40
TWO_PI = 2 * mp.pi
AMB = mp.mpf(10) ** -12


def union_mp(discs):
    """Area of the union of the disks (x, y, r) from the boundary arcs."""
    # remove disks that lie in another disk
    alive = [True] * len(discs)
    for i in range(len(discs)):
        for k in range(len(discs)):
            if i == k or not alive[i] or not alive[k]:
                continue
            xi, yi, ri = discs[i]
            xk, yk, rk = discs[k]
            d = mp.sqrt((xi - xk) ** 2 + (yi - yk) ** 2)
            if d + ri <= rk and (ri < rk or d > 0 or i < k):
                alive[i] = False
    ds = [d_ for d_, a in zip(discs, alive) if a]
    area = mp.mpf(0)
    for i, (xi, yi, ri) in enumerate(ds):
        iv = []
        for k, (xk, yk, rk) in enumerate(ds):
            if k == i:
                continue
            d = mp.sqrt((xi - xk) ** 2 + (yi - yk) ** 2)
            if d >= ri + rk or d + rk <= ri:
                continue
            co = (d * d + ri * ri - rk * rk) / (2 * d * ri)
            a = mp.acos(max(-1, min(1, co)))
            ph = mp.atan2(yk - yi, xk - xi)
            s = (ph - a) % TWO_PI
            e = s + 2 * a
            if e > TWO_PI:
                iv.append((s, TWO_PI))
                iv.append((mp.mpf(0), e - TWO_PI))
            else:
                iv.append((s, e))
        iv.sort()
        cur = mp.mpf(0)
        gaps = []
        for s, e in iv:
            if s > cur:
                gaps.append((cur, s))
            if e > cur:
                cur = e
        if cur < TWO_PI:
            gaps.append((cur, TWO_PI))
        for t1, t2 in gaps:
            area += (ri * ri * (t2 - t1) + xi * ri * (mp.sin(t2) - mp.sin(t1)) - yi * ri * (mp.cos(t2) - mp.cos(t1))) / 2
    return area


def phi_mp(alpha, k, g):
    """sum over counts within the limits of prod alpha^m / m! g[|m|]; alpha = (a1, a2, a3, a12, a13, a23, a123)."""
    if min(k) < 0:
        return mp.mpf(0)
    tot = mp.mpf(0)
    rng = range(3)
    for m1 in rng:
        for m2 in rng:
            for m3 in rng:
                for m12 in rng:
                    for m13 in rng:
                        for m23 in rng:
                            for m123 in rng:
                                if m1 + m12 + m13 + m123 > k[0] or m2 + m12 + m23 + m123 > k[1] or m3 + m13 + m23 + m123 > k[2]:
                                    continue
                                ms = (m1, m2, m3, m12, m13, m23, m123)
                                p = mp.mpf(1)
                                for a, m in zip(alpha, ms):
                                    p *= a ** m / mp.factorial(m)
                                tot += p * g[sum(ms)]
    return tot


def ideal_cell(kappa, a1, a2, h, z1, tshift, gmode, D0, D1):
    """Returns (value, status): status 'ok', 'drop' (value 0 by the rules of the cell) or 'amb' (ambiguous counts)."""
    kappa = mp.mpf(kappa)
    delta = mp.mpf(h) * mp.sqrt(2) / 2
    dl = [delta, delta, mp.mpf(0)]
    S = [(mp.mpf(a1[0]), mp.mpf(a1[1])), (mp.mpf(a2[0]), mp.mpf(a2[1])), (mp.mpf(1), mp.mpf(0))]
    rho = [mp.sqrt(x * x + y * y) for x, y in S]
    rho[2] = mp.mpf(1)
    lam = [[mp.sqrt((S[i][0] - S[j][0]) ** 2 + (S[i][1] - S[j][1]) ** 2) for j in range(3)] for i in range(3)]
    rho_sup = [rho[j] + dl[j] for j in range(3)]
    rho_inf = [max(rho[j] - dl[j], 0) for j in range(3)]
    lam_inf = [[max(lam[i][j] - dl[i] - dl[j], 0) for j in range(3)] for i in range(3)]
    lam_sup = [[lam[i][j] + dl[i] + dl[j] for j in range(3)] for i in range(3)]
    beta = []
    for j in range(3):
        b = mp.inf
        for i in range(3):
            if i == j:
                continue
            v = lam_inf[i][j] - rho_sup[i]
            if i < 2 and dl[i] + dl[j] < lam[i][j] and dl[i] < rho[i]:
                e1 = ((S[i][0] - S[j][0]) / lam[i][j], (S[i][1] - S[j][1]) / lam[i][j])
                e2 = (S[i][0] / rho[i], S[i][1] / rho[i])
                G = mp.sqrt((e1[0] - e2[0]) ** 2 + (e1[1] - e2[1]) ** 2) + mp.sqrt(2) * ((dl[i] + dl[j]) / lam[i][j] + dl[i] / rho[i])
                G = min(G, 2)
                v = max(v, lam[i][j] - rho[i] - dl[j] - dl[i] * G)
            b = min(b, v)
        beta.append(b)
    rl = []; ru = []; kl = []; ku = []
    amb = False
    for j in range(3):
        ss = 2 * mp.mpf(z1) + rho_sup[j] / kappa - 1 + mp.mpf(tshift)
        if abs(ss) < AMB:
            amb = True
        rl.append(ss + dl[j] if ss > 0 else mp.mpf(0))
        ru.append(1 + beta[j] / kappa - 2 * mp.mpf(z1) - dl[j])
    for j in range(3):
        nl = 0
        if rl[j] > 0:
            for dist in [rho_inf[j]] + [lam_inf[i][j] for i in range(3) if i != j]:
                if abs(dist - rl[j]) < AMB:
                    amb = True
                if dist <= rl[j]:
                    nl += 1
        nu = 0
        for dist in [rho_sup[j]] + [lam_sup[i][j] for i in range(3) if i != j]:
            if abs(dist - ru[j]) < AMB:
                amb = True
            if dist <= ru[j]:
                nu += 1
        kl.append(2 - nl)
        ku.append(2 - nu)
        if abs(ru[j] - rl[j]) < AMB or abs(ru[j]) < AMB:
            amb = True
    if amb:
        return mp.mpf(0), 'amb'
    for j in range(3):
        if kl[j] < 0 or not (ru[j] > 0 and ru[j] >= rl[j]) or ku[j] > kl[j]:
            return mp.mpf(0), 'drop'
    B0 = (mp.mpf(0), mp.mpf(0), mp.mpf(1))

    def U(sel):
        ds = [B0]
        for j, t in enumerate(sel):
            if t == 1 and rl[j] > 0:
                ds.append((S[j][0], S[j][1], rl[j]))
            elif t == 2:
                ds.append((S[j][0], S[j][1], ru[j]))
        return union_mp(ds)

    cache = {}

    def Uc(sel):
        if sel not in cache:
            cache[sel] = U(sel)
        return cache[sel]

    total = mp.mpf(0)
    for eps in range(8):
        e = [(eps >> j) & 1 for j in range(3)]
        k = [ku[j] if e[j] else kl[j] for j in range(3)]
        if min(k) < 0:
            continue
        t = [1 + e[j] for j in range(3)]
        u123 = Uc((t[0], t[1], t[2]))
        u12 = Uc((t[0], t[1], 0)); u13 = Uc((t[0], 0, t[2])); u23 = Uc((0, t[1], t[2]))
        u1 = Uc((t[0], 0, 0)); u2 = Uc((0, t[1], 0)); u3 = Uc((0, 0, t[2]))
        a1_ = u123 - u23; a2_ = u123 - u13; a3_ = u123 - u12
        a12 = u13 + u23 - u123 - u3; a13 = u12 + u23 - u123 - u2; a23 = u12 + u13 - u123 - u1
        a123 = u1 + u2 + u3 - u12 - u13 - u23 + u123 - mp.pi
        alpha = [max(a, 0) for a in (a1_, a2_, a3_, a12, a13, a23, a123)]
        g = []
        for M in range(7):
            s_ = mp.mpf(7) / 2 + M
            if gmode == 0:
                g.append(mp.gamma(s_) * u123 ** (-s_))
            else:
                v = mp.gammainc(s_, u123 * mp.mpf(D0) ** 2)
                if D1 < 1e300:
                    v -= mp.gammainc(s_, u123 * mp.mpf(D1) ** 2)
                g.append(v * u123 ** (-s_))
        total += (-1) ** sum(e) * phi_mp(alpha, k, g)
    return total, 'ok'


def main():
    ncells = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    rng = np.random.default_rng(seed)
    info = np.zeros(13)
    stat = {}
    worst_above = mp.mpf(0)
    for mode in ('point c=0', 'cell c=0', 'point c<0', 'cell c<0'):
        stat[mode] = dict(n=0, pos=0, above=0, maxrel=0.0, drop=0, amb=0, mism=0, vsum=0.0, isum=0.0)
    it = 0
    while min(st['pos'] for st in stat.values()) < ncells and it < 400 * ncells:
        it += 1
        mode = ('point c=0', 'cell c=0', 'point c<0', 'cell c<0')[it % 4]
        st = stat[mode]
        if st['pos'] >= ncells:
            continue
        cneg = 'c<0' in mode
        kappa = 0.54 if cneg else 0.5
        if mode.startswith('point'):
            h = 0.0
            r1 = math.sqrt(rng.random()); t1 = rng.uniform(0, 2 * math.pi)
            r2 = math.sqrt(rng.random()); t2 = rng.uniform(0, 2 * math.pi)
            a1 = (r1 * math.cos(t1), r1 * math.sin(t1)); a2 = (r2 * math.cos(t2), r2 * math.sin(t2))
        else:
            k = int(rng.integers(5, 9))
            h = 1.0 / (1 << k)
            n = 1 << k
            while True:
                i1, j1, i2, j2 = (int(v) for v in rng.integers(-n, n, 4))
                a1 = ((i1 + 0.5) * h, (j1 + 0.5) * h); a2 = ((i2 + 0.5) * h, (j2 + 0.5) * h)
                if math.hypot(*a1) < 1 and math.hypot(*a2) < 1:
                    break
        z1 = float(rng.uniform(0.0, 0.25))
        if cneg:
            c = -0.08
            # a size bin as in pair_cell_value: D in [D0, D1], shift = upper bound of -c/(kappa D0)
            if rng.random() < 0.25:
                D1 = 1e300
                D0 = float(rng.uniform(0.6, 2.0))
            else:
                D1 = float(rng.uniform(0.5, 2.0))
                D0 = D1 * float(rng.uniform(0.7, 0.98))
            tshift = float(V.up(-c / V.dn(kappa * D0)))
            gmode = 1
        else:
            D0 = 0.0; D1 = 1e300; tshift = 0.0; gmode = 0
        v = V.single_cell(kappa, a1[0], a1[1], a2[0], a2[1], h, z1, tshift, gmode, D0, D1, info)
        if info[12] != 2.0 and v == 0.0 and rng.random() > 0.05:
            continue            # most cells are empty; a twentieth of them is compared
        ideal, status = ideal_cell(kappa, a1, a2, h, z1, tshift, gmode, D0, D1)
        st['n'] += 1
        if status == 'amb':
            st['amb'] += 1
            continue
        if status == 'drop':
            st['drop'] += 1
            if v != 0.0:
                st['mism'] += 1
                print('MISMATCH: verified value %r for a cell that the rules drop' % v, mode, a1, a2, h, z1)
            continue
        if mp.mpf(v) > ideal + mp.mpf(10) ** -30:
            st['above'] += 1
            worst_above = max(worst_above, mp.mpf(v) - ideal)
            print('ABOVE', mode, a1, a2, h, z1, tshift, D0, D1, v, mp.nstr(ideal, 20))
        if ideal > mp.mpf(10) ** -12:
            st['pos'] += 1
            st['maxrel'] = max(st['maxrel'], float((ideal - mp.mpf(v)) / ideal))
            st['vsum'] += v
            st['isum'] += float(ideal)
    bad = 0
    for mode, st in stat.items():
        print('%-10s: %d cells compared, %d dropped by the rules, %d skipped as ambiguous, %d with a value above 1e-12; '
              'verified above the 40-digit value: %d; mismatches: %d; largest relative distance below: %.3e; '
              'sum of verified values / sum of 40-digit values: %.15f'
              % (mode, st['n'], st['drop'], st['amb'], st['pos'], st['above'], st['mism'], st['maxrel'],
                 st['vsum'] / st['isum'] if st['isum'] > 0 else float('nan')))
        bad += st['above'] + st['mism']
    print('RESULT: %s' % ('PASS' if bad == 0 else 'FAIL'))
    sys.exit(0 if bad == 0 else 1)


if __name__ == '__main__':
    main()
