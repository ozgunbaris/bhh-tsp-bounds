"""
test_spur_tables.py  (test (d) for the spur tables)

The tables of ub_classes.make_spur against computations that share no code with it.

1. iv_asin and iv_rect_disc_area: random arguments.  The enclosure of the area must contain a 40-digit value
   computed from a different formula: the area of the rectangle [x1, x2] x [y1, y2] inside the disc of radius r
   is Q(x2, y2) - Q(x1, y2) - Q(x2, y1) + Q(x1, y1), where Q(x, y) is the area of the part of the quarter disc
   in [0, x] x [0, y], written with case distinctions and mpmath.asin (no intervals).
2. Rows of the tables.  The class boundaries and the class moments are recomputed in floats from the
   antiderivatives of x e^{-hx} and x^2 e^{-hx}; the area of every piece is a numerical integral (scipy) of the
   height of the cut; R_J and S_J follow from the definition.  Every table entry must satisfy
   tab_lo - 1e-9 <= value <= tab + 1e-9, and tab - tab_lo <= 1e-12.
3. Monte Carlo.  Poisson points are drawn in the pieces of some rows, gaps and heights of the strip are drawn
   from their classes, and the spur class is computed from its definition.  The frequencies of the classes
   must agree with R_J within 4 standard errors, and the mean exact length 2|P - z| of the doubled edge in
   every class j must not exceed gam_j by more than 4 standard errors (this is the cost bound of the spur).

usage: python3 test_spur_tables.py [Monte Carlo samples per row]
"""
import math
import sys
import time

import mpmath
import numpy as np
from mpmath import iv
from scipy import integrate

import ub_classes as uc


# ------------------------------------------------------------------ part 1
def quarter(x, y, r):
    """area of {0 <= u <= x, 0 <= v <= y, u^2 + v^2 <= r^2} (mpmath floats)"""
    mp = mpmath.mp
    if x <= 0 or y <= 0 or r <= 0:
        return mp.mpf(0)
    if x * x + y * y <= r * r:
        return x * y
    xx = min(x, r)
    yy = min(y, r)
    u0 = mp.sqrt(max(r * r - yy * yy, 0))
    if xx <= u0:
        return xx * yy

    def prim(t):
        return (t * mp.sqrt(max(r * r - t * t, 0)) + r * r * mp.asin(min(t / r, 1))) / 2
    return u0 * yy + prim(xx) - prim(u0)


def part1(rng, ntests):
    mpmath.mp.prec = 160
    iv.prec = uc.PREC
    bad = 0
    maxw = 0.0
    nzero = nfull = 0
    for it in range(ntests):
        x1 = float(rng.uniform(0.0, 2.0)) if rng.random() < 0.7 else 0.0
        x2 = x1 + float(rng.uniform(0.0, 2.0))
        y1 = float(rng.uniform(0.01, 1.5))
        y2 = y1 + float(rng.uniform(0.3, 2.5))
        r = float(rng.uniform(0.0, 4.5))
        if it % 7 == 0:
            r = math.sqrt(x1 * x1 + y1 * y1) * (1.0 + float(rng.uniform(-1e-9, 1e-9)))      # near the first contact
        if it % 11 == 0:
            r = math.sqrt(x2 * x2 + y2 * y2) * (1.0 + float(rng.uniform(-1e-9, 1e-9)))      # near full cover
        a_iv = uc.iv_rect_disc_area(iv.mpf(x1), iv.mpf(x2), iv.mpf(y1), iv.mpf(y2), iv.mpf(r) * iv.mpf(r))
        X1, X2, Y1, Y2, R = (mpmath.mpf(v) for v in (x1, x2, y1, y2, r))
        ref = quarter(X2, Y2, R) - quarter(X1, Y2, R) - quarter(X2, Y1, R) + quarter(X1, Y1, R)
        lo = mpmath.mpf(a_iv._mpi_[0])
        hi = mpmath.mpf(a_iv._mpi_[1])
        tol = mpmath.mpf(10) ** -40
        if not (lo - tol <= ref <= hi + tol):
            bad += 1
            print('   AREA MISMATCH', x1, x2, y1, y2, r, mpmath.nstr(lo, 25), mpmath.nstr(ref, 25),
                  mpmath.nstr(hi, 25))
        maxw = max(maxw, float(hi - lo))
        if hi == 0:
            nzero += 1
        if lo == (X2 - X1) * (Y2 - Y1):
            nfull += 1
    for it in range(ntests):
        v = float(rng.uniform(0.0, 1.0)) if it % 5 else (1.0 - float(rng.uniform(0.0, 1e-12)))
        e = uc.iv_asin(iv.mpf(v))
        ref = mpmath.asin(mpmath.mpf(v))
        if not (mpmath.mpf(e._mpi_[0]) <= ref <= mpmath.mpf(e._mpi_[1])):
            bad += 1
            print('   ASIN MISMATCH', v)
        maxw = max(maxw, float(mpmath.mpf(e._mpi_[1]) - mpmath.mpf(e._mpi_[0])))
    print('1. %d random areas and %d arcsines: %d outside the enclosure; largest width %.2e; areas equal to 0: %d, '
          'full rectangles: %d  %s' % (ntests, ntests, bad, maxw, nzero, nfull, 'OK' if bad == 0 else 'FAIL'))
    return bad == 0


# ------------------------------------------------------------------ part 2
def float_classes(h, Ng, Ny):
    """class boundaries, means and variances of the gaps (equal probabilities) and the heights (equal widths),
    from the antiderivatives"""
    q = [-math.log(1.0 - a / Ng) / h for a in range(Ng)] + [math.inf]
    gm, gv = [], []
    for a in range(Ng):
        L, U = q[a], q[a + 1]
        sL = math.exp(-h * L)
        A1 = (L + 1 / h) * sL
        A2 = (L * L + 2 * L / h + 2 / h ** 2) * sL
        if math.isinf(U):
            sU = B1 = B2 = 0.0
        else:
            sU = math.exp(-h * U)
            B1 = (U + 1 / h) * sU
            B2 = (U * U + 2 * U / h + 2 / h ** 2) * sU
        p = sL - sU
        m1 = (A1 - B1) / p
        gm.append(m1)
        gv.append((A2 - B2) / p - m1 * m1)
    t = [b * h / Ny for b in range(Ny + 1)]
    return q, gm, gv, t


def piece_area_quad(x1, x2, y1, y2, r2):
    """area of the rectangle inside the disc by numerical integration of the height of the cut"""
    if r2 <= x1 * x1 + y1 * y1 or x2 <= x1:
        return 0.0
    r = math.sqrt(r2)

    def height(u):
        if u >= r:
            return 0.0
        return min(max(math.sqrt(r2 - u * u) - y1, 0.0), y2 - y1)
    pts = sorted(set([x1, x2] + [v for v in (math.sqrt(max(r2 - y1 * y1, 0.0)), math.sqrt(max(r2 - y2 * y2, 0.0)))
                                if x1 < v < x2]))
    tot = 0.0
    for i in range(len(pts) - 1):
        val, err = integrate.quad(height, pts[i], pts[i + 1], epsabs=1e-13, epsrel=1e-13, limit=200)
        tot += val
    return tot


def row_law(h, Ng, Ny, ke, cs, b, gam, fc):
    """R_J and S_J (J = 0..K) for the following gap classes cs and the height class b, from the definition"""
    q, gm, gv, t = fc
    mid = 0.5 * (t[b] + t[b + 1])
    tau2 = (t[b + 1] - t[b]) ** 2 / 12.0
    if b < ke:
        o = mid
    else:
        assert b >= Ny - ke
        o = h - mid
    K = len(gam) - 1
    R = [0.0] * (K + 1)
    S = [0.0] * (K + 1)
    for J in range(1, K + 1):
        ar = 0.0
        m = 0.0
        v = 0.0
        for p, c in enumerate(cs):
            ar += piece_area_quad(m, m + q[c], o, o + h, gam[J] ** 2 / 4 - v - tau2)
            m += gm[c]
            v += gv[c]
        R[J] = 1.0 - math.exp(-ar)
        S[J] = S[J - 1] + (R[J] - R[J - 1]) * gam[J]
    return R, S


def part2(cases):
    allok = True
    for (h2, Ng, Ny, w, spos, emax, ke, c0, step, K) in cases:
        t0 = time.time()
        h = math.sqrt(h2)
        cls = uc.make_classes(h, Ng, Ny, 'eq', 'eq')
        sp = uc.make_spur(cls, w, spos, emax, ke, c0, step, K)
        fc = float_classes(h, Ng, Ny)
        gam = [float(c0) + j * float(step) for j in range(K + 1)]
        worst = 0.0
        nent = 0
        bad = 0
        for e in range(emax + 1):
            for code in range(Ng ** (e + 1)):
                cs = []
                vv = code
                for _ in range(e + 1):
                    cs.append(vv % Ng)
                    vv //= Ng
                cs = cs[::-1]
                for bidx in range(2 * ke):
                    b = bidx if bidx < ke else Ny - 1 - (bidx - ke)
                    row = (int(sp['soff'][e]) + code) * sp['nb'] + bidx
                    R, S = row_law(h, Ng, Ny, ke, cs, b, gam, fc)
                    for J in range(K + 1):
                        vals = (1.0 - R[J], R[J], S[J])
                        for z in range(3):
                            lo = sp['tab_lo'][row, J, z]
                            up = sp['tab'][row, J, z]
                            nent += 1
                            worst = max(worst, lo - vals[z], vals[z] - up)
                            if not (lo - 1e-9 <= vals[z] <= up + 1e-9 and up - lo <= 1e-12):
                                bad += 1
        ok = bad == 0
        allok = allok and ok
        print('2. h2=%.2f %dx%d w=%d spos=%d emax=%d ke=%d thresholds %s+%s*j, K=%d: %d rows, %d entries, '
              'entries outside [lo - 1e-9, up + 1e-9]: %d, largest excess %.2e, largest width %.2e  %s  %.0fs'
              % (h2, Ng, Ny, w, spos, emax, ke, c0, step, K, sp['nrow'], nent, bad, worst, sp['max_width'],
                 'OK' if ok else 'FAIL', time.time() - t0), flush=True)
    return allok


# ------------------------------------------------------------------ part 3
def sample_class_gap(rng, h, q, c, size):
    """gaps with the exponential law of rate h restricted to the class c (inverse distribution function)"""
    sL = math.exp(-h * q[c])
    sU = 0.0 if math.isinf(q[c + 1]) else math.exp(-h * q[c + 1])
    u = rng.uniform(0.0, 1.0, size=size)
    return -np.log(sL - u * (sL - sU)) / h


def part3(rng, nsamp):
    allok = True
    cases = [(4.5, 4, 6, 2, (3,), 0), (4.5, 4, 6, 2, (1, 3), 5), (4.8, 5, 7, 2, (2, 4, 3), 1),
             (4.8, 5, 7, 2, (4, 4, 4), 6), (5.0, 3, 4, 1, (2, 1), 3)]
    c0, step, K = 0.2, 0.25, 12
    for (h2, Ng, Ny, ke, cs, b) in cases:
        h = math.sqrt(h2)
        fc = float_classes(h, Ng, Ny)
        q, gm, gv, t = fc
        gam = [c0 + j * step for j in range(K + 1)]
        cls = uc.make_classes(h, Ng, Ny, 'eq', 'eq')
        e = len(cs) - 1
        sp = uc.make_spur(cls, e + 2, e + 1, e, ke, repr(c0), repr(step), K)
        code = 0
        for c in cs:
            code = code * Ng + c
        bidx = b if b < ke else ke + (Ny - 1 - b)
        row = (int(sp['soff'][e]) + code) * sp['nb'] + bidx
        up = b >= Ny - ke
        mid = 0.5 * (t[b] + t[b + 1])
        tau2 = (t[b + 1] - t[b]) ** 2 / 12.0
        o = (h - mid) if up else mid
        cnt = np.zeros(K + 2)
        slen = np.zeros(K + 2)
        slen2 = np.zeros(K + 2)
        # exact gaps after the designated point and its exact height
        G = np.stack([sample_class_gap(rng, h, q, c, nsamp) for c in cs], axis=1)
        Yp = rng.uniform(t[b], t[b + 1], size=nsamp)
        dist_side = (h - Yp) if up else Yp           # exact distance of the point from the common side
        for it in range(nsamp):
            best = math.inf
            bx = by = 0.0
            m = v = 0.0
            xoff = 0.0                               # exact first coordinate of the anchor minus that of P
            for p, c in enumerate(cs):
                wdt = q[c]
                if wdt > 0.0:
                    npnt = rng.poisson(wdt * h)
                    if npnt:
                        zx = rng.uniform(0.0, wdt, size=npnt)
                        zy = rng.uniform(0.0, h, size=npnt)
                        cc = 2.0 * np.sqrt((m + zx) ** 2 + v + (o + zy) ** 2 + tau2)
                        k = int(np.argmin(cc))
                        if cc[k] < best:
                            best = float(cc[k])
                            bx = xoff + zx[k]
                            by = zy[k]
                m += gm[c]
                v += gv[c]
                xoff += G[it, p]
            j = K + 1
            for jj in range(1, K + 1):
                if best <= gam[jj]:
                    j = jj
                    break
            cnt[j] += 1
            if j <= K:
                ln = 2.0 * math.hypot(bx, dist_side[it] + by)
                slen[j] += ln
                slen2[j] += ln * ln
        worst_f = 0.0
        worst_c = -math.inf
        for J in range(1, K + 1):
            R = 0.5 * (sp['tab'][row, J, 1] + sp['tab_lo'][row, J, 1])
            fr = cnt[1:J + 1].sum() / nsamp
            se = math.sqrt(max(R * (1 - R), 1e-12) / nsamp)
            worst_f = max(worst_f, abs(fr - R) / se)
            if cnt[J] >= 30:
                mean = slen[J] / cnt[J]
                sd = math.sqrt(max(slen2[J] / cnt[J] - mean * mean, 0.0) / cnt[J])
                worst_c = max(worst_c, (mean - gam[J]) / max(sd, 1e-12))
        ok = worst_f <= 4.0 and worst_c <= 4.0
        allok = allok and ok
        Rk = 0.5 * (sp['tab'][row, K, 1] + sp['tab_lo'][row, K, 1])
        print('3. h2=%.2f %dx%d ke=%d gap classes %s height class %d (%s): P(class <= K) = %.5f, frequency %.5f; '
              'largest deviation of a frequency %.2f se; largest (mean exact length - gam_j) %.1f se  %s'
              % (h2, Ng, Ny, ke, cs, b, 'up' if up else 'down', Rk, cnt[1:K + 1].sum() / nsamp, worst_f, worst_c,
                 'OK' if ok else 'FAIL'), flush=True)
    return allok


def main():
    nsamp = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    rng = np.random.default_rng(31415)
    t0 = time.time()
    ok = part1(rng, 3000)
    ok = part2([(4.5, 4, 6, 4, 3, 2, 2, '0.2', '0.1', 24), (4.25, 3, 4, 3, 2, 1, 2, '0.15', '0.05', 40),
                (4.8, 5, 7, 4, 3, 2, 3, '0.25', '0.2', 12), (5.0, 4, 4, 2, 1, 0, 1, '0', '0.3', 10),
                (3.0, 3, 5, 4, 4, 3, 1, '0.2', '0.4', 6)]) and ok
    ok = part3(rng, nsamp) and ok
    print('RESULT:', 'the spur tables agree with the independent computations' if ok else 'FAILURE',
          ' (%.0fs)' % (time.time() - t0))


if __name__ == '__main__':
    main()
