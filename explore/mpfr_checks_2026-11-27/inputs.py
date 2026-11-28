"""
Inputs of Check 1.  Every set mixes uniform points over the ranges that the final runs use, log-uniform points over
a wider range, the doubles next to the ends and to the branch points of the routines, and adversarial points
(random bit patterns, powers of two, values of the grids of the final runs).  Seeds are fixed.

Values of the grids of the final runs (constants kappa = 0.54, c = -0.08 as doubles):
  rmin_T   up(0.08 / dn(1.08 z0)) for the nonzero lower zeta edges z0 of the run of T
           (verified.zeta_grid(0.00075, 1.001, 5.5), 2,122 cells, last edge 5.504227)
  rmin_T2  the same for uniform_grid(0.000625, 0.575) (920 cells, run of T2)
  rmin_T3  the same for uniform_grid(0.00125, 0.5) (400 cells, runs of T3)
  a0_J     dn(dn(r0 + 0.08) / 0.54), r0 = i * 6/393216, the lower ends of a(rho) of the run of J (393,216 values)
  D0_M     the size-bin edges dn(0.08 / up(up(1.08 b) * 0.005)), b = 1..600, of the run of Mbar
  redge_W  the size edges of the two W grids with 232 and 96 intervals (r_grid_geom)
"""
import math
import zlib

import numpy as np

from prod_calls import V, VE, VG   # production modules (grids and constants come from the production code)

NN = 10_000_000


def nxt(x, d):
    return np.nextafter(x, d)


def run_grids():
    kappa, c = 0.54, -0.08
    mc = -c
    two_k = 2.0 * kappa
    ze_T = V.zeta_grid(0.00075, 1.001, 5.5)
    ze_T2 = VE.uniform_grid(0.000625, 0.575)
    ze_T3 = VE.uniform_grid(0.00125, 0.5)

    def rmins(ze):
        z0 = ze[:-1]
        z0 = z0[z0 > 0.0]
        return np.nextafter(mc / np.nextafter(two_k * z0, -np.inf), np.inf)
    n_rho = 3 * (1 << 17)
    drho = 6.0 / n_rho
    r0 = np.arange(n_rho) * drho
    a0 = np.nextafter(np.nextafter(r0 + mc, -np.inf) / kappa, -np.inf)
    b = np.arange(1, 601, dtype=np.float64)
    D0 = np.nextafter(-c / np.nextafter(np.nextafter(two_k * b, np.inf) * 0.005, np.inf), -np.inf)
    rw1 = VG.r_grid_geom(0.08, 2.53, 1.015)
    rw2 = VG.r_grid_geom(0.12, 2.04, 1.03)
    return {'ze_T': ze_T, 'ze_T2': ze_T2, 'ze_T3': ze_T3, 'rmin_T': rmins(ze_T), 'rmin_T2': rmins(ze_T2),
            'rmin_T3': rmins(ze_T3), 'a0_J': a0, 'D0_M': D0, 'redge_W': np.concatenate([rw1, rw2]),
            'redge_W1': rw1, 'redge_W2': rw2}


def uni(rng, n, a, b):
    return rng.uniform(a, b, n)


def logu(rng, n, a, b):
    return np.exp(rng.uniform(math.log(a), math.log(b), n))


def near(ts, k):
    """the doubles t + j ulp, |j| <= k, for every t in ts (nonnegative t only near 0)"""
    out = []
    for t in ts:
        t = float(t)
        if t == 0.0:
            out.append(np.arange(0, k + 1, dtype=np.int64).view(np.float64))
            continue
        b = np.array([abs(t)]).view(np.int64)[0]
        js = np.arange(-k, k + 1, dtype=np.int64)
        v = (b + js)
        v = v[v >= 0].view(np.float64)
        out.append(np.sign(t) * v)
    return np.concatenate(out)


def bits(rng, n, emin, emax, sign=False):
    """random mantissas with random binary exponents in [emin, emax] (subnormals when emin < -1022)"""
    e = rng.integers(emin, emax + 1, n)
    m = rng.integers(0, 1 << 52, n, dtype=np.int64)
    x = np.ldexp(1.0 + m.astype(np.float64) / 2.0 ** 52, e)       # ldexp gives subnormals and rounds them
    if sign:
        x = x * np.where(rng.integers(0, 2, n) == 0, 1.0, -1.0)
    return x


def pow2s(emin, emax):
    e = np.arange(emin, emax + 1)
    p = np.ldexp(1.0, e)
    return np.concatenate([p, np.ldexp(2.0 - 2.0 ** -52, e)])


def mix(rng, n, parts):
    """parts: list of (fraction, array or callable(m) -> array); the fixed arrays are taken whole"""
    fixed = [np.asarray(p, dtype=np.float64) for f, p in parts if not callable(p)]
    fixed = np.concatenate(fixed) if fixed else np.zeros(0)
    if len(fixed) > 0.35 * n:                     # small test runs: a random part of the fixed points
        fixed = rng.choice(fixed, int(0.35 * n), replace=False)
    nfix = len(fixed)
    rest = n - nfix
    pieces = [fixed]
    fr = [(f, p) for f, p in parts if callable(p)]
    tot = sum(f for f, _ in fr)
    used = 0
    for i, (f, p) in enumerate(fr):
        m = rest - used if i == len(fr) - 1 else int(rest * f / tot)
        used += m
        pieces.append(p(m))
    x = np.concatenate(pieces).astype(np.float64)
    return x[:n] if len(x) > n else x


def inputs(kind, G, n=NN, seed=0):
    rng = np.random.default_rng([20261127, seed, zlib.crc32(kind.encode())])
    if kind == 'expneg':
        th = [0.0, 0.0625] + [0.125 * 2.0 ** k for k in range(14)] + [700.0, 708.3964185322641, 745.1332191019411]
        ln2 = [k * math.log(2.0) for k in range(1, 1075)]
        fixed = np.concatenate([near(th, 20000), near(ln2, 3), pow2s(-1074, 24)])
        return (mix(rng, n, [(0, fixed), (0.33, lambda m: uni(rng, m, 0.0, 700.0)),
                             (0.11, lambda m: uni(rng, m, 512.0, 700.0)), (0.11, lambda m: uni(rng, m, 0.0, 0.125)),
                             (0.28, lambda m: logu(rng, m, 1e-300, 2e7)), (0.06, lambda m: uni(rng, m, 700.0, 2e7)),
                             (0.11, lambda m: bits(rng, m, -1074, 24))]),)
    if kind == 'atan_small':
        fixed = np.concatenate([near([0.0, 0.0625, 0.125, 0.25, 0.3], 50000), pow2s(-1074, -2)])
        fixed = fixed[(fixed >= 0) & (fixed <= 0.3)]
        return (mix(rng, n, [(0, fixed), (0.6, lambda m: uni(rng, m, 0.0, 0.3)),
                             (0.15, lambda m: uni(rng, m, 0.2, 0.3)), (0.15, lambda m: logu(rng, m, 1e-300, 0.3)),
                             (0.10, lambda m: np.minimum(bits(rng, m, -1074, -2), 0.3))]),)
    if kind in ('atan_v', 'atan_d'):
        t0 = 0.25 if kind == 'atan_v' else 0.0625
        pre = [t0]
        while 2 * math.atan(pre[-1]) < math.pi / 2 - 1e-9:
            pre.append(math.tan(2 * math.atan(pre[-1])))
        th = pre + [1.0, 2.0 ** -27, 2.0 ** 27, 1e100]
        fixed = np.concatenate([near(th, 20000), pow2s(-1074, 1000)])
        return (mix(rng, n, [(0, fixed), (0.25, lambda m: uni(rng, m, 0.0, 1.0)), (0.15, lambda m: uni(rng, m, 0.0, 10.0)),
                             (0.25, lambda m: logu(rng, m, 2.0 ** -60, 2.0 ** 60)),
                             (0.15, lambda m: logu(rng, m, 2.0 ** -28, 2.0 ** 28)),
                             (0.05, lambda m: logu(rng, m, 1e60, 1e300)),
                             (0.15, lambda m: bits(rng, m, -1074, 1000))]),)
    if kind in ('acos_v', 'acos_d'):
        fixed = np.concatenate([near([1.0, -1.0], 500000), near([0.0], 20000), -near([0.0], 20000),
                                np.array([0.5, -0.5, math.sqrt(0.5), -math.sqrt(0.5)])])
        fixed = fixed[(fixed >= -1.0) & (fixed <= 1.0)]
        sgn = lambda m: np.where(rng.integers(0, 2, m) == 0, 1.0, -1.0)
        return (mix(rng, n, [(0, fixed), (0.40, lambda m: uni(rng, m, -1.0, 1.0)),
                             (0.15, lambda m: sgn(m) * (1.0 - logu(rng, m, 2.0 ** -53, 1.0))),
                             (0.10, lambda m: sgn(m) * logu(rng, m, 1e-300, 1.0)),
                             (0.15, lambda m: np.cos(uni(rng, m, 0.0, math.pi))),
                             (0.20, lambda m: np.clip(bits(rng, m, -1074, -1, sign=True), -1.0, 1.0))]),)
    if kind == 'erf':
        fixed = np.concatenate([near([0.0], 100000), near([6.0], 100000), near([1.0, 2.0, 3.0, 4.0, 5.0], 2000)])
        fixed = fixed[(fixed >= 0.0) & (fixed <= 6.0)]
        return (mix(rng, n, [(0, fixed), (0.45, lambda m: uni(rng, m, 0.0, 6.0)), (0.15, lambda m: uni(rng, m, 5.0, 6.0)),
                             (0.15, lambda m: logu(rng, m, 1e-300, 6.0)), (0.10, lambda m: uni(rng, m, 0.0, 1.0)),
                             (0.15, lambda m: np.minimum(bits(rng, m, -1074, 2), 6.0))]),)
    if kind == 'erfc_large':
        fixed = near([6.0], 100000)
        fixed = fixed[fixed > 6.0]
        return (mix(rng, n, [(0, fixed), (0.4, lambda m: uni(rng, m, 6.0, 30.0)), (0.3, lambda m: logu(rng, m, 6.0, 5000.0)),
                             (0.1, lambda m: uni(rng, m, 6.0, 7.0)), (0.2, lambda m: uni(rng, m, 30.0, 5000.0))]),)
    if kind == 'gamma_z':
        th = [0.0, 36.0, 700.0] + [0.125 * 2.0 ** k for k in range(14)]
        fixed = np.concatenate([near(th, 10000), pow2s(-1074, 24)])
        Ur = uni(rng, 1_000_000, math.pi, 1800.0)
        rr = rng.choice(np.concatenate([G['rmin_T'], G['rmin_T2'], G['rmin_T3']]), 1_000_000)
        zact = nxt(nxt(Ur * rr, np.inf) * rr, np.inf)
        Um = uni(rng, 500_000, math.pi, 47.0)
        Dm = rng.choice(G['D0_M'], 500_000)
        zdeg = nxt(Um * Dm * Dm, -np.inf)
        fixed = np.concatenate([fixed, zact, zdeg])
        return (mix(rng, n, [(0, fixed), (0.25, lambda m: uni(rng, m, 0.0, 40.0)), (0.10, lambda m: uni(rng, m, 0.0, 1.0)),
                             (0.25, lambda m: logu(rng, m, 1e-300, 2e7)), (0.10, lambda m: uni(rng, m, 36.0, 800.0)),
                             (0.10, lambda m: uni(rng, m, 0.002, 1.1e4)),
                             (0.08, lambda m: bits(rng, m, -1074, 24))]),)
    if kind == 'pow':
        fixed = np.concatenate([near([math.pi, 1.0, 2.0, 4.0, 16.0, 1024.0], 20000), pow2s(-132, 132)])
        return (mix(rng, n, [(0, fixed), (0.40, lambda m: uni(rng, m, 3.0, 2100.0)), (0.20, lambda m: uni(rng, m, 1.0, 50.0)),
                             (0.25, lambda m: logu(rng, m, 1e-40, 1e40)), (0.10, lambda m: bits(rng, m, -132, 132))]),)
    if kind == 'HI':
        n1 = n
        rset = np.concatenate([G['rmin_T'], G['rmin_T2'], G['rmin_T3']])
        u = mix(rng, n1, [(0, near([math.pi], 50000)), (0.45, lambda m: uni(rng, m, math.pi, 2100.0)),
                          (0.25, lambda m: logu(rng, m, 1.0, 1e4)), (0.20, lambda m: uni(rng, m, math.pi, 50.0)),
                          (0.10, lambda m: uni(rng, m, math.pi, 4.0))])
        rng.shuffle(u)
        r = mix(rng, n1, [(0.30, lambda m: rng.choice(rset, m)), (0.40, lambda m: logu(rng, m, 0.005, 150.0)),
                          (0.20, lambda m: uni(rng, m, 0.01, 5.0)), (0.10, lambda m: uni(rng, m, 0.005, 0.2))])
        rng.shuffle(r)
        return (u, r)
    if kind == 'Q':
        x = mix(rng, n, [(0, near([0.0, 700.0] + [0.125 * 2.0 ** k for k in range(14)], 5000)),
                         (0.5, lambda m: uni(rng, m, 0.0, 400.0)), (0.2, lambda m: uni(rng, m, 0.0, 10.0)),
                         (0.2, lambda m: logu(rng, m, 1e-300, 1e4)), (0.1, lambda m: bits(rng, m, -1074, 13))])
        rng.shuffle(x)
        mm = rng.integers(0, 3, len(x)).astype(np.int64)
        return (mm, x)
    if kind == 'tail3':
        a6 = 6.0 / math.sqrt(math.pi)
        fixed = np.concatenate([G['a0_J'], near([a6, 0.14814814814814814, 11.25925925925926], 20000)])
        return (mix(rng, n, [(0, fixed), (0.6, lambda m: uni(rng, m, 0.14, 11.3)), (0.2, lambda m: logu(rng, m, 1e-6, 20.0)),
                             (0.1, lambda m: uni(rng, m, 3.0, 4.0)), (0.1, lambda m: bits(rng, m, -20, 4))]),)
    if kind == 'edge':
        r = mix(rng, n, [(0.5, lambda m: rng.choice(G['redge_W'], m)), (0.3, lambda m: logu(rng, m, 0.01, 3.0)),
                         (0.2, lambda m: uni(rng, m, 0.0, 3.0))])
        A = mix(rng, n, [(0.6, lambda m: uni(rng, m, 5.0, 13.0)), (0.2, lambda m: logu(rng, m, 0.1, 1000.0)),
                         (0.2, lambda m: uni(rng, m, 1.0, 20.0))])
        rng.shuffle(r); rng.shuffle(A)
        return (A, r)
    if kind == 'pw':
        a = mix(rng, n, [(0.5, lambda m: uni(rng, m, 0.0, 100.0)), (0.3, lambda m: logu(rng, m, 1e-300, 1e3)),
                         (0.2, lambda m: logu(rng, m, 1e-170, 1e-150))])
        rng.shuffle(a)
        mm = rng.integers(0, 3, len(a)).astype(np.int64)
        return (a, mm)
    if kind == 'sqrt':
        k = rng.integers(1, 1 << 26, 1_000_000).astype(np.float64)
        sq = k * k
        fixed = np.concatenate([sq, nxt(sq, np.inf), nxt(sq, -np.inf)])
        return (mix(rng, n, [(0, fixed), (0.4, lambda m: logu(rng, m, 1e-300, 1e300)), (0.3, lambda m: uni(rng, m, 0.0, 100.0)),
                             (0.3, lambda m: bits(rng, m, -1074, 1023))]),)
    raise ValueError(kind)
