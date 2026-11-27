"""
Reference quantities for the joint group term W in mpmath, written from the statements and independent of
wind_core.py (no shared code): the definitions at points of the shape domain and the cell bound of Lemma cellD with
the joint-lemma subtraction, evaluated with exact grid points at 50 digits.

At a point (v, z) of D_4 and a level s >= 0 (draft_section_groups.tex, eqs. (aij), (reduced); joint_lemma.tex,
Proposition W):
  lambda: l01 = 1, l0v = |v|, l1v = |v - e1|, l0z = |z|, l1z = |z - e1|, lvz = |v - z|
  mu_v = max(l0v, l1v, lvz), mu_z = max(l0z, l1z, lvz); f(v), f(z) the farthest points
  a01 = 2 kappa - 1, a_iv = kappa (1 + mu_v) - l_iv, a_iz = kappa (1 + mu_z) - l_iz, a_vz = kappa (mu_v + mu_z) - lvz
  w_e = (a_e - s)_+;  g = min over the 12 paths of the sum of w
  T0 = {e1, v, z} in F+ iff f(v) = o or f(z) = o;  T1 = {o, v, z} in F+ iff f(v) = e1 or f(z) = e1
  Delta* = g - [T0] min_{e in T0} w_e - [T1] min_{e in T1} w_e
  M*_x = (1/2) (min over ordered (p, p'), p != p', both != x, of [w_xp - w_pp'])_+
  Delta** = Delta* - sum_x M*_x
"""
import itertools
import mpmath as mp

mp.mp.dps = 50
PTS = ("o", "e1", "v", "z")
PAIRS = [frozenset(p) for p in itertools.combinations(range(4), 2)]       # index order 01, 02, 03, 12, 13, 23
PID = {p: k for k, p in enumerate(PAIRS)}
PATHS = []
for perm in itertools.permutations(range(4)):
    if perm[0] < perm[3]:
        PATHS.append(tuple(PID[frozenset((perm[t], perm[t + 1]))] for t in range(3)))
assert len(PATHS) == 12
T0 = (PID[frozenset((1, 2))], PID[frozenset((1, 3))], PID[frozenset((2, 3))])
T1 = (PID[frozenset((0, 2))], PID[frozenset((0, 3))], PID[frozenset((2, 3))])


def pos(x):
    return x if x > 0 else mp.mpf(0)


def point_terms(kappa, s, v, z):
    """Delta*, sum M*, Delta**, the excesses and the flags at the shape (v, z) (mp points) and level s"""
    kappa = mp.mpf(kappa)
    s = mp.mpf(s)
    P = [mp.matrix([0, 0]), mp.matrix([1, 0]), mp.matrix(v), mp.matrix(z)]
    def d(a, b):
        return mp.sqrt((P[a][0] - P[b][0]) ** 2 + (P[a][1] - P[b][1]) ** 2)
    l0v, l1v, l0z, l1z, lvz = d(0, 2), d(1, 2), d(0, 3), d(1, 3), d(2, 3)
    mu_v = max(l0v, l1v, lvz)
    mu_z = max(l0z, l1z, lvz)
    fv = ["o", "e1", "z"][[l0v, l1v, lvz].index(mu_v)]
    fz = ["o", "e1", "v"][[l0z, l1z, lvz].index(mu_z)]
    a = [2 * kappa - 1, kappa * (1 + mu_v) - l0v, kappa * (1 + mu_z) - l0z, kappa * (1 + mu_v) - l1v,
         kappa * (1 + mu_z) - l1z, kappa * (mu_v + mu_z) - lvz]
    w = [pos(x - s) for x in a]
    g = min(sum(w[e] for e in Q) for Q in PATHS)
    inT0 = fv == "o" or fz == "o"
    inT1 = fv == "e1" or fz == "e1"
    D = g - (min(w[e] for e in T0) if inT0 else 0) - (min(w[e] for e in T1) if inT1 else 0)
    M = mp.mpf(0)
    for x in range(4):
        vals = []
        for p in range(4):
            for pp in range(4):
                if len({x, p, pp}) == 3:
                    vals.append(w[PID[frozenset((x, p))]] - w[PID[frozenset((p, pp))]])
        M += pos(min(vals)) / 2
    return {"Dstar": D, "M": M, "Dss": D - M, "w": w, "a": a, "inT0": inT0, "inT1": inT1, "fv": fv, "fz": fz,
            "lam": (l0v, l1v, l0z, l1z, lvz), "g": g}


def in_D4(v, z):
    v = [mp.mpf(x) for x in v]
    z = [mp.mpf(x) for x in z]
    def n2(x, y):
        return x * x + y * y
    return (n2(*v) <= 1 and n2(v[0] - 1, v[1]) <= 1 and n2(*z) <= 1 and n2(z[0] - 1, z[1]) <= 1
            and n2(v[0] - z[0], v[1] - z[1]) <= 1)


# ------------------------------------------------------------------------------------------------ cell bound
def dist_range(xlo, xhi, ylo, yhi):
    """exact range of |(x, y)| over a rectangle (Proposition cells4 (i))"""
    def ar(lo, hi):
        if lo <= 0 <= hi:
            return mp.mpf(0), max(abs(lo), abs(hi))
        return min(abs(lo), abs(hi)), max(abs(lo), abs(hi))
    a, b = ar(xlo, xhi)
    c, e = ar(ylo, yhi)
    return mp.sqrt(a * a + c * c), mp.sqrt(b * b + e * e)


def cell_intervals(N, I, J, K, L):
    """intervals of the five distances on the fine cell Z_N(I,J) x Z_N(K,L), exact grid points, upper ends cut at 1"""
    N = mp.mpf(N)
    def sq(i, j):
        return mp.mpf(i) / N, mp.mpf(i + 1) / N, mp.mpf(j) / N, mp.mpf(j + 1) / N
    v = sq(I, J)
    z = sq(K, L)
    out = []
    for r in (v, z):
        for px in (0, 1):
            lo, hi = dist_range(r[0] - px, r[1] - px, r[2], r[3])
            out.append([lo, min(hi, mp.mpf(1))])
    lo, hi = dist_range(v[0] - z[1], v[1] - z[0], v[2] - z[3], v[3] - z[2])
    out.append([lo, min(hi, mp.mpf(1))])
    # order: l0v, l1v, l0z, l1z, lvz
    return out


def affine_ends(beta0, terms, iv):
    """lower and upper end of beta0 + sum beta_e lambda_e (variables distinct) over the intervals iv"""
    lo = mp.mpf(beta0)
    hi = mp.mpf(beta0)
    for (b, e) in terms:
        b = mp.mpf(b)
        if b >= 0:
            lo += b * iv[e][0]
            hi += b * iv[e][1]
        else:
            lo += b * iv[e][1]
            hi += b * iv[e][0]
    return lo, hi


def cell_bound(kappa, iv, s_plus, s_minus):
    """the lower bound of Delta** on the cell: Lemma cellD (i)-(v) literally (selections enumerated) minus the upper
    bound sum_x (1/2)(min_{p != p'} [wbar_xp - wlow_pp'])_+ of the joint lemma.  Returns (bound, details)."""
    kappa = mp.mpf(kappa)
    # variables: 0 l0v, 1 l1v, 2 l0z, 3 l1z, 4 lvz.  K_v = {o, e1, z}: lambda_kv = var (0, 1, 4)
    Kv = {"o": 0, "e1": 1, "z": 4}
    Kz = {"o": 2, "e1": 3, "v": 4}
    Phi_v = [k for k in Kv if all(iv[Kv[k]][1] >= iv[Kv[l]][0] for l in Kv)]
    Phi_z = [k for k in Kz if all(iv[Kz[k]][1] >= iv[Kz[l]][0] for l in Kz)]
    a_lo = [2 * kappa - 1] + [None] * 5
    a_hi = [2 * kappa - 1] + [None] * 5
    # a_ix = max_k [kappa (1 + l_kx) - l_ix], collected affine forms
    for (pair, x, ivar) in ((1, "v", 0), (3, "v", 1), (2, "z", 2), (4, "z", 3)):
        KK = Kv if x == "v" else Kz
        Phi = Phi_v if x == "v" else Phi_z
        los, his = [], []
        for k, kv in KK.items():
            if kv == ivar:
                lo, hi = affine_ends(kappa, [(-(1 - kappa), ivar)], iv)
            else:
                lo, hi = affine_ends(kappa, [(kappa, kv), (-1, ivar)], iv)
            los.append(lo)
            if k in Phi:
                his.append(hi)
        a_lo[pair] = max(los)
        a_hi[pair] = max(his)
    # a_vz = max_{k in K_v, l in K_z} [kappa l_kv + kappa l_lz - l_vz]
    los, his = [], []
    for k, kv in Kv.items():
        for l, lz in Kz.items():
            coef = {}
            for (b, e) in ((kappa, kv), (kappa, lz), (-1, 4)):
                coef[e] = coef.get(e, 0) + b
            lo, hi = affine_ends(0, [(b, e) for e, b in coef.items()], iv)
            los.append(lo)
            if k in Phi_v and l in Phi_z:
                his.append(hi)
    a_lo[5] = max(los)
    a_hi[5] = max(his)
    wl = [pos(x - s_plus) for x in a_lo]
    wh = [pos(x - s_minus) for x in a_hi]
    # Delta_T = min_Q max_sigma L(Q, sigma)
    best = None
    tsets = set()
    for k in Phi_v:
        for l in Phi_z:
            T = []
            if k == "o" or l == "o":
                T.append(T0)
            if k == "e1" or l == "e1":
                T.append(T1)
            tsets.add(tuple(T))
    for T in tsets:
        vals = []
        for Q in PATHS:
            mx = None
            for sel in itertools.product(*T):
                n = [0] * 6
                for e in Q:
                    n[e] += 1
                for e in sel:
                    n[e] -= 1
                Lv = sum(n[e] * wl[e] for e in range(6) if n[e] > 0) - sum(-n[e] * wh[e] for e in range(6) if n[e] < 0)
                mx = Lv if mx is None or Lv > mx else mx
            vals.append(mx)
        dT = min(vals)
        best = dT if best is None or dT < best else best
    M = mp.mpf(0)
    for x in range(4):
        vals = []
        for p in range(4):
            for pp in range(4):
                if len({x, p, pp}) == 3:
                    vals.append(wh[PID[frozenset((x, p))]] - wl[PID[frozenset((p, pp))]])
        M += pos(min(vals)) / 2
    return pos(best - M), {"Delta": best, "M": M, "a_lo": a_lo, "a_hi": a_hi, "Phi_v": Phi_v, "Phi_z": Phi_z,
                           "tsets": tsets}


# ------------------------------------------------------------------------------------------------ areas
def union_area(disks, n_split=None):
    """area of a union of disks [(cx, cy, r)] in mpmath: integral over x of the length of the union of the
    y-intervals, split at all abscissae where the integrand is not smooth (disk ends, circle intersections)"""
    disks = [(mp.mpf(a), mp.mpf(b), mp.mpf(r)) for (a, b, r) in disks]
    xs = set()
    for (a, b, r) in disks:
        xs.add(a - r)
        xs.add(a + r)
    for t in range(len(disks)):
        for u in range(t + 1, len(disks)):
            (a1, b1, r1), (a2, b2, r2) = disks[t], disks[u]
            dd = mp.sqrt((a2 - a1) ** 2 + (b2 - b1) ** 2)
            if dd == 0 or dd >= r1 + r2 or dd <= abs(r1 - r2):
                continue
            tt = (dd * dd + r1 * r1 - r2 * r2) / (2 * dd)
            h = mp.sqrt(max(r1 * r1 - tt * tt, 0))
            ex, ey = (a2 - a1) / dd, (b2 - b1) / dd
            xs.add(a1 + tt * ex - h * ey)
            xs.add(a1 + tt * ex + h * ey)
    xs = sorted(xs)
    def f(x):
        iv = []
        for (a, b, r) in disks:
            q = r * r - (x - a) ** 2
            if q > 0:
                hq = mp.sqrt(q)
                iv.append((b - hq, b + hq))
        iv.sort()
        tot = mp.mpf(0)
        cur = None
        for (lo, hi) in iv:
            if cur is None or lo > cur[1]:
                if cur is not None:
                    tot += cur[1] - cur[0]
                cur = [lo, hi]
            else:
                cur[1] = max(cur[1], hi)
        if cur is not None:
            tot += cur[1] - cur[0]
        return tot
    total = mp.mpf(0)
    for t in range(len(xs) - 1):
        if xs[t + 1] > xs[t]:
            total += mp.quad(f, [xs[t], xs[t + 1]])
    return total


def lens_area(s, t, rho):
    s, t, rho = mp.mpf(s), mp.mpf(t), mp.mpf(rho)
    if rho >= s + t:
        return mp.mpf(0)
    if rho <= abs(s - t):
        return mp.pi * min(s, t) ** 2
    return (s * s * mp.acos((rho * rho + s * s - t * t) / (2 * rho * s))
            + t * t * mp.acos((rho * rho + t * t - s * s) / (2 * rho * t))
            - mp.sqrt((s + t - rho) * (rho + s - t) * (rho - s + t) * (rho + s + t)) / 2)


def K_exact(U, r0, r1):
    """K(U; r0, r1) of eq. (J6) in mpmath, and the integral of r^6 exp(-r^2 U) over [r0, r1]"""
    U, r0, r1 = mp.mpf(U), mp.mpf(r0), mp.mpf(r1)
    G3 = lambda x: (x * x + 2 * x + 2) * mp.e ** (-x)
    J5 = (G3(U * r0 * r0) - G3(U * r1 * r1)) / (2 * U ** 3)
    phi = lambda r: r ** 5 * mp.e ** (-r * r * U)
    K = r0 * J5 + (r1 - r0) ** 2 / 2 * min(phi(r0), phi(r1))
    I6 = mp.quad(lambda r: r ** 6 * mp.e ** (-r * r * U), [r0, r1])
    return K, I6
