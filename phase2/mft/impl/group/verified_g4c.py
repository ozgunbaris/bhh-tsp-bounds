"""
GROUP TERM W_C OF THE CLAIM Mfc.5t (phase 2, task C2 of 7 December 2026).  This file is cert/verified_g4j.py
(sha256 2027ff5456387c005419bcb971a35afc3fdfc390f23ba24113a42f82e63079af) with the changes listed here; the rest of
the code is unchanged.  It bounds from below
    W_rule(kappa, c) = V4'(kappa, c) - E^o[C_rule(o); Q(o) is a closed group]
for four claims C_rule (argument rule of delta_cell, single_cell and V4_core):
    rule 0  M      the phase-1 degree term, by the phase-1 code path: d = dn(delta_lo - mdeg_hi)  (W of phase 1)
    rule 1  Mfc.5t the claim of mft/design/DESIGN_MFT.md Section 1 (Option 1)
    rule 2  Mft    shares 1/2, F+ partners and {p1, p2} always partners (Option 3 of the design)
    rule 3  M      by the new code path of rules 1 and 2 (a test: it must give the doubles of rule 0)
Bound used (Lemma 7 of DESIGN_MFT.md, refined; proof in README.md Section 3): on a closed group the shares, the
partner sets and the F+ statuses of the claim are functions of the farthest points f(v) in {o, e1, z} and f(z) in
{o, e1, v} (f(o) = e1, f(e1) = o on Dom).  For each pair (f(v), f(z)) in Phi_v x Phi_z of lem:cellD4 (i) the code
forms the lower bound Delta_T of the paths and triples part (lem:cellD4 (iv), (v)) and the upper bound
    Chat_x = min over p != x of s_x(p) * U_x(p),
    U_x(p) = min over the partners p' of p at x of (whi[x p] - wlo[p p'])_+ ,  U_x(p) = whi[x p] without partner,
of each C*_x, and the cell bound is the minimum over the pairs (f(v), f(z)) of Delta_T - (Chat_o + Chat_e1 + Chat_v
+ Chat_z).  Shares and partners for given farthest points (tables CH, CNP, CPP built at import by build_tables):
    s_x(p) = 1/2 + 1/2 ([f(x) = p] - [f(p) = x])          (Mfc.5t; all pairs of a closed group are mutual)
    s_x(p) = 1/2                                          (Mft and M)
    p' is a partner of p at x  iff  f(x) = q  or  S_q in F+, where q is the fourth point of the group
                                                          (Mfc.5t and Mft: F+ partners and N2(x) = G minus {x, f(x)})
    every p' != x, p is a partner                         (M)
    S_q in F+  iff  at least two vertices y of S_q = G minus {q} have f(y) = q  (lem:groupfacts (d)).
Every rounding of Chat is upward; the share 1/2 is applied by half_up, which is exact or rounds upward.
Other changes: V4_core takes the rule, the list of rows i to evaluate (rows not in the list add nothing) and a
sampling modulus (only for estimates; mod = 1 evaluates every coarse cell), and returns the per-row sums as well;
the sum over rows is formed in exact rational arithmetic by run_g4c.py and sum_g4c.py.
The docstring of verified_g4j.py follows.

JOINT GROUP TERM.  This file is cert/verified_g4.py with one change.  It bounds
    W(kappa, c) = V4'(kappa, c) - E^o[M(o); Q(o) is a closed group]
of Theorem "Bound" and Proposition "The integral W" in explore/joint_lemma/prover_B/joint_lemma.tex.
In shape form W is the integral of V4' below with D replaced by D** = D - (M*_o + M*_e1 + M*_v + M*_z), where
    M*_x = (1/2) [ min over ordered pairs (p, p') of different points other than x of (w(x,p) - w(p,p')) ]_+
and w_e = (a_e - s)_+ are the excesses of the shape at the level s, with the numbers a_e defined below.
Change: after each lower bound d = delta_lo(wlo, whi, F) in delta_cell, d becomes dn(d - mdeg_hi(wlo, whi)).
mdeg_hi is an upper bound of the sum of the M*_x on the cell: whi enters w(x,p), wlo enters w(p,p'), and every
rounding is upward.
A nonpositive result adds nothing to the sum, which is valid because D** >= 0 (Lemma "Local maximum" of joint_lemma.tex).
The table MPX and the routine mdeg_hi are new; their code is that of explore/joint_lemma/prover_B/g4_joint/verified_g4j.py.
The last two lines of the docstring of mdeg_hi differ from that file: they state when 0.5 * t is exact.
The names V4_core, V4_lower and single_cell are kept, and in this file they return lower bounds of W.
The rest of this docstring is the docstring of verified_g4.py.

Verified lower bound for the term of closed groups of four points, with the directed rounding of verified.py:

    V4'(kappa, c) = (1/24) int Delta'(o, u, v, z) exp(-A(o, u, v, z)) du dv dz ,          c <= 0 < kappa < 1.

Four points form a closed group when every point has the other three as its three nearest points.
For four points x_0..x_3 let m_i be the distance from x_i to its farthest other point.
A is the area of the union of the disks B(x_i, m_i).
With y_i = kappa m_i + c/2 and w_ij = (y_i + y_j - |x_i - x_j|)_+ ,
    g      = smallest sum of w along a path through the four points,
    Delta' = g - (sum of the smallest excesses of the triples with at least two closed vertices inside the group).

Shape form (draft_section_groups.tex).  The shape (v, z) is the set {o, e1, v, z} with e1 = (1,0).
Dom is the set of the shapes with all six distances <= 1.
On Dom the pair o e1 is the longest, m_o = m_e1 = 1, and a_ij = kappa (m_i + m_j) - d_ij.
The group of size r has the excesses (r a_ij + c)_+ = r (a_ij - s)_+ with s = -c/r.
So Delta'_r = r D(s), where D(s) is Delta' of the shape with the excesses (a_ij - s)_+ .
The triple T_o = {e1, v, z} belongs to the family exactly when o is the farthest point of v or of z.
The triple T_1 = {o, v, z} belongs to it exactly when e1 is the farthest point of v or of z.
    c = 0 :  V4' = (15 pi^(3/2) / 32) int_Dom D(0; v, z) A(v, z)^(-7/2) dv dz                          (rmode 0)
    c <= 0:  V4' = (pi/2) int_Dom int_0^inf r^6 D(-c/r; v, z) exp(-r^2 A(v, z)) dr dv dz               (rmode 1)
             int_{r0}^{r1} r^5 exp(-r^2 A) dr = [Gamma(3, A r0^2) - Gamma(3, A r1^2)] / (2 A^3) =: J5,
             Gamma(3, x) = (x^2 + 2x + 2) exp(-x),
             int_{r0}^{r1} r^6 exp(-r^2 A) dr >= r0 J5 + (1/2) (r1 - r0)^2 min(phi(r0), phi(r1)),
             phi(r) = r^5 exp(-r^2 A)   (phi increases up to its only maximum and decreases after it).

Two grids.  n = 1/h is an integer and q >= 1.
The coarse square Z(i, j) is [i/n, (i+1)/n] x [j/n, (j+1)/n], and a coarse cell is Z(i,j) x Z(k,l) for (v, z).
Every coarse square consists of q x q fine squares of side 1/(n q), and a fine cell is a product of two fine squares.
For rmode 1 the size is cut into the intervals [r_edges[t-1], r_edges[t]].

On a fine cell, and on an interval of the size, the routine uses the following bounds.
  * Intervals of the five distances d_0v, d_1v, d_0z, d_1z, d_vz.  Upper ends are cut at 1, which is valid on Dom.
  * Bounds of the a_ij from  a_ij = max over k, l of [kappa (d_ik + d_jl) - d_ij].
    The lower bound uses all k, l.  The upper bound uses the k, l that can be farthest points for a shape of the cell.
  * D >= min over the sets of triples that can occur, min over the 12 paths Q, max over the selections, of
    sum_{e in Q} w_e - sum of the selected w.  A selection picks one pair in each triple.
    Equal pairs cancel first.  Then positive terms get lower bounds and negative terms get upper bounds.
  * The volume of the fine cell inside Dom is at least N / (n q s)^4.
    N counts the pairs of sub-squares of side 1/(n q s) that lie in B(o,1) and B(e1,1) and have largest mutual
    distance <= 1.  These tests use integers only.
On a coarse cell the routine uses the following bounds.
  * A <= area of B(o,1) u B(e1,1) u B(vc, Rv) u B(zc, Rz).  vc and zc are the centres of the two coarse squares.
    Rv is at least (largest m_v on the cell) + (half diagonal), and Rz likewise.
    This area is at most the smallest of
        U3(v) + |B(zc,Rz)| - max lens(B(zc,Rz), other disk),   U3(z) + |B(vc,Rv)| - max lens(B(vc,Rv), other disk),
        U3(v) + U3(z) - |B(o,1) u B(e1,1)|,
    where U3(x) is the verified bound of verified_union.py for B(o,1) u B(e1,1) u B(xc, Rx).
  * Three symmetries: (v,z) -> (z,v), the reflection in the first axis, and the reflection in the line x = 1/2.
    One coarse cell of every orbit is evaluated and counted with the size of the orbit.
"""
import g4c_env  # noqa: F401  (path of cert/, numba cache in this folder; must precede numba)
import math
import numpy as np
from numba import njit, prange
from verified import up, dn, PI_LO, PI_HI, expneg, lens_bounds
from verified_ext import pow_m72_lo
from verified_union import union3_upper_exact, union_geometry, disk_hi

NREC = 17          # length of the record of a coarse square, see prep_cell2d
KEYBASE = 1 << 13  # n and 2 m must be below this number

# pairs: 0 = (o,e1), 1 = (o,v), 2 = (o,z), 3 = (e1,v), 4 = (e1,z), 5 = (v,z);  points: 0 = o, 1 = e1, 2 = v, 3 = z
PATHE = np.array([[0, 3, 5], [0, 4, 5], [1, 3, 4], [1, 5, 4], [2, 4, 3], [2, 5, 3],
                  [0, 1, 5], [0, 2, 5], [3, 1, 2], [4, 2, 1], [1, 0, 4], [3, 0, 2]], dtype=np.int64)
TRI_O = np.array([3, 4, 5], dtype=np.int64)       # pairs of T_o = {e1, v, z}
TRI_1 = np.array([1, 2, 5], dtype=np.int64)       # pairs of T_1 = {o, v, z}
# joint form (explore/joint_lemma/prover_B): degree terms of the four points of the group.
# For the point x and an ordered pair (p, p') of the other points: MPX[x, k] = (pair x p, pair p p').
_PID = ((-1, 0, 1, 2), (0, -1, 3, 4), (1, 3, -1, 5), (2, 4, 5, -1))
_mpx = []
for _x in range(4):
    _rows = []
    for _p in range(4):
        for _q in range(4):
            if _p != _x and _q != _x and _p != _q:
                _rows.append((_PID[_x][_p], _PID[_p][_q]))
    _mpx.append(_rows)
MPX = np.array(_mpx, dtype=np.int64)               # shape (4, 6, 2)


@njit(cache=True)
def mdeg_hi(wlo, whi):
    """
    Upper bound, over the cell, of the sum over the four points x of the degree terms
        M*_x = (1/2) [ min over ordered pairs (p, p') of the other points of ( w(x,p) - w(p,p') ) ]_+ .
    M*_x is nondecreasing in w(x,p) and nonincreasing in w(p,p'), so the upper bounds whi enter the first
    excess and the lower bounds wlo the second.  All roundings are upward.  The product 0.5 * t is exact for
    t >= 2^-1021; for a smaller t the upward rounding of the sum adds at least 2^-1075, which covers its error.
    """
    tot = 0.0
    for x in range(4):
        mn = np.inf
        for k in range(6):
            t = up(whi[MPX[x, k, 0]] - wlo[MPX[x, k, 1]])
            if t < mn:
                mn = t
        if mn > 0.0:
            tot = up(tot + 0.5 * mn)
    return tot


# ---------------------------------------------------------------- claims of phase 2 on a closed group (task C2)
# Points 0 = o, 1 = e1, 2 = v, 3 = z.  A combination cb = 3 fv + fz (0 <= cb <= 8) fixes the farthest points
# f(v) = FVPT[fv] in {o, e1, z} and f(z) = FZPT[fz] in {o, e1, v}; f(o) = e1 and f(e1) = o on Dom.  The indices fv, fz
# are those of the flags F[fv] and F[3 + fz] of shape_bounds and of the loops of delta_lo.
FVPT = (0, 1, 3)
FZPT = (0, 1, 2)
NRULE = 4
RULE_NAMES = ("M (phase-1 code path)", "Mfc.5t", "Mft", "M (tables of rules 1 and 2)")


def far_of(cb):
    """(f(o), f(e1), f(v), f(z)) of the combination cb"""
    fv, fz = divmod(cb, 3)
    return (1, 0, FVPT[fv], FZPT[fz])


def fplus_of(far):
    """inF[q] is True when S_q = G minus {q} belongs to F+: at least two vertices y of S_q have f(y) = q
    (lem:groupfacts (d))"""
    return tuple(sum(1 for y in range(4) if y != q and far[y] == q) >= 2 for q in range(4))


def share2(rule, far, x, p):
    """2 s_x(p): Mfc.5t 1 + [f(x) = p] - [f(p) = x] (every pair of a closed group is mutual); Mft and M 1"""
    if rule == 1:
        return 1 + (1 if far[x] == p else 0) - (1 if far[p] == x else 0)
    return 1


def is_partner(rule, far, inF, x, p, pp):
    """p' is a partner of p at x.  M: always.  Mfc.5t, Mft: {x, p, p'} = S_q in F+, or {p, p'} = N2(x), that is
    f(x) = q, where q is the fourth point"""
    if rule == 3:
        return True
    q = 6 - x - p - pp
    return far[x] == q or inF[q]


def build_tables():
    """
    CH[rule, cb, x, k]     = 2 s_x(p) in {0, 1, 2} for the k-th point p != x in increasing index order
    CXP[x, k]              = pair id of {x, p}
    CNP[rule, cb, x, k]    = number of partners p' of p at x (0, 1 or 2)
    CPP[rule, cb, x, k, t] = pair id of {p, p'} for the t-th partner (-1 if none)
    Rule 0 uses no table (phase-1 path, mdeg_hi).
    """
    CH = np.zeros((NRULE, 9, 4, 3), np.int64)
    CNP = np.zeros((NRULE, 9, 4, 3), np.int64)
    CPP = np.full((NRULE, 9, 4, 3, 2), -1, np.int64)
    CXP = np.zeros((4, 3), np.int64)
    for x in range(4):
        others = [p for p in range(4) if p != x]
        for k, p in enumerate(others):
            CXP[x, k] = _PID[x][p]
    for rule in (1, 2, 3):
        for cb in range(9):
            far = far_of(cb)
            inF = fplus_of(far)
            for x in range(4):
                others = [p for p in range(4) if p != x]
                for k, p in enumerate(others):
                    CH[rule, cb, x, k] = share2(rule, far, x, p)
                    t = 0
                    for pp in others:
                        if pp != p and is_partner(rule, far, inF, x, p, pp):
                            CPP[rule, cb, x, k, t] = _PID[p][pp]
                            t += 1
                    CNP[rule, cb, x, k] = t
    return CH, CXP, CNP, CPP


CH, CXP, CNP, CPP = build_tables()


@njit(cache=True)
def half_up(t):
    """a double >= t/2 for a double t >= 0: 0.5 * t is exact unless t is subnormal with an odd last bit, and then the
    result is moved one step upward"""
    h = 0.5 * t
    if h + h != t:
        h = up(h)
    return h


@njit(cache=True)
def cdeg_hi(wlo, whi, rule, cb):
    """
    Upper bound, over the cell, of the sum over the four points x of the claims C*_x (rules 1, 2, 3) when the farthest
    points are those of the combination cb:
        Chat_x = min over p != x of s_x(p) U_x(p),  U_x(p) = min over partners p' of (whi[x p] - wlo[p p'])_+ ,
        U_x(p) = whi[x p] without partner;  a share 0 gives Chat_x = 0.
    C*_x = min_p s_x(p) (w_xp - tau_p) with w_xp - tau_p = min over partners of (w_xp - w_pp')_+ (or w_xp), which is
    nondecreasing in w_xp and nonincreasing in w_pp', so C*_x <= Chat_x.  All roundings are upward.
    """
    tot = 0.0
    for x in range(4):
        cx = np.inf
        for k in range(3):
            h = CH[rule, cb, x, k]
            if h == 0:
                cx = 0.0
                break
            e = CXP[x, k]
            npart = CNP[rule, cb, x, k]
            if npart == 0:
                u = whi[e]
            else:
                u = np.inf
                for t in range(npart):
                    d = up(whi[e] - wlo[CPP[rule, cb, x, k, t]])
                    if d < u:
                        u = d
                if u < 0.0:
                    u = 0.0
            if h == 1:
                u = half_up(u)
            if u < cx:
                cx = u
        if cx > 0.0:
            tot = up(tot + cx)
    return tot


# ---------------------------------------------------------------- Gamma(3, x)
@njit(cache=True)
def gamma3_lo(x):
    """lower bound for Gamma(3, x') = (x'^2 + 2 x' + 2) exp(-x') for all 0 <= x' <= x (x >= 0 a double)"""
    e_lo, _ = expneg(x)
    poly = dn(dn(dn(x * x) + 2.0 * x) + 2.0)
    r = dn(poly * e_lo)
    return r if r > 0.0 else 0.0


@njit(cache=True)
def gamma3_hi(x):
    """upper bound for Gamma(3, x') for all x' >= x (x >= 0 a double)"""
    _, e_hi = expneg(x)
    poly = up(up(up(x * x) + 2.0 * x) + 2.0)
    r = up(poly * e_hi)
    return r if r < 2.0 else 2.0


# ---------------------------------------------------------------- grid and distances
@njit(cache=True)
def grid_lo(i, n):
    """lower bound for i/n"""
    if i == 0:
        return 0.0
    return dn(i / n)


@njit(cache=True)
def grid_hi(i, n):
    """upper bound for i/n"""
    if i == 0:
        return 0.0
    return up(i / n)


@njit(cache=True)
def box_norm(xlo, xhi, ylo, yhi):
    """(lo, hi) with lo <= sqrt(x^2 + y^2) <= hi for all x in [xlo, xhi], y in [ylo, yhi]"""
    mx = 0.0
    if xlo > 0.0:
        mx = xlo
    elif xhi < 0.0:
        mx = -xhi
    my = 0.0
    if ylo > 0.0:
        my = ylo
    elif yhi < 0.0:
        my = -yhi
    Mx = max(-xlo, xhi)
    My = max(-ylo, yhi)
    s = dn(dn(mx * mx) + dn(my * my))
    if s < 0.0:
        s = 0.0
    lo = dn(math.sqrt(s))
    if lo < 0.0:
        lo = 0.0
    hi = up(math.sqrt(up(up(Mx * Mx) + up(My * My))))
    return lo, hi


@njit(cache=True)
def u3_unit(R, cx, cy, nstrip, geo, stats):
    """
    upper bound for the area of B((0,0),1) u B((1,0),1) u B((cx,cy),R), cy != 0.
    The reflections in the first axis and in the line x = 1/2 map the two unit disks to themselves, so the centre
    is replaced by (min(cx, 1-cx), |cy|) (exact for 1/2 <= cx <= 1; otherwise the routine is called unreflected).
    """
    ay = abs(cy)
    ax = cx
    if 0.5 < cx <= 1.0:
        ax = 1.0 - cx                      # exact (Sterbenz)
    union_geometry(ax, ay, geo)
    return union3_upper_exact(1.0, 1.0, R, ax, ay, geo, nstrip, stats)


@njit(cache=True)
def square_dist(n, i, j, out):
    """
    out[0:4] = xlo, xhi, ylo, yhi: doubles that enclose the square [i/n, (i+1)/n] x [j/n, (j+1)/n];
    out[4:6] = bounds of the distance to o = (0,0);  out[6:8] = bounds of the distance to e1 = (1,0).
    The upper bounds of the distances are cut at 1, which is valid for shapes of Dom.
    """
    xlo = grid_lo(i, n); xhi = grid_hi(i + 1, n)
    ylo = grid_lo(j, n); yhi = grid_hi(j + 1, n)
    d0l, d0h = box_norm(xlo, xhi, ylo, yhi)
    d1l, d1h = box_norm(dn(xlo - 1.0), up(xhi - 1.0), ylo, yhi)
    if d0h > 1.0:
        d0h = 1.0
    if d1h > 1.0:
        d1h = 1.0
    out[0] = xlo; out[1] = xhi; out[2] = ylo; out[3] = yhi
    out[4] = d0l; out[5] = d0h; out[6] = d1l; out[7] = d1h


@njit(cache=True)
def prep_cell2d(n, i, j, nstrip, rec, geo, stats):
    """
    Record of the coarse square Z(i, j) = [i/n, (i+1)/n] x [j/n, (j+1)/n]:
      rec[0:4]  = xlo, xhi, ylo, yhi   (doubles that enclose the square)
      rec[4:6]  = centre (cx, cy) used for the area bound (doubles)
      rec[6]    = delta >= distance from the centre to every point of the square
      rec[7:9]  = bounds of the distance to o;   rec[9:11] = bounds of the distance to e1  (upper bounds cut at 1)
      rec[11]   = upper bound of |centre|;   rec[12] = upper bound of |centre - e1|
      rec[13]   = R0 = (larger of the two upper bounds) + delta
      rec[14]   = upper bound of the area of B(o,1) u B(e1,1) u B(centre, R0)
      rec[15]   = lower bound of the area of B(centre, R0) n B(o,1);  rec[16] = the same for B(e1,1)
    """
    square_dist(n, i, j, rec)                     # fills rec[0:8]
    xlo = rec[0]; xhi = rec[1]; ylo = rec[2]; yhi = rec[3]
    d0l = rec[4]; d0h = rec[5]; d1l = rec[6]; d1h = rec[7]
    cx = 0.5 * (xlo + xhi); cy = 0.5 * (ylo + yhi)
    dx = max(up(cx - xlo), up(xhi - cx)); dy = max(up(cy - ylo), up(yhi - cy))
    delta = up(math.sqrt(up(up(dx * dx) + up(dy * dy))))
    _, c0h = box_norm(cx, cx, cy, cy)
    _, c1h = box_norm(dn(cx - 1.0), up(cx - 1.0), cy, cy)
    R0 = up(max(d0h, d1h) + delta)
    rec[4] = cx; rec[5] = cy; rec[6] = delta
    rec[7] = d0l; rec[8] = d0h; rec[9] = d1l; rec[10] = d1h; rec[11] = c0h; rec[12] = c1h; rec[13] = R0
    rec[14] = u3_unit(R0, cx, cy, nstrip, geo, stats)
    l0, _ = lens_bounds(R0, 1.0, c0h)
    l1, _ = lens_bounds(R0, 1.0, c1h)
    rec[15] = l0; rec[16] = l1


# ---------------------------------------------------------------- bounds of the shape functions a_ij
@njit(cache=True)
def a_unit(k, k1l, k1h, dl, dh, ql, qh, vzl, vzh, Fown, Foth, Fvz):
    """
    bounds of a = kappa (1 + m) - d for a point x in {v, z} and a unit point p in {o, e1}:
    d = |x - p| in [dl, dh], q = distance of x to the other unit point in [ql, qh], |v - z| in [vzl, vzh],
    m = max(d, q, |v - z|).  a = max over the three candidates for m.  Fown, Foth, Fvz say which of the three
    distances can be the largest one for a shape of the cell.
    """
    lo = dn(k - up(k1h * dh))
    t = dn(dn(k * dn(1.0 + ql)) - dh)
    if t > lo:
        lo = t
    t = dn(dn(k * dn(1.0 + vzl)) - dh)
    if t > lo:
        lo = t
    hi = -np.inf
    if Fown:
        hi = up(k - dn(k1l * dl))
    if Foth:
        t = up(up(k * up(1.0 + qh)) - dl)
        if t > hi:
            hi = t
    if Fvz:
        t = up(up(k * up(1.0 + vzh)) - dl)
        if t > hi:
            hi = t
    return lo, hi


@njit(cache=True)
def shape_bounds(kappa, v0l, v0h, v1l, v1h, z0l, z0h, z1l, z1h, vzl, vzh, alo, ahi, F):
    """
    Bounds alo[e] <= a_e <= ahi[e] for the six pairs e, valid for every shape of Dom whose five distances lie in
    the given intervals (all lower bounds must be at most 1).  F[0], F[1], F[2]: o, e1, z can be the farthest point
    of v; F[3], F[4], F[5]: o, e1, v can be the farthest point of z.
    """
    k = kappa
    k1l = dn(1.0 - k); k1h = up(1.0 - k)
    tkl = dn(2.0 * k - 1.0); tkh = up(2.0 * k - 1.0)
    mvlo = max(v0l, v1l, vzl); mzlo = max(z0l, z1l, vzl)
    F[0] = v0h >= mvlo; F[1] = v1h >= mvlo; F[2] = vzh >= mvlo
    F[3] = z0h >= mzlo; F[4] = z1h >= mzlo; F[5] = vzh >= mzlo
    alo[0] = tkl; ahi[0] = tkh
    lo, hi = a_unit(k, k1l, k1h, v0l, v0h, v1l, v1h, vzl, vzh, F[0], F[1], F[2])
    alo[1] = lo; ahi[1] = hi
    lo, hi = a_unit(k, k1l, k1h, z0l, z0h, z1l, z1h, vzl, vzh, F[3], F[4], F[5])
    alo[2] = lo; ahi[2] = hi
    lo, hi = a_unit(k, k1l, k1h, v1l, v1h, v0l, v0h, vzl, vzh, F[1], F[0], F[2])
    alo[3] = lo; ahi[3] = hi
    lo, hi = a_unit(k, k1l, k1h, z1l, z1h, z0l, z0h, vzl, vzh, F[4], F[3], F[5])
    alo[4] = lo; ahi[4] = hi
    # a_vz = max over k in {o, e1, z}, l in {o, e1, v} of [kappa d_kv + kappa d_lz - d_vz]
    if tkl >= 0.0:
        lo = dn(tkl * vzl)
    else:
        lo = dn(tkl * vzh)
    mv2 = max(v0l, v1l); mz2 = max(z0l, z1l)
    sub = up(k1h * vzh)
    t = dn(dn(k * mz2) - sub)
    if t > lo:
        lo = t
    t = dn(dn(k * mv2) - sub)
    if t > lo:
        lo = t
    t = dn(dn(k * dn(mv2 + mz2)) - vzh)
    if t > lo:
        lo = t
    hi = -np.inf
    hv = F[0] or F[1]; hz = F[3] or F[4]
    Mv2 = 0.0
    if F[0]:
        Mv2 = v0h
    if F[1] and v1h > Mv2:
        Mv2 = v1h
    Mz2 = 0.0
    if F[3]:
        Mz2 = z0h
    if F[4] and z1h > Mz2:
        Mz2 = z1h
    sub = dn(k1l * vzl)
    if F[2] and F[5]:
        if tkh >= 0.0:
            hi = up(tkh * vzh)
        else:
            hi = up(tkh * vzl)
    if F[2] and hz:
        t = up(up(k * Mz2) - sub)
        if t > hi:
            hi = t
    if F[5] and hv:
        t = up(up(k * Mv2) - sub)
        if t > hi:
            hi = t
    if hv and hz:
        t = up(up(k * up(Mv2 + Mz2)) - vzl)
        if t > hi:
            hi = t
    alo[5] = lo; ahi[5] = hi


@njit(cache=True)
def w_bounds(shi, slo, alo, ahi, wlo, whi):
    """bounds of (a_e - s)_+ for s in [slo, shi] (slo >= 0) and a_e in [alo[e], ahi[e]]"""
    for e in range(6):
        t = dn(alo[e] - shi)
        wlo[e] = t if t > 0.0 else 0.0
        t = up(ahi[e] - slo)
        whi[e] = t if t > 0.0 else 0.0


# ---------------------------------------------------------------- lower bound of D
@njit(cache=True)
def path_value_lo(p, wlo, whi, has_o, has_1):
    """
    Lower bound of  max over selections of [sum_{e in Q} w_e - sum of the selected w]  for the path Q = PATHE[p].
    A selection picks one pair in each present triple (T_o when has_o, T_1 when has_1).  A selected pair that lies
    in Q cancels one w_e of Q before the lower bounds wlo (positive terms) and the upper bounds whi (negative
    terms) are inserted.  The result is at least 0: every present triple has a pair in Q, two present triples have
    two different such pairs, and the selection of these pairs leaves a sum of excesses.
    """
    q0 = PATHE[p, 0]; q1 = PATHE[p, 1]; q2 = PATHE[p, 2]
    no = 3 if has_o else 1
    n1 = 3 if has_1 else 1
    bq = 0.0
    for a in range(no):
        ea = TRI_O[a] if has_o else -1
        for b in range(n1):
            eb = TRI_1[b] if has_1 else -2
            pos = 0.0; neg = 0.0
            ua = False; ub = False      # selected pair already cancelled
            for t in range(3):
                e = q0 if t == 0 else (q1 if t == 1 else q2)
                if (not ua) and e == ea:
                    ua = True
                elif (not ub) and e == eb:
                    ub = True
                else:
                    pos = dn(pos + wlo[e])
            if has_o and not ua:
                neg = up(neg + whi[ea])
            if has_1 and not ub:
                neg = up(neg + whi[eb])
            L = dn(pos - neg)
            if L > bq:
                bq = L
    return bq


@njit(cache=True)
def delta_combo_lo(wlo, whi, has_o, has_1):
    """
    Lower bound of  min over the 12 paths Q of max over selections of [sum_{e in Q} w_e - sum of the selected w]
    when T_o is present (has_o) and T_1 is present (has_1).
    A path is skipped when a cheaper lower bound of its value is not below the current minimum: the selection
    inside Q leaves the sum of 3 - (number of present triples) excesses of Q, which is at least the sum of the
    smallest ones.
    """
    ntri = (1 if has_o else 0) + (1 if has_1 else 0)
    # the path with the smallest plain sum is evaluated first (the order has no influence on validity)
    pstar = 0; sbest = np.inf
    for p in range(12):
        sp = wlo[PATHE[p, 0]] + wlo[PATHE[p, 1]] + wlo[PATHE[p, 2]]
        if sp < sbest:
            sbest = sp; pstar = p
    best = path_value_lo(pstar, wlo, whi, has_o, has_1)
    if best <= 0.0:
        return 0.0
    for p in range(12):
        if p == pstar:
            continue
        w0 = wlo[PATHE[p, 0]]; w1 = wlo[PATHE[p, 1]]; w2 = wlo[PATHE[p, 2]]
        # cheap lower bound of the value of this path
        if w0 > w1:
            t = w0; w0 = w1; w1 = t
        if w1 > w2:
            t = w1; w1 = w2; w2 = t
        if w0 > w1:
            t = w0; w0 = w1; w1 = t
        if ntri == 0:
            quick = dn(dn(w0 + w1) + w2)
        elif ntri == 1:
            quick = dn(w0 + w1)
        else:
            quick = w0
        if quick >= best:
            continue
        if ntri == 0:
            val = quick
        else:
            val = path_value_lo(p, wlo, whi, has_o, has_1)
        if val < best:
            best = val
            if best <= 0.0:
                return 0.0
    return best


@njit(cache=True)
def delta_lo(wlo, whi, F):
    """lower bound of D over the cell: minimum of delta_combo_lo over the sets of triples that can occur"""
    best = np.inf
    done0 = False; done1 = False; done2 = False; done3 = False
    for fv in range(3):
        if not F[fv]:
            continue
        for fz in range(3):
            if not F[3 + fz]:
                continue
            has_o = (fv == 0) or (fz == 0)
            has_1 = (fv == 1) or (fz == 1)
            code = (1 if has_o else 0) + (2 if has_1 else 0)
            if code == 0:
                if done0:
                    continue
                done0 = True
            elif code == 1:
                if done1:
                    continue
                done1 = True
            elif code == 2:
                if done2:
                    continue
                done2 = True
            else:
                if done3:
                    continue
                done3 = True
            val = delta_combo_lo(wlo, whi, has_o, has_1)
            if val < best:
                best = val
    return best


@njit(cache=True)
def delta_c_lo(wlo, whi, F, rule):
    """
    Lower bound of the reduced term Delta*_C over the cell (task C2).
      rule 0: dn(delta_lo - mdeg_hi), the operations of cert/verified_g4j.py in the same order.
      rules 1 to 3: minimum over the combinations (f(v), f(z)) in Phi_v x Phi_z (flags F) of
                    dn(Delta_T - cdeg_hi), where Delta_T = delta_combo_lo for the F+ triples of the combination
                    (lem:cellD4 (iv); it depends on the combination only through the code of (has_o, has_1) and is
                    computed once per code).
    Every Delta_T is >= 0 and every cdeg_hi is >= 0, so a combination with Delta_T = 0 gives a bound <= 0; the routine
    then returns at once (a bound <= 0 adds nothing to the sum).
    """
    if rule == 0:
        d = delta_lo(wlo, whi, F)
        return dn(d - mdeg_hi(wlo, whi))
    best = np.inf
    dc0 = -1.0; dc1 = -1.0; dc2 = -1.0; dc3 = -1.0          # -1: not computed yet (computed values are >= 0)
    for fv in range(3):
        if not F[fv]:
            continue
        for fz in range(3):
            if not F[3 + fz]:
                continue
            has_o = (fv == 0) or (fz == 0)
            has_1 = (fv == 1) or (fz == 1)
            code = (1 if has_o else 0) + (2 if has_1 else 0)
            if code == 0:
                if dc0 < 0.0:
                    dc0 = delta_combo_lo(wlo, whi, has_o, has_1)
                dt = dc0
            elif code == 1:
                if dc1 < 0.0:
                    dc1 = delta_combo_lo(wlo, whi, has_o, has_1)
                dt = dc1
            elif code == 2:
                if dc2 < 0.0:
                    dc2 = delta_combo_lo(wlo, whi, has_o, has_1)
                dt = dc2
            else:
                if dc3 < 0.0:
                    dc3 = delta_combo_lo(wlo, whi, has_o, has_1)
                dt = dc3
            if dt <= 0.0:
                return 0.0
            d = dn(dt - cdeg_hi(wlo, whi, rule, 3 * fv + fz))
            if d < best:
                best = d
                if best <= 0.0:
                    return best
    return best


@njit(cache=True)
def g_lo_sub_hi(wlo, whi, F):
    """
    (lower bound of g, upper bound of the subtracted terms) over the cell:
    g >= min over the 12 paths of the sum of the lower bounds;  subtracted terms <= largest value, over the sets
    of triples that can occur, of the sum of the smallest upper bounds in each present triple.
    """
    g = np.inf
    for p in range(12):
        s = dn(dn(wlo[PATHE[p, 0]] + wlo[PATHE[p, 1]]) + wlo[PATHE[p, 2]])
        if s < g:
            g = s
    to = min(whi[3], whi[4], whi[5]); t1 = min(whi[1], whi[2], whi[5])
    sub = 0.0
    for fv in range(3):
        if not F[fv]:
            continue
        for fz in range(3):
            if not F[3 + fz]:
                continue
            s = 0.0
            if fv == 0 or fz == 0:
                s = to
            if fv == 1 or fz == 1:
                s = up(s + t1)
            if s > sub:
                sub = s
    return g, sub


@njit(cache=True)
def delta_cell(kappa, c, v0l, v0h, v1l, v1h, z0l, z0h, z1l, z1h, vzl, vzh, r_edges, rmode, wt, alo, ahi, wlo, whi, F, S, dbg, want_dbg, rule):
    """
    Lower bounds of D on a cell of shapes whose five distances lie in the given intervals (upper bounds cut at 1).
    Task C2: D is Delta' minus the claims of the rule (argument rule, see delta_c_lo).
      rmode 0 (c = 0): one bound D >= d of D(0) = Delta' of the shape; S[0] is increased by wt * d.
      rmode 1: for every interval t = 1..nr of the size a bound D(-c/r) >= d_t for r in [r_edges[t-1], r_edges[t]];
               S[t-1] is increased by wt * d_t.
    All additions are rounded downward.  Returns True when a positive bound was added.
    dbg[0] receives the bound d (rmode 1: for the first interval).  With want_dbg, dbg[1] and dbg[2] receive the
    lower bound of g and the upper bound of the subtracted terms for the same interval.
    """
    dbg[0] = 0.0; dbg[1] = 0.0; dbg[2] = 0.0
    if vzl > 1.0 or v0l > 1.0 or v1l > 1.0 or z0l > 1.0 or z1l > 1.0:
        return False                                 # no shape of the cell belongs to Dom
    shape_bounds(kappa, v0l, v0h, v1l, v1h, z0l, z0h, z1l, z1h, vzl, vzh, alo, ahi, F)
    if rmode == 0 or c == 0.0:
        w_bounds(0.0, 0.0, alo, ahi, wlo, whi)
        d = delta_c_lo(wlo, whi, F, rule)           # Delta' minus the claims of the group (rule 0: phase 1)
        dbg[0] = d
        if want_dbg:
            gl, sh = g_lo_sub_hi(wlo, whi, F)
            dbg[1] = gl; dbg[2] = sh
        if d <= 0.0:
            return False
        add = dn(wt * d)
        if rmode == 0:
            S[0] = dn(S[0] + add)
        else:
            for t in range(r_edges.shape[0] - 1):
                S[t] = dn(S[t] + add)
        return True
    nr = r_edges.shape[0] - 1
    mc = -c
    # a positive bound needs three pairs with a positive lower bound of the excess; a3 is the third largest alo
    a1 = -np.inf; a2 = -np.inf; a3 = -np.inf
    for e in range(6):
        x = alo[e]
        if x > a1:
            a3 = a2; a2 = a1; a1 = x
        elif x > a2:
            a3 = a2; a2 = x
        elif x > a3:
            a3 = x
    pos = False
    for t in range(1, nr + 1):
        r0 = r_edges[t - 1]; r1 = r_edges[t]
        if r0 <= 0.0:
            if t == 1:
                dbg[0] = 0.0
            continue
        shi = up(mc / r0)
        if t > 1 and a3 <= shi:
            continue
        slo = dn(mc / r1)
        w_bounds(shi, slo, alo, ahi, wlo, whi)
        d = delta_c_lo(wlo, whi, F, rule)           # Delta' minus the claims of the group (rule 0: phase 1)
        if t == 1:
            dbg[0] = d
            if want_dbg:
                gl, sh = g_lo_sub_hi(wlo, whi, F)
                dbg[1] = gl; dbg[2] = sh
        if d > 0.0:
            S[t - 1] = dn(S[t - 1] + dn(wt * d))
            pos = True
    return pos


# ---------------------------------------------------------------- area of the union on a coarse cell
@njit(cache=True)
def area_cell(recv, recz, nstrip, geo, stats, dbg):
    """
    Upper bound of the area A(v, z) of B(o,1) u B(e1,1) u B(v, m_v) u B(z, m_z) for all shapes (v, z) of Dom with
    v in the coarse square of recv and z in the coarse square of recz.  dbg[3:6] receive the bound and Rv, Rz.
    """
    v0h = recv[8]; v1h = recv[10]; z0h = recz[8]; z1h = recz[10]
    _, vzh = box_norm(dn(recv[0] - recz[1]), up(recv[1] - recz[0]), dn(recv[2] - recz[3]), up(recv[3] - recz[2]))
    if vzh > 1.0:
        vzh = 1.0
    mv = max(v0h, v1h); mz = max(z0h, z1h)
    if vzh > mv:
        Rv = up(vzh + recv[6])
        U3v = u3_unit(Rv, recv[4], recv[5], nstrip, geo, stats)
        lv0, _ = lens_bounds(Rv, 1.0, recv[11]); lv1, _ = lens_bounds(Rv, 1.0, recv[12])
    else:
        Rv = recv[13]; U3v = recv[14]; lv0 = recv[15]; lv1 = recv[16]
    if vzh > mz:
        Rz = up(vzh + recz[6])
        U3z = u3_unit(Rz, recz[4], recz[5], nstrip, geo, stats)
        lz0, _ = lens_bounds(Rz, 1.0, recz[11]); lz1, _ = lens_bounds(Rz, 1.0, recz[12])
    else:
        Rz = recz[13]; U3z = recz[14]; lz0 = recz[15]; lz1 = recz[16]
    if recv[4] == recz[4] and recv[5] == recz[5]:
        # equal centres: the smaller of the two disks is their intersection
        Rm = Rv if Rv < Rz else Rz
        lvz = dn(PI_LO * dn(Rm * Rm))
    else:
        _, cvz = box_norm(dn(recv[4] - recz[4]), up(recv[4] - recz[4]), dn(recv[5] - recz[5]), up(recv[5] - recz[5]))
        lvz, _ = lens_bounds(Rv, Rz, cvz)
    lz = max(lz0, lz1, lvz); lv = max(lv0, lv1, lvz)
    # |B(o,1) u B(e1,1)| = 4 pi/3 + sqrt(3)/2
    U2lo = dn(dn(dn(4.0 * PI_LO) / 3.0) + 0.5 * dn(math.sqrt(3.0)))
    A = up(up(U3v + disk_hi(Rz)) - lz)
    t = up(up(U3z + disk_hi(Rv)) - lv)
    if t < A:
        A = t
    t = up(up(U3v + U3z) - U2lo)
    if t < A:
        A = t
    dbg[3] = A; dbg[4] = Rv; dbg[5] = Rz
    return A


# ---------------------------------------------------------------- size integral
@njit(cache=True)
def edge_bounds(A, r):
    """
    For doubles A > 0 and r >= 0 returns (glo, ghi, plo):
      glo <= Gamma(3, A r^2) <= ghi   and   plo <= phi(r) = r^5 exp(-A r^2).
    x = A r^2 lies in [xlo, xhi].  One enclosure [elo, ehi] of exp(-xlo) is computed;
    exp(-x) <= ehi for x >= xlo, and exp(-x) >= exp(-xhi) >= elo (1 - (xhi - xlo)) for x <= xhi.
    Gamma(3, x) = (x^2 + 2x + 2) exp(-x) decreases in x.
    """
    xlo = dn(dn(A * r) * r)
    if xlo < 0.0:
        xlo = 0.0
    xhi = up(up(A * r) * r)
    elo, ehi = expneg(xlo)
    d = up(xhi - xlo)
    f = dn(1.0 - d)
    if f < 0.0:
        f = 0.0
    elo2 = dn(elo * f)
    ghi = up(up(up(up(xlo * xlo) + 2.0 * xlo) + 2.0) * ehi)
    if ghi > 2.0:
        ghi = 2.0
    glo = dn(dn(dn(dn(xhi * xhi) + 2.0 * xhi) + 2.0) * elo2)
    if glo < 0.0:
        glo = 0.0
    r2 = dn(r * r)
    r5 = dn(dn(r2 * r2) * r)
    plo = 0.0
    if r5 > 0.0:
        plo = dn(r5 * elo2)
    return glo, ghi, plo


@njit(cache=True)
def size_sum(A, r_edges, rmode, S):
    """
    rmode 0: lower bound of S[0] * A'^(-7/2) for all A' <= A.
    rmode 1: lower bound of  sum_t S[t-1] * int_{r_{t-1}}^{r_t} r^6 exp(-r^2 A') dr  for all A' <= A, from
             int r^6 exp(-r^2 A) dr >= r0 [Gamma(3, A r0^2) - Gamma(3, A r1^2)] / (2 A^3)
                                       + (1/2) (r1 - r0)^2 min(phi(r0), phi(r1)).
    S[t] >= 0.  Both integrals decrease in A, so the value at A bounds the value at every smaller area.
    """
    if rmode == 0:
        return dn(S[0] * pow_m72_lo(A))
    nr = r_edges.shape[0] - 1
    inv = dn(1.0 / up(2.0 * up(up(A * A) * A)))
    tot = 0.0
    g_prev = 0.0; p_prev = 0.0
    have_prev = False
    for t in range(1, nr + 1):
        if S[t - 1] <= 0.0:
            have_prev = False
            continue
        r0 = r_edges[t - 1]; r1 = r_edges[t]
        if not have_prev:
            g_prev, _, p_prev = edge_bounds(A, r0)
        g1lo, g1hi, p1 = edge_bounds(A, r1)
        diff = dn(g_prev - g1hi)
        if diff < 0.0:
            diff = 0.0
        pm = p_prev if p_prev < p1 else p1
        dr = dn(r1 - r0)
        w = dn(dn(r0 * dn(diff * inv)) + dn(dn(0.5 * dn(dr * dr)) * pm))
        if w > 0.0:
            tot = dn(tot + dn(S[t - 1] * w))
        g_prev = g1lo
        p_prev = p1
        have_prev = True
    return tot


# ---------------------------------------------------------------- volume inside Dom (integers only)
@njit(cache=True)
def lens_flags_cell(n, s, i, j, fl):
    """
    fl[a, b] = 1 when the sub-square (a, b) of the square [i/n, (i+1)/n] x [j/n, (j+1)/n] lies in B(o,1) and in
    B(e1,1); returns the number of ones.  The sub-squares have side 1/(n s).
    """
    N = n * s
    cnt = 0
    for a in range(s):
        X = i * s + a                      # the sub-square is [X, X+1] x [Y, Y+1] in units of 1/N
        Mx0 = max(abs(X), abs(X + 1)); Mx1 = max(abs(X - N), abs(X + 1 - N))
        for b in range(s):
            Y = j * s + b
            My = max(abs(Y), abs(Y + 1))
            if Mx0 * Mx0 + My * My <= N * N and Mx1 * Mx1 + My * My <= N * N:
                fl[a, b] = 1; cnt += 1
            else:
                fl[a, b] = 0
    return cnt


@njit(cache=True)
def pair_count(n, s, i, j, k, l, flv, cntv, flz, cntz):
    """
    Number of pairs (p, q) of sub-squares, p in the square (i, j) and q in the square (k, l) of the grid with n
    squares per unit, with p and q inside both unit disks and |x - x'| <= 1 for all x in p, x' in q.
    All tests are comparisons of integers.
    """
    if cntv == 0 or cntz == 0:
        return 0
    N = n * s
    di = abs(i - k); dj = abs(j - l)
    if (di + 1) * (di + 1) + (dj + 1) * (dj + 1) <= n * n:
        return cntv * cntz
    ei = di - 1 if di > 0 else 0
    ej = dj - 1 if dj > 0 else 0
    if ei * ei + ej * ej >= n * n:
        return 0
    tot = 0
    if cntv == s * s and cntz == s * s:
        for tx in range(-(s - 1), s):
            ax = abs((i - k) * s + tx) + 1
            for ty in range(-(s - 1), s):
                ay = abs((j - l) * s + ty) + 1
                if ax * ax + ay * ay <= N * N:
                    tot += (s - abs(tx)) * (s - abs(ty))
        return tot
    for a in range(s):
        for b in range(s):
            if flv[a, b] == 0:
                continue
            for a2 in range(s):
                ax = abs((i - k) * s + a - a2) + 1
                for b2 in range(s):
                    if flz[a2, b2] == 0:
                        continue
                    ay = abs((j - l) * s + b - b2) + 1
                    if ax * ax + ay * ay <= N * N:
                        tot += 1
    return tot


# ---------------------------------------------------------------- symmetry
@njit(cache=True)
def cell_key(a, b, c, d, m):
    return ((a * KEYBASE + (b + m)) * KEYBASE + c) * KEYBASE + (d + m)


@njit(cache=True)
def cell_hash(a, b, c, d):
    """a nonnegative pseudo-random integer of the coarse cell (a, b, c, d) (indices shifted to be >= 0), for samples;
    int64 products wrap around"""
    h = a * 2654435761 + b
    h = h * 2246822519 + c
    h = h * 3266489917 + d
    h = h * 668265263 + (h >> 29)
    return h & 0x7FFFFFFF


@njit(cache=True)
def orbit_size(n, m, i, j, k, l, kw):
    """
    The group generated by (i,j,k,l) -> (k,l,i,j), (i,-1-j,k,-1-l) and (n-1-i,j,n-1-k,l) acts on the coarse cells.
    Returns 0 when (i,j,k,l) is not the smallest index of its orbit in the order of the dictionary, and the size
    of the orbit otherwise.  cell_key maps an index to an integer with the same order.
    kw is work space of length 8.
    """
    c = 0
    for s1 in range(2):
        for s2 in range(2):
            for s3 in range(2):
                a = i; b = j; cc = k; d = l
                if s1 == 1:
                    b = -1 - b; d = -1 - d
                if s2 == 1:
                    t = a; a = cc; cc = t
                    t = b; b = d; d = t
                if s3 == 1:
                    a = n - 1 - a; cc = n - 1 - cc
                kw[c] = cell_key(a, b, cc, d, m)
                c += 1
    k0 = kw[0]
    for t in range(1, 8):
        if kw[t] < k0:
            return 0
    size = 0
    for t in range(8):
        new = True
        for u in range(t):
            if kw[u] == kw[t]:
                new = False
                break
        if new:
            size += 1
    return size


# ---------------------------------------------------------------- one fine cell (for tests)
@njit(cache=True)
def single_cell(kappa, c, n, q, s, i, j, k, l, a, b, a2, b2, r_edges, rmode, nstrip, dbg, rule):
    """
    The fine cell with the fine squares (q i + a, q j + b) and (q k + a2, q l + b2) inside the coarse cell
    (i, j, k, l), computed with the routines of V4_core.  Returns (val, N):
      N   = integer volume count of the fine cell (its volume inside Dom is at least N / (n q s)^4);
      val = lower bound, valid for every shape of the fine cell that belongs to Dom, of
            D(0) A^(-7/2) (rmode 0)  or of  sum over the intervals of int r^6 D(-c/r) exp(-r^2 A) dr (rmode 1).
    dbg (length 8): 0 bound of D (first interval), 1 lower bound of g, 2 upper bound of the subtracted terms,
    3 upper bound of A on the coarse cell, 4 Rv, 5 Rz, 6 and 7 bounds of d_vz on the fine cell.
    """
    nf = n * q
    recv = np.zeros(NREC); recz = np.zeros(NREC); geo = np.zeros(16); stats = np.zeros(6)
    alo = np.zeros(6); ahi = np.zeros(6); wlo = np.zeros(6); whi = np.zeros(6); F = np.zeros(6, np.bool_)
    fv = np.zeros(8); fz = np.zeros(8)
    flv = np.zeros((s, s), np.uint8); flz = np.zeros((s, s), np.uint8)
    for t in range(8):
        dbg[t] = 0.0
    iv = q * i + a; jv = q * j + b; iz = q * k + a2; jz = q * l + b2
    cntv = lens_flags_cell(nf, s, iv, jv, flv); cntz = lens_flags_cell(nf, s, iz, jz, flz)
    N = pair_count(nf, s, iv, jv, iz, jz, flv, cntv, flz, cntz)
    square_dist(nf, iv, jv, fv); square_dist(nf, iz, jz, fz)
    vzl, vzh = box_norm(dn(fv[0] - fz[1]), up(fv[1] - fz[0]), dn(fv[2] - fz[3]), up(fv[3] - fz[2]))
    if vzh > 1.0:
        vzh = 1.0
    dbg[6] = vzl; dbg[7] = vzh
    nS = 1 if rmode == 0 else r_edges.shape[0] - 1
    S = np.zeros(nS)
    pos = delta_cell(kappa, c, fv[4], fv[5], fv[6], fv[7], fz[4], fz[5], fz[6], fz[7], vzl, vzh, r_edges, rmode, 1.0,
                     alo, ahi, wlo, whi, F, S, dbg, True, rule)
    prep_cell2d(n, i, j, nstrip, recv, geo, stats)
    prep_cell2d(n, k, l, nstrip, recz, geo, stats)
    A = area_cell(recv, recz, nstrip, geo, stats, dbg)
    val = 0.0
    if pos:
        val = size_sum(A, r_edges, rmode, S)
    return val, N


# ---------------------------------------------------------------- the sum
@njit(parallel=True, cache=True)
def V4_core(kappa, c, n, q, s, r_edges, rmode, nstrip, rule, rows, smod, sres):
    """
    Returns (value, acc, info).  value is the lower bound described in V4_lower, for the claim of the argument rule,
    summed over the rows listed in rows.  Task C2 changes:
      rule      : 0 to 3, see the docstring of the module;
      rows      : int64 array of distinct row indices i, 0 <= i < (n + 1) // 2; the other rows add nothing (omitting
                  terms keeps a lower bound, prop:cells4);
      smod, sres: a coarse cell is evaluated only when cell_hash(i, j, k, l) % smod == sres (smod = 1: every cell);
                  only for estimates of cost and value on a sample;
      acc[i]    : the downward-rounded sum of |Sigma C| * (cell value) over the coarse cells of row i (0 for rows
                  not evaluated); value = dn(dn(const * dn-sum over i of acc[i]) / N4) as in cert/verified_g4j.py, so
                  with all rows, rule 0 and smod = 1 the value is the double of cert/verified_g4j.V4_core.
    Invalid arguments give (0, zeros, zeros), a valid lower bound.
    info[0] = number of evaluated coarse cells, info[1] = number of coarse cells with a positive value,
    info[2] = number of fine cells with a positive volume count, info[3] = sum of N * orbit size over the fine
    cells (the covered volume of Dom is info[3] / (n q s)^4), info[4:10] = case counts of the union routine
    (index 9 = strip bound).
    """
    m = int(math.ceil(0.8660254037844387 * n)) + 1          # (m - 1)/n >= sqrt(3)/2: the squares cover the lens
    nh = (n + 1) // 2
    if nh < 1:
        nh = 1
    # invalid arguments give the value 0, a valid lower bound: constants out of range, the closed form of the size
    # integral with c < 0, and grids whose cell codes would not be distinct (2 m must not exceed KEYBASE)
    if not (kappa > 0.0 and kappa < 1.0 and c <= 0.0) or (rmode == 0 and c != 0.0) or 2 * m > KEYBASE or n < 4:
        return 0.0, np.zeros(nh), np.zeros(10)
    if rule < 0 or rule >= NRULE or smod < 1 or sres < 0 or sres >= smod:
        return 0.0, np.zeros(nh), np.zeros(10)
    seen = np.zeros(nh, np.int64)
    for ii in range(rows.shape[0]):
        if rows[ii] < 0 or rows[ii] >= nh:
            return 0.0, np.zeros(nh), np.zeros(10)
        seen[rows[ii]] += 1
        if seen[rows[ii]] > 1:
            return 0.0, np.zeros(nh), np.zeros(10)
    nf = n * q; mf = m * q
    nS = 1 if rmode == 0 else r_edges.shape[0] - 1
    REC = np.zeros((n, 2 * m, NREC))
    CC = np.zeros((n, 2 * m), np.int64)
    FD = np.zeros((nf, 2 * mf, 8))
    FL = np.zeros((nf, 2 * mf, s, s), np.uint8)
    CNT = np.zeros((nf, 2 * mf), np.int64)
    geo0 = np.zeros(16); stats0 = np.zeros(6)
    for i in range(nf):
        for j in range(-mf, mf):
            cn = lens_flags_cell(nf, s, i, j, FL[i, j + mf])
            CNT[i, j + mf] = cn
            if cn > 0:
                square_dist(nf, i, j, FD[i, j + mf])
                CC[i // q, (j + mf) // q] += cn
    for i in range(n):
        for j in range(-m, m):
            if CC[i, j + m] > 0:
                prep_cell2d(n, i, j, nstrip, REC[i, j + m], geo0, stats0)
    acc = np.zeros(nh)
    info = np.zeros((nh, 10))
    for ii in prange(rows.shape[0]):
        i = rows[ii]
        alo = np.zeros(6); ahi = np.zeros(6); wlo = np.zeros(6); whi = np.zeros(6); F = np.zeros(6, np.bool_)
        geo = np.zeros(16); stats = np.zeros(6); dbg = np.zeros(8); kw = np.zeros(8, np.int64)
        S = np.zeros(nS)
        tot = 0.0
        for j in range(-m, m):
            if CC[i, j + m] == 0:
                continue
            for k in range(i, n - i):
                for l in range(-m, m):
                    if CC[k, l + m] == 0:
                        continue
                    osz = orbit_size(n, m, i, j, k, l, kw)
                    if osz == 0:
                        continue
                    # no pair of points of the two coarse squares is within distance 1: integer test
                    di = abs(i - k); dj = abs(j - l)
                    ei = di - 1 if di > 0 else 0
                    ej = dj - 1 if dj > 0 else 0
                    if ei * ei + ej * ej >= n * n:
                        continue
                    if smod > 1 and cell_hash(i, j + m, k, l + m) % smod != sres:
                        continue
                    info[i, 0] += 1.0
                    for t in range(nS):
                        S[t] = 0.0
                    anypos = False
                    for a in range(q):
                        iv = q * i + a
                        for b in range(q):
                            jv = q * j + b + mf
                            cntv = CNT[iv, jv]
                            if cntv == 0:
                                continue
                            fv = FD[iv, jv]
                            for a2 in range(q):
                                iz = q * k + a2
                                for b2 in range(q):
                                    jz = q * l + b2 + mf
                                    cntz = CNT[iz, jz]
                                    if cntz == 0:
                                        continue
                                    N = pair_count(nf, s, iv, jv - mf, iz, jz - mf, FL[iv, jv], cntv, FL[iz, jz], cntz)
                                    if N == 0:
                                        continue
                                    info[i, 2] += 1.0
                                    info[i, 3] += float(N) * osz
                                    fz = FD[iz, jz]
                                    vzl, vzh = box_norm(dn(fv[0] - fz[1]), up(fv[1] - fz[0]), dn(fv[2] - fz[3]), up(fv[3] - fz[2]))
                                    if vzh > 1.0:
                                        vzh = 1.0
                                    if delta_cell(kappa, c, fv[4], fv[5], fv[6], fv[7], fz[4], fz[5], fz[6], fz[7], vzl, vzh,
                                                  r_edges, rmode, float(N), alo, ahi, wlo, whi, F, S, dbg, False, rule):
                                        anypos = True
                    if anypos:
                        A = area_cell(REC[i, j + m], REC[k, l + m], nstrip, geo, stats, dbg)
                        val = size_sum(A, r_edges, rmode, S)
                        if val > 0.0:
                            info[i, 1] += 1.0
                            tot = dn(tot + dn(float(osz) * val))
        acc[i] = tot
        for t in range(6):
            info[i, 4 + t] = stats[t]
    ssum = 0.0
    for i in range(nh):
        ssum = dn(ssum + acc[i])
    Nq = float(n * q * s)
    N4 = Nq * Nq * Nq * Nq                                                   # exact for n q s <= 8192
    if rmode == 0:
        const = dn(dn(dn(15.0 * PI_LO) * dn(math.sqrt(PI_LO))) / 32.0)     # 15 pi^(3/2) / 32
    else:
        const = 0.5 * PI_LO                                                  # pi / 2
    value = dn(dn(const * ssum) / N4)
    out = np.zeros(10)
    for i in range(nh):
        for t in range(10):
            out[t] += info[i, t]
    for t in range(6):
        out[4 + t] += stats0[t]
    return value, acc, out


def V4_lower(kappa, c, h, q=1, s=4, r_edges=None, rmode=None, nstrip=1000, return_info=False, rule=1, rows=None):
    """
    Lower bound for V4'(kappa, c), the expected sum per unit area of Delta' over the closed groups of four points.
    Task C2: lower bound of W_rule = V4' minus the claims of the rule (default rule 1, Mfc.5t), over the listed rows.

      h       : side of the coarse squares; 1/h must be an integer n >= 4 (the grid points are i/n)
      q       : every coarse square consists of q x q fine squares; Delta' is bounded on the fine cells and the
                area on the coarse cells
      s       : every fine square is cut into s x s sub-squares for the lower bound of the volume inside Dom
      rmode 0 : c = 0, size integrated in closed form (default for c = 0)
      rmode 1 : intervals r_edges[t-1] <= r <= r_edges[t] of the size (default for c < 0); the part of the integral
                outside [r_edges[0], r_edges[-1]] is dropped
      nstrip  : number of strips of the fallback of the union-area routine
    Requires 0 < kappa < 1, c <= 0 and n q s <= 8192.  The result is a double; every rounding is directed downward.
    """
    n = int(round(1.0 / h))
    if not (n >= 4 and abs(n * h - 1.0) < 1e-9):
        raise ValueError("1/h must be an integer, at least 4")
    if not (0.0 < kappa < 1.0 and c <= 0.0 and q >= 1 and s >= 1 and n * q * s <= 8192 and nstrip >= 1):
        raise ValueError("invalid parameters")
    if rmode is None:
        rmode = 0 if c == 0.0 else 1
    if rmode == 0:
        if c != 0.0:
            raise ValueError("rmode 0 requires c = 0")
        re = np.array([0.0, 1.0])
    else:
        re = np.ascontiguousarray(r_edges, dtype=np.float64)
        if re.ndim != 1 or re.shape[0] < 2 or re[0] < 0.0 or not np.all(np.diff(re) > 0.0):
            raise ValueError("r_edges must be increasing and nonnegative")
    nh = (n + 1) // 2
    rw = np.arange(nh, dtype=np.int64) if rows is None else np.ascontiguousarray(rows, dtype=np.int64)
    value, acc, info = V4_core(float(kappa), float(c), n, int(q), int(s), re, int(rmode), int(nstrip), int(rule), rw, 1, 0)
    if return_info:
        return value, info
    return value


def r_grid(r_first, r_last, nr):
    """nr intervals of equal width between r_first and r_last"""
    return np.array([r_first + (r_last - r_first) * t / nr for t in range(nr + 1)])


def r_grid_geom(r_first, r_last, ratio):
    """edges r_first, r_first * ratio, ... up to the first edge at or above r_last"""
    e = [r_first]
    while e[-1] < r_last:
        e.append(e[-1] * ratio)
    return np.array(e)
