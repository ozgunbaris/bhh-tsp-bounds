"""Exact rational recombination of the final bounds of paper/bhh_bounds.tex from the logged doubles of the production
routines and of the independent programs (row "final sums" of explore/independent_checks/PLAN.md).

Written from the formulas of the paper only (proof of Theorem thm:main in Section 8.7, Proposition prop:first,
Proposition prop:d2, Theorem ub:thm:main); the scripts cert/final_bound*.py were not read.
Every number below is a Fraction: a double enters as Fraction(float) (its exact value), a decimal of the paper as
Fraction(str).  A bound that holds if EITHER program is correct takes the larger of two upper bounds and the
smaller of two lower bounds.

usage: python3 recombine.py
"""
from fractions import Fraction as F
from decimal import Decimal, ROUND_FLOOR, ROUND_CEILING, getcontext

getcontext().prec = 60


def dec(x, digits, mode):
    """Fraction x rounded to `digits` decimals, downward (ROUND_FLOOR) or upward (ROUND_CEILING), as a string"""
    q = Decimal(1).scaleb(-digits)
    return str((Decimal(x.numerator) / Decimal(x.denominator)).quantize(q, rounding=mode))


def lo(x, d=12):
    return dec(x, d, ROUND_FLOOR)


def hi(x, d=12):
    return dec(x, d, ROUND_CEILING)


fails = 0


def check(name, ok):
    global fails
    fails += not ok
    print(f"  {'PASS' if ok else 'FAIL'}  {name}")


# ---- logged doubles (production routines)
P = dict(
    J=0.5877231542681512,            # J_upper, job bhh-c08-fine, cert/results/cluster_log.txt
    T=0.017684669298083384,          # T3_lower_u, job bhh-c08-t-finer
    T2=0.005914406741295985,         # T2p_lower_u2, job bhh-c08-fine
    T3hi=0.0014088452811669492,      # T3j_lower_u, job bhh-t3-c08
    T3lo=4.5469731517664424e-05,     # T3j_low_lower_u, job bhh-t3-c08
    A=float.fromhex('0x1.17bf77ebfb99dp-11'),   # run_ao.py, cert/results/gaps_log.txt
    J7=0.5615710288383299,           # J_upper, Section 7, cert/results/verified_log.txt
    T7=0.01613949299374354,          # T_lower, Section 7 (strip bound)
    J2=0.37286748331875574,          # J_upper with d_2, Proposition prop:d2
    g=0.8355995493792606,            # g_verified, job bhh-ub-s5a, and the rerun in job bhh-ub-s5-check
)
# ---- logged doubles (independent programs)
I = dict(
    J=0.5877231542406642,            # jind.py upper sum, job bhh-j-indep (196608 x 131072)
    J_lower=0.5875455390019468,      # jind.py lower sum, same job
    A=0.0005335768218190691,         # run_gap.py lower bound, final grid (Mac)
    A_upper=0.0005335768226671162,   # run_gap.py upper bound on the same cells
    J7=0.5615710288309008,           # jind.py upper sum, 49152 x 32768, (0.555, -0.12) (Mac)
    T7=0.016206683535666136,         # second program for T, paper mode, grid of Section 7 (Mac)
    J2=0.3728674833161835,           # jind.py upper sum with k = 2, (0.6047, -0.0764) (Mac)
    g=0.8355995493705973,            # ub_check.py upper pass on the table of the rerun, job bhh-ub-s5-check
    g_lower=0.8355995493703662,      # ub_check.py lower pass, same job
)
# ---- decimals stated in the paper (macros of lines 41-76 and Tables tab:results, tab:ext)
M = dict(K=F('0.9325'), J=F('0.5877231543'), T=F('0.0176846692'), T2=F('0.0059144067'),
         T3hi=F('0.00140884528'), T3lo=F('0.00004546973'), T3=F('0.0014543150'), A=F('0.0005335768'),
         B2=F('0.6622374'), B3=F('0.6636918'), B4=F('0.6642253'), Bshort=F('0.6642'),
         K7=F('0.9206249999'), J7=F('0.5615710289'), T7=F('0.0161394929'), B7=F('0.6559789785'), B7short=F('0.6559'),
         J2=F('0.3728674834'), d2short=F('0.6442'), UB=F('0.8355996'), UBshort=F('0.8356'))
P = {k: F(v) for k, v in P.items()}
I = {k: F(v) for k, v in I.items()}

kap, c = F(0.54), F(-0.08)              # the doubles nearest to 0.54 and -0.08
K = F(15, 8) * kap + c
print(f"kappa = {float(kap)!r}, c = {float(c)!r}, 15/8 kappa + c - 0.9325 = {float(K - M['K']):.3e}")
check("15/8 kappa + c >= 0.9325", K >= M['K'])

print("\nFinal lower bound, Theorem thm:main: beta >= 15/8 kappa + c - J/2 + T + T2 + T3 + (1/2)E[A(o)]")
B2p = K - P['J'] / 2 + P['T'] + P['T2']
B3p = B2p + P['T3hi'] + P['T3lo']
B4p = B3p + P['A']
print(f"  production doubles: B2 >= {lo(B2p)}, B3 >= {lo(B3p)}, B4 >= {lo(B4p)} (rounded down)")
check("production B2, B3, B4 equal the paper's 0.662237498905, 0.663691813917, 0.664225390737",
      (lo(B2p), lo(B3p), lo(B4p)) == ('0.662237498905', '0.663691813917', '0.664225390737'))
Bm = M['K'] - M['J'] / 2 + M['T'] + M['T2'] + M['T3'] + M['A']
print(f"  macro values: {Bm} (paper: 0.66422539055)")
check("macro sum equals 0.66422539055 and is >= BvalFour 0.6642253 > Bshort 0.6642",
      Bm == F('0.66422539055') and Bm >= M['B4'] > M['Bshort'])
check("Tj <= exact sum of the two logged doubles of T3", M['T3'] <= P['T3hi'] + P['T3lo'])
check("T3 part macros below their doubles", M['T3hi'] <= P['T3hi'] and M['T3lo'] <= P['T3lo'])

Je = max(P['J'], I['J'])                # upper bounds of J: valid if either program is correct
Ae = min(P['A'], I['A'])                # lower bounds of (1/2)E[A(o)]
print(f"  J: production {float(P['J'])!r}, independent {float(I['J'])!r}; either-program bound {float(Je)!r}")
print(f"  gap term: production {float(P['A'])!r}, independent {float(I['A'])!r}; either-program bound {float(Ae)!r}")
check("Jval >= both upper bounds of J", M['J'] >= P['J'] and M['J'] >= I['J'])
check("independent lower sum of J <= both upper bounds", I['J_lower'] <= I['J'] <= P['J'])
check("Aval <= both lower bounds of the gap term", M['A'] <= P['A'] and M['A'] <= I['A'])
check("independent gap enclosure: lower <= upper", I['A'] <= I['A_upper'])
check("Tthree, Ttwo, Tj below the production doubles (no independent value on the final grids)",
      M['T'] <= P['T'] and M['T2'] <= P['T2'] and M['T3'] <= P['T3hi'] + P['T3lo'])
B4e = K - Je / 2 + P['T'] + P['T2'] + P['T3hi'] + P['T3lo'] + Ae
B4i = K - I['J'] / 2 + P['T'] + P['T2'] + P['T3hi'] + P['T3lo'] + I['A']
print(f"  B4 with the either-program bounds of J and of the gap term: {lo(B4e)} (equals the production value: "
      f"{B4e == B4p})")
print(f"  B4 with the independent J and gap term and the production T, T2, T3: {lo(B4i)}; "
      f"gain over production {float(B4i - B4p):.3e}")
check("either-program B4 >= BvalFour", B4e >= M['B4'])

print("\nSection 7, Proposition prop:first: beta >= 15/8 kappa + c - J/2 + T at (0.555, -0.12)")
K7 = F(15, 8) * F(0.555) + F(-0.12)
check("15/8 kappa + c >= 0.9206249999 for the doubles of 0.555 and -0.12", K7 >= M['K7'])
check("J <= 0.5615710289 under both programs", M['J7'] >= P['J7'] and M['J7'] >= I['J7'])
check("T >= 0.0161394929 under both programs", M['T7'] <= P['T7'] and M['T7'] <= I['T7'])
B7e = K7 - max(P['J7'], I['J7']) / 2 + min(P['T7'], I['T7'])
print(f"  either-program bound {lo(B7e, 10)}; macro sum {M['K7'] - M['J7'] / 2 + M['T7']}")
check("either-program bound >= 0.6559789785 > 0.6559", B7e >= M['B7'] > M['B7short'])

print("\nSection 9, Proposition prop:d2: beta >= 3/2 kappa + c - J_2/2 at (0.6047, -0.0764)")
Kd2 = F(3, 2) * F(0.6047) + F(-0.0764)
Bd2 = Kd2 - max(P['J2'], I['J2']) / 2
print(f"  3/2 kappa + c = {lo(Kd2, 15)}; either-program bound {lo(Bd2, 12)}")
check("J_2 <= 0.3728674834 under both programs", M['J2'] >= P['J2'] and M['J2'] >= I['J2'])
check("either-program bound > 0.6442", Bd2 > M['d2short'])

print("\nUpper bound, Theorem ub:thm:main(b): beta <= g")
print(f"  engine g_verified {float(P['g'])!r}, checker g_check {float(I['g'])!r}, checker g_lower {float(I['g_lower'])!r}")
print(f"  UBval - g_check = {float(M['UB'] - I['g']):.6e}, UBval - g_verified = {float(M['UB'] - P['g']):.6e}, "
      f"g_verified - g_check = {float(P['g'] - I['g']):.6e}, g_check - g_lower = {float(I['g'] - I['g_lower']):.6e}")
check("UBval = 0.8355996 >= max(g_verified, g_check)", M['UB'] >= max(P['g'], I['g']))
check("g_lower <= g_check <= g_verified", I['g_lower'] <= I['g'] <= P['g'])
check("UBval < UBshort 0.8356", M['UB'] < M['UBshort'])
print(f"\n{fails} checks failed")
raise SystemExit(1 if fails else 0)
