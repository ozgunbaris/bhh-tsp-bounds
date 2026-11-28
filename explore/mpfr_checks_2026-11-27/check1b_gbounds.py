"""
Check 1, addition of the resumed run: verified_deg.g_bounds (the size integrals of the run of Mbar) against MPFR.

g_bounds(Ulo, Uhi, gmode, D0, D1, glo, ghi, ...) claims, for M = 0..6 and every U in [Ulo, Uhi],
    glo[M] <= G_M(U) <= ghi[M],   G_M(U) = U^-(M+7/2) [Gamma(M+7/2, U D0^2) - Gamma(M+7/2, U D1^2)]
(gmode 0: D0 = 0, D1 = infinity; gmode 1: 0 < D0 < D1, D1 >= 1e300 means infinity).  G_M decreases in U, so the
claim is glo[M] <= G_M(Uhi) and ghi[M] >= G_M(Ulo).  The references use mpfr_ref.Ref.gamma_half (closed form of
Gamma(n + 1/2, z) from erfc and exp, checked against MPFR gamma_inc in crosscheck_refs.py) and pow_neg, with
directed rounding at 256 bits; z = U D^2 is exact at 256 bits.  Undecided cases are recomputed at 1024 bits.

Inputs (seed fixed): D0 = the size-bin edges dn(0.08 / up(up(1.08 b) * 0.005)) of the run of Mbar for b = 1..3000
with D1 = the edge of bin b - 1 (BIG for b = 1), as pair_cell_value passes them, plus random pairs D0 < D1 in
[0.005, 20]; Ulo uniform in [3, 60] and log-uniform in [3, 3000], with Uhi - Ulo = 0, one to 4 steps of doubles,
or a relative width 10^-u, u uniform in [1, 15]; gmode 0 for 10 percent of the inputs.

Usage (in this folder):  sh run_check1b.sh   (one process per slice of 50,000 inputs, then --merge; N = 10^7)
Output: logs/check1b_gbounds.log and the entries 'g_bounds glo[M]' and 'g_bounds ghi[M]' of logs/check1_results.json.
"""
import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
LOG = os.environ.get("CHECK1_LOG", os.path.join(HERE, "logs"))     # CHECK1_LOG: test runs
CHUNK = 20_000
NPROC = 1                     # one Python process (memory limit of the resumed run); Numba uses 2 threads
os.environ.setdefault('NUMBA_NUM_THREADS', '2')
BIG = 1e300
SCR = os.environ.get('CHECK1B_SCRATCH', '<scratch>/option1/mpfr')


def log(msg):
    line = time.strftime("%H:%M:%S ") + msg
    print(line, flush=True)
    with open(os.path.join(LOG, "check1b_gbounds.log"), "a") as f:
        f.write(line + "\n")


def make_inputs(n, seed=0):
    import numpy as np
    rng = np.random.default_rng([20261127, seed, 77])
    b = np.arange(1, 3001, dtype=np.float64)
    edges = np.nextafter(0.08 / np.nextafter(np.nextafter(1.08 * b, np.inf) * 0.005, np.inf), -np.inf)
    nb = int(0.7 * n)
    ib = rng.integers(0, len(edges), nb)
    D0 = edges[ib]
    D1 = np.where(ib == 0, BIG, edges[np.maximum(ib - 1, 0)])
    nr = n - nb
    a = np.exp(rng.uniform(math.log(0.005), math.log(20.0), nr))
    w = np.exp(rng.uniform(math.log(1e-6), math.log(20.0), nr))
    D0 = np.concatenate([D0, a])
    D1 = np.concatenate([D1, np.where(rng.integers(0, 10, nr) == 0, BIG, a + w)])
    Ulo = np.where(rng.integers(0, 4, n) == 0, np.exp(rng.uniform(math.log(3.0), math.log(3000.0), n)),
                   rng.uniform(3.0, 60.0, n))
    kind = rng.integers(0, 3, n)
    steps = rng.integers(1, 5, n)
    rel = 10.0 ** -rng.uniform(1.0, 15.0, n)
    Uhi = Ulo.copy()
    one = kind == 1
    for _ in range(4):
        m = one & (steps > 0)
        Uhi[m] = np.nextafter(Uhi[m], np.inf)
        steps[m] -= 1
    two = kind == 2
    Uhi[two] = Ulo[two] * (1.0 + rel[two])
    Uhi = np.maximum(Uhi, Ulo)
    gm = np.where(rng.integers(0, 10, n) == 0, 0, 1).astype(np.int64)
    perm = rng.permutation(n)
    return Ulo[perm], Uhi[perm], gm[perm], D0[perm], D1[perm]


def production(Ulo, Uhi, gm, D0, D1):
    import numpy as np
    from numba import njit, prange
    import prod_calls as P
    globals()['VD'] = P.VD                 # module-level name, resolved by Numba when w_g is compiled

    @njit(parallel=True)
    def w_g(Ulo, Uhi, gm, D0, D1, out):
        for i in prange(Ulo.shape[0]):
            glo = np.zeros(7); ghi = np.zeros(7)
            ta = np.zeros(7); tb = np.zeros(7); tc = np.zeros(7); td = np.zeros(7)
            if gm[i] == 0:
                VD.g_bounds(Ulo[i], Uhi[i], 0, 0.0, BIG, glo, ghi, ta, tb, tc, td)
            else:
                VD.g_bounds(Ulo[i], Uhi[i], 1, D0[i], D1[i], glo, ghi, ta, tb, tc, td)
            for M in range(7):
                out[M, i] = glo[M]
                out[7 + M, i] = ghi[M]
    out = np.empty((14, Ulo.shape[0]))
    w_g(Ulo, Uhi, gm, D0, D1, out)
    # direct calls through the dispatcher on a sample
    rng = np.random.default_rng(7)
    idx = rng.choice(len(Ulo), min(200, len(Ulo)), replace=False)
    mism = 0
    for i in idx:
        glo = np.zeros(7); ghi = np.zeros(7)
        t = [np.zeros(7) for _ in range(4)]
        if gm[i] == 0:
            VD.g_bounds(Ulo[i], Uhi[i], 0, 0.0, BIG, glo, ghi, *t)
        else:
            VD.g_bounds(Ulo[i], Uhi[i], 1, D0[i], D1[i], glo, ghi, *t)
        for M in range(7):
            mism += (glo[M] != out[M, i]) + (ghi[M] != out[7 + M, i])
    return out, len(idx), int(mism)


def G_ref(R, U, gm, D0, D1):
    """[(lo, hi) of G_M(U) for M = 0..6] for doubles U, D0, D1 (exact at 256 bits)"""
    from gmpy2 import mpfr
    D, Uc = R.D, R.U
    Uv = mpfr(U)
    if gm == 0:
        g1 = R.gamma_half(mpfr(0), 9)
        g2 = None
    else:
        g1 = R.gamma_half(Uv * mpfr(D0) * mpfr(D0), 9)
        g2 = None if D1 >= BIG else R.gamma_half(Uv * mpfr(D1) * mpfr(D1), 9)
    out = []
    for M in range(7):
        n = 3 + M
        plo, phi = R.pow_neg(Uv, n)
        if g2 is None:
            dlo, dhi = g1[n]
        else:
            dlo = D.sub(g1[n][0], g2[n][1]); dhi = Uc.sub(g1[n][1], g2[n][0])
            if dlo < 0:
                dlo = mpfr(0)                       # G_M >= 0
        out.append((D.mul(plo, dlo), Uc.mul(phi, dhi)))
    return out


def run_chunk(job):
    off, prec, Ulo, Uhi, gm, D0, D1, out = job
    Ulo, Uhi, gm, D0, D1 = (x.tolist() if hasattr(x, 'tolist') else x for x in (Ulo, Uhi, gm, D0, D1))
    out = [list(r) for r in out.tolist()] if hasattr(out, 'tolist') else out
    import mpfr_ref as R0
    from gmpy2 import mpfr
    R = R0.Ref(prec)
    st = {'n': 0, 'viol': [], 'nviol': 0, 'und': [], 'nund': 0, 'maxrw': -1.0, 'maxrw_in': None, 'n_lo0': 0,
          'n_tiny': 0, 'maxrw_n': -1.0, 'maxrw_n_in': None}
    for i in range(len(Ulo)):
        a = G_ref(R, Uhi[i], gm[i], D0[i], D1[i])                 # glo must be <= G(Uhi)
        b = a if Ulo[i] == Uhi[i] else G_ref(R, Ulo[i], gm[i], D0[i], D1[i])   # ghi must be >= G(Ulo)
        inp = (off + i, Ulo[i], Uhi[i], int(gm[i]), D0[i], D1[i])
        for M in range(7):
            st['n'] += 1
            lo = out[M][i]; hi = out[7 + M][i]
            L = mpfr(lo); H = mpfr(hi)
            if lo != lo or L > a[M][1]:
                st['nviol'] += 1
                if len(st['viol']) < 50:
                    st['viol'].append((inp, M, 'lower', lo, str(a[M][0]), str(a[M][1])))
            elif not L <= a[M][0]:
                st['nund'] += 1; st['und'].append(off + i)
            if hi != hi or H < b[M][0]:
                st['nviol'] += 1
                if len(st['viol']) < 50:
                    st['viol'].append((inp, M, 'upper', hi, str(b[M][0]), str(b[M][1])))
            elif not H >= b[M][1]:
                st['nund'] += 1; st['und'].append(off + i)
            f = float(a[M][0])
            if lo == 0.0:
                st['n_lo0'] += 1
            if not (f >= 2.2250738585072014e-308):
                st['n_tiny'] += 1
                continue
            if lo >= 2.2250738585072014e-308 and not math.isinf(hi):
                rw = (hi - lo) / f
                if rw > st['maxrw']:
                    st['maxrw'] = rw; st['maxrw_in'] = (inp, M)
                if Uhi[i] == Ulo[i] and Ulo[i] <= 60.0 and rw > st['maxrw_n']:     # one value of U, U <= 60
                    st['maxrw_n'] = rw; st['maxrw_n_in'] = (inp, M)
    return st


def merge(stats):
    tot = None
    for st in stats:
        if tot is None:
            tot = st
            continue
        for k in ('n', 'nviol', 'nund', 'n_lo0', 'n_tiny'):
            tot[k] += st[k]
        tot['viol'] += st['viol'][:max(0, 50 - len(tot['viol']))]
        tot['und'] += st['und']
        if st['maxrw'] > tot['maxrw']:
            tot['maxrw'], tot['maxrw_in'] = st['maxrw'], st['maxrw_in']
        if st['maxrw_n'] > tot['maxrw_n']:
            tot['maxrw_n'], tot['maxrw_n_in'] = st['maxrw_n'], st['maxrw_n_in']
    return tot


def main():
    """gmpy2 2.2.1 keeps about 16 kB per input of G_ref after the objects are freed (measured: 81 MB per 5000
    inputs), which filled the memory of the Mac in the earlier run.  So every process checks one slice
    [--start, --end) of at most 50,000 inputs (inputs read from the file written by --make-inputs) and writes logs/check1b_parts/part_<start>.json; the driver
    run_check1b.sh starts these processes one after another, and --merge combines the parts."""
    import numpy as np
    import gmpy2
    os.makedirs(LOG, exist_ok=True)
    n = 10_000_000
    if '--n' in sys.argv:
        n = int(sys.argv[sys.argv.index('--n') + 1])
    parts = os.path.join(LOG, "check1b_parts")
    os.makedirs(parts, exist_ok=True)
    if '--merge' in sys.argv:
        return finish(n, parts)
    inp = os.path.join(SCR, "check1b_inputs_%d.npz" % n)
    if '--make-inputs' in sys.argv:                           # once, before the slices
        np.savez(inp, *make_inputs(n))
        print("inputs written to", inp, flush=True)
        return
    s0 = int(sys.argv[sys.argv.index('--start') + 1])
    e0 = min(n, int(sys.argv[sys.argv.index('--end') + 1]))
    t0 = time.time()
    z = np.load(inp)                                          # the full input list of make_inputs(n), sliced
    Ulo, Uhi, gm, D0, D1 = (np.ascontiguousarray(z['arr_%d' % k][s0:e0]) for k in range(5))
    del z
    out, nd, mism = production(Ulo, Uhi, gm, D0, D1)
    t1 = time.time()
    stats = []
    for s in range(0, e0 - s0, CHUNK):
        e = min(e0 - s0, s + CHUNK)
        stats.append(run_chunk((s0 + s, 256, Ulo[s:e], Uhi[s:e], gm[s:e], D0[s:e], D1[s:e], out[:, s:e])))
    tot = merge(stats)
    rech = None
    if tot['nund']:
        ids = sorted(set(i - s0 for i in tot['und']))
        st2 = run_chunk((s0, 1024, Ulo[ids], Uhi[ids], gm[ids], D0[ids], D1[ids], out[:, ids]))
        rech = {'inputs': len(ids), 'violations_1024': st2['nviol'], 'undecided_1024': st2['nund'],
                'violation_samples_1024': st2['viol'][:20]}
        tot['nviol'] += st2['nviol']
    tot['recheck'] = rech
    tot['direct'] = (nd, mism)
    tot['seconds'] = (round(t1 - t0, 1), round(time.time() - t1, 1))
    tot['range'] = (s0, e0)
    tot['stats_inputs'] = {'Ulo_min': float(Ulo.min()), 'Ulo_max': float(Ulo.max()),
                           'width_max': float((Uhi - Ulo).max()), 'D0_min': float(D0.min()),
                           'D0_max': float(D0.max()), 'n_D1_big': int((D1 >= BIG).sum()),
                           'n_gm0': int((gm == 0).sum())}
    json.dump(tot, open(os.path.join(parts, "part_%08d.json" % s0), "w"), default=str)
    print("part %d-%d: %d violations, %d undecided, %.0f s" % (s0, e0, tot['nviol'], tot['nund'],
                                                                 time.time() - t0), flush=True)


def finish(n, parts):
    import gmpy2
    files = sorted(f for f in os.listdir(parts) if f.startswith("part_"))
    stats = [json.load(open(os.path.join(parts, f))) for f in files]
    covered = sum(st['range'][1] - st['range'][0] for st in stats)
    starts = sorted(st['range'][0] for st in stats)
    rech = [st['recheck'] for st in stats if st['recheck']]
    direct = [tuple(st['direct']) for st in stats]
    secs = [tuple(st['seconds']) for st in stats]
    si = [st['stats_inputs'] for st in stats]
    tot = merge(stats)
    log("check1b merge: %d parts covering %d of %d inputs (first start %d, last start %d); gmpy2 %s, %s" % (
        len(stats), covered, n, starts[0], starts[-1], gmpy2.version(), gmpy2.mpfr_version()))
    log("inputs: Ulo in [%.4g, %.4g], Uhi - Ulo up to %.3g, D0 in [%.4g, %.4g], %d with D1 = BIG, %d with gmode 0;"
        " direct-call samples %d inputs, %d differing doubles; production %.0f s, MPFR %.0f s in all" % (
            min(x['Ulo_min'] for x in si), max(x['Ulo_max'] for x in si), max(x['width_max'] for x in si),
            min(x['D0_min'] for x in si), max(x['D0_max'] for x in si), sum(x['n_D1_big'] for x in si),
            sum(x['n_gm0'] for x in si), sum(d[0] for d in direct), sum(d[1] for d in direct),
            sum(s[0] for s in secs), sum(s[1] for s in secs)))
    nund_inputs = sum(r['inputs'] for r in rech)
    if rech:
        log("  %d undecided comparisons at 256 bits (%d inputs); at 1024 bits: %d violations, %d undecided" % (
            tot['nund'], nund_inputs, sum(r['violations_1024'] for r in rech),
            sum(r['undecided_1024'] for r in rech)))
    log("RESULT g_bounds (verified_deg.py)  inputs %d (x 7 orders, %d comparisons of each end)  violations %d  "
        "undecided(256) %d  max rel width %.3e at %s  (lower end positive normal); lower end 0: %d of %d values; "
        "reference below normal range: %d; max rel width with Uhi = Ulo <= 60: %.3e at %s" % (
            covered, tot['n'], tot['nviol'], tot['nund'], tot['maxrw'], tot['maxrw_in'], tot['n_lo0'], tot['n'],
            tot['n_tiny'], tot['maxrw_n'], tot['maxrw_n_in']))
    for v in tot['viol'][:20]:
        log("  VIOLATION %r" % (v,))
    resfile = os.path.join(LOG, "check1_results.json")
    results = json.load(open(resfile)) if os.path.exists(resfile) else {}
    results['g_bounds glo[M] <= G_M(Uhi), ghi[M] >= G_M(Ulo) (verified_deg.py)'] = {
        'family': 'g_bounds', 'inputs': covered, 'parts': len(stats), 'comparisons_per_end': tot['n'],
        'violations': tot['nviol'], 'undecided_at_256': tot['nund'], 'recheck_1024': rech,
        'max_rel_width': tot['maxrw'], 'max_rel_width_input': tot['maxrw_in'],
        'max_rel_width_Uhi_eq_Ulo_le_60': tot['maxrw_n'], 'max_rel_width_Uhi_eq_Ulo_le_60_input': tot['maxrw_n_in'],
        'values_with_lower_end_0': tot['n_lo0'], 'values_with_reference_below_normal': tot['n_tiny'],
        'violation_samples': tot['viol'][:50], 'direct_call_sample': sum(d[0] for d in direct),
        'direct_call_differences': sum(d[1] for d in direct)}
    json.dump(results, open(resfile, "w"), indent=1, default=str)
    log("check1b end")


if __name__ == "__main__":
    main()
