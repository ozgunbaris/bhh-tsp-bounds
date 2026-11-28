"""
Check 1: the home-made enclosures of elementary functions of cert/ against MPFR at 256 bits.

For every family of routines the script draws its inputs (inputs.py), evaluates the production routines on all of
them (prod_calls.py, compiled by Numba from the files in cert/), and compares every returned lower end with a
256-bit lower bound of the exact value and every upper end with a 256-bit upper bound (mpfr_ref.py), on 3 worker
processes.  Cases that 256 bits cannot decide are recomputed at 1024 bits.  A sample of 2,000 inputs per family is
also evaluated through direct calls of the Numba dispatchers, and the doubles must agree bit for bit.

Usage (in this folder):  nice -n 15 python3 -B check1_enclosures.py [family ...] [--n N]
Output: logs/check1.log (text) and logs/check1_results.json (per quantity).
"""
import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
LOG = os.environ.get("CHECK1_LOG", os.path.join(HERE, "logs"))     # CHECK1_LOG: test runs

FAMILIES = [
    # name, checker, extra checker arguments, quantity names
    ('expneg', 'pair1', ('expneg', ['expneg (verified.py)'])),
    ('atan_small', 'pair1', ('atan', ['atan_small_lo/hi (verified.py)'])),
    ('atan_v', 'pair1', ('atan', ['atan_lo/atan_hi (verified.py)'])),
    ('atan_d', 'pair1', ('atan', ['atan_lo/atan_hi (verified_deg.py)'])),
    ('acos_v', 'pair1', ('acos', ['acos_lo/acos_hi (verified.py)'])),
    ('acos_d', 'pair1', ('acos', ['acos_lo/acos_hi (verified_deg.py)'])),
    ('erf', 'erf', ()),
    ('erfc_large', 'erfc_large', ()),
    ('gamma_z', 'gamma_z', ()),
    ('pow', 'pow', ()),
    ('HI', 'HI', ()),
    ('Q', 'Q', ()),
    ('tail3', 'tail3', ()),
    ('edge', 'edge', ()),
    ('pw', 'pw', ()),
    ('sqrt', 'pair1', ('sqrt', ['dn(sqrt x), up(sqrt x) (Numba, this Mac)'])),
]
SIZES = {}


def run_range(name, args):
    """inputs inside the argument range of the final runs (Section 2 of report.md)"""
    import numpy as np
    x = args[0]
    if name == 'expneg':
        return (x >= 0) & (x <= 2e7)
    if name == 'atan_small':
        return (x >= 0) & (x <= 0.25)
    if name in ('atan_v', 'atan_d'):
        return (x == 0) | ((x >= 2.0 ** -28) & (x <= 2.0 ** 28))
    if name in ('acos_v', 'acos_d'):
        return (x >= -1) & (x <= 1)
    if name == 'erf':
        return (x >= 0) & (x <= 6)
    if name == 'erfc_large':
        return (x > 6) & (x <= 4300)
    if name == 'gamma_z':
        return (x >= 0) & (x <= 2e7)
    if name == 'pow':
        return (x >= np.pi) & (x <= 2100)
    if name == 'HI':
        r = args[1]
        return (x >= np.pi) & (x <= 2100) & (r >= 0.0134) & (r <= 118.6)
    if name == 'Q':
        return (args[1] >= 0) & (args[1] <= 400)
    if name == 'tail3':
        return (x >= 0.148) & (x <= 11.26)
    if name == 'edge':
        r = args[1]
        return (x >= 5) & (x <= 13) & (r >= 0.08) & (r <= 2.54)
    if name == 'pw':
        return (x == 0) | ((x >= 4.4e-16) & (x <= 1e3))
    return np.ones(len(x), dtype=bool)
CHUNK = 50_000
NPROC = 3            # worker processes; with the main process at most 4 busy threads (3 while the pool works)


def log(msg):
    line = time.strftime("%H:%M:%S ") + msg
    print(line, flush=True)
    with open(os.path.join(LOG, "check1.log"), "a") as f:
        f.write(line + "\n")


def same_bits(a, b):
    a = float(a); b = float(b)
    if math.isnan(a) and math.isnan(b):
        return True
    return a == b and math.copysign(1.0, a) == math.copysign(1.0, b)


def main():
    import multiprocessing as mp
    import numpy as np
    import prod_calls as P
    import inputs as I
    import mpfr_ref as R

    os.makedirs(LOG, exist_ok=True)
    argv = sys.argv[1:]
    nover = None
    if '--n' in argv:
        k = argv.index('--n')
        nover = int(argv[k + 1])
        del argv[k:k + 2]
    want = argv or [f[0] for f in FAMILIES]
    import hashlib
    log("check1 start; families %s; n override %s" % (want, nover))
    for fpath in P.MODULE_FILES:
        log("  %s sha256 %s" % (os.path.relpath(fpath, P.ROOT), hashlib.sha256(open(fpath, 'rb').read()).hexdigest()))
    import numba, gmpy2
    log("  python %s, numpy %s, numba %s, gmpy2 %s, %s, NUMBA_NUM_THREADS %s, NUMBA_CACHE_DIR %s" % (
        sys.version.split()[0], np.__version__, numba.__version__, gmpy2.version(), gmpy2.mpfr_version(),
        os.environ.get("NUMBA_NUM_THREADS"), os.environ.get("NUMBA_CACHE_DIR")))
    G = I.run_grids()
    log("  grids: T %d cells (last edge %.6f), T2 %d, T3 %d; rmin T [%.6g, %.6g], T2 [%.6g, %.6g], T3 [%.6g, %.6g]; "
        "a0_J %d values [%.6g, %.6g]; D0_M [%.6g, %.6g]; W edges %d + %d, last %.6f and %.6f" % (
            len(G['ze_T']) - 1, G['ze_T'][-1], len(G['ze_T2']) - 1, len(G['ze_T3']) - 1, G['rmin_T'].min(),
            G['rmin_T'].max(), G['rmin_T2'].min(), G['rmin_T2'].max(), G['rmin_T3'].min(), G['rmin_T3'].max(),
            len(G['a0_J']), G['a0_J'].min(), G['a0_J'].max(), G['D0_M'].min(), G['D0_M'].max(),
            len(G['redge_W1']) - 1, len(G['redge_W2']) - 1, G['redge_W1'][-1], G['redge_W2'][-1]))
    resfile = os.path.join(LOG, "check1_results.json")
    results = json.load(open(resfile)) if os.path.exists(resfile) else {}
    ctx = mp.get_context('spawn')
    with ctx.Pool(NPROC) as pool:
        for name, checker, extra in FAMILIES:
            if name not in want:
                continue
            n = nover or SIZES.get(name, I.NN)
            t0 = time.time()
            args = I.inputs(name, G, n)
            n = len(args[0])
            t1 = time.time()
            out = P.run(name, args)
            t2 = time.time()
            # direct calls through the dispatchers on a sample
            rng = np.random.default_rng(7)
            idx = rng.choice(n, min(2000, n), replace=False)
            direct = P.direct_sample(name, args, idx)
            mism = 0
            for j, i in enumerate(idx):
                for q in range(out.shape[0]):
                    if not same_bits(direct[j][q], out[q, i]):
                        mism += 1
            t3 = time.time()
            log("%s: %d inputs drawn in %.1f s, production routines %.1f s (4 threads), direct-call sample %d inputs, "
                "%d differing doubles" % (name, n, t1 - t0, t2 - t1, len(idx), mism))
            # comparison with MPFR
            inrun = run_range(name, args)
            jobs = []
            for s in range(0, n, CHUNK):
                e = min(n, s + CHUNK)
                ins = [a[s:e] for a in args]
                outs = [out[q, s:e] for q in range(out.shape[0])]
                if checker == 'pair1':
                    jobs.append(('pair1', s, [extra[0], extra[1], 256, ins[0], outs], inrun[s:e]))
                elif checker in ('erf', 'erfc_large', 'gamma_z', 'pow', 'tail3'):
                    jobs.append((checker, s, [256, ins[0], outs], inrun[s:e]))
                elif checker in ('HI', 'Q', 'edge', 'pw'):
                    jobs.append((checker, s, [256, ins[0], ins[1], outs], inrun[s:e]))
            merged = {}
            done = 0
            for st in pool.imap_unordered(R.run_job, jobs):
                for q, v in st.items():
                    if q in merged:
                        merged[q].merge(v)
                    else:
                        merged[q] = v
                done += 1
                if done % max(1, len(jobs) // 5) == 0:
                    log("  %s: %d of %d chunks, %.0f s" % (name, done, len(jobs), time.time() - t3))
            t4 = time.time()
            # recheck undecided cases at 1024 bits
            for q, v in merged.items():
                if v.nund == 0:
                    continue
                ids = sorted(set(u[0][0] for u in v.und))
                ins = [np.asarray(a)[ids] for a in args]
                outs = [out[k, ids] for k in range(out.shape[0])]
                if checker == 'pair1':
                    job = ('pair1', 0, [extra[0], extra[1], 1024, ins[0], outs])
                elif checker in ('erf', 'erfc_large', 'gamma_z', 'pow', 'tail3'):
                    job = (checker, 0, [1024, ins[0], outs])
                else:
                    job = (checker, 0, [1024, ins[0], ins[1], outs])
                st2 = R.run_job(job)[q]
                log("  %s / %s: %d undecided at 256 bits (%d inputs); at 1024 bits: %d violations, %d undecided" % (
                    name, q, v.nund, len(ids), st2.nviol, st2.nund))
                v.recheck = {'inputs': len(ids), 'violations_1024': st2.nviol, 'undecided_1024': st2.nund,
                             'violation_samples_1024': st2.viol[:20]}
                v.nviol += st2.nviol
            for q, v in merged.items():
                d = v.summary()
                d['family'] = name
                d['direct_call_sample'] = len(idx)
                d['direct_call_differences'] = mism
                d['recheck_1024'] = getattr(v, 'recheck', None)
                d['seconds_mpfr'] = round(t4 - t3, 1)
                d['seconds_production'] = round(t2 - t1, 1)
                if v.nund and d['recheck_1024'] is not None and d['recheck_1024']['undecided_1024'] == 0:
                    d['undecided_after_recheck'] = 0
                else:
                    d['undecided_after_recheck'] = v.nund if d['recheck_1024'] is None else d['recheck_1024']['undecided_1024']
                results[q] = d
                d['inputs_in_run_range'] = int(inrun.sum())
                log("  RESULT %-40s run range: %d inputs, %d violations, max rel width %.3e at %s" % (
                    q, d['inputs_in_run_range'], d['violations_in_run_range'], d['max_rel_width_run_range'],
                    d['max_rel_width_run_range_input']))
                log("  RESULT %-40s inputs %9d  violations %d  undecided(256) %d  max rel width %.3e at %s;  "
                    "lower end normal: %.3e at %s;  lower end 0: %d;  reference below normal range: %d" % (
                        q, d['inputs'], d['violations'], d['undecided_at_256'], d['max_rel_width'],
                        d['max_rel_width_input'], d['max_rel_width_lo_positive'], d['max_rel_width_lo_positive_input'],
                        d['inputs_with_lower_end_0'], d['inputs_with_reference_below_normal']))
                for vs in d['violation_samples'][:10]:
                    log("    VIOLATION %r" % (vs,))
            json.dump(results, open(resfile, "w"), indent=1, default=str)
            log("%s done in %.0f s" % (name, time.time() - t0))
            del args, out, jobs
    log("check1 end")


if __name__ == "__main__":
    main()
