"""Exact sum of the audited gap-term run plus the additive overlap correction (DESIGN_OVERLAP.md Theorem O9, 7.3).

  corrected value = sum_j w_j ( S_j + sum_k Delta_k(t_j) ),   S_j = sum_k max(0, L_k(t_j)) of the audited run,
in exact rational arithmetic (Fraction; w_j = t_j - t_{j-1} from the binary64 t_j of the audited manifest), rounded
down once.  The audited part is the result of the audited summing program vp_sum.summarize (imported read-only from
gap2/verified_proto; numpy and the standard library only).  This program imports no numba code and none of the
correction driver: it reads the files only.

Checks (any failure is an error; an error withholds the corrected value, the audited value is printed by vp_sum
as before; a correction shard that is absent contributes 0, which is valid because every Delta_k >= 0):
- vp_sum reports 0 errors for the audited work directory (else no corrected value);
- the correction manifest names the audited manifest by its sha256, which must match;
- per correction shard: its npz hash equals its done record; metadata (id, j, t, band, parameters, code hashes)
  equal the correction manifest; the audited npz hash stored in the shard equals the audited done record and the
  audited npz itself; the number of Delta values equals the number of stored audited values (popcount of the mask);
  every Delta is finite and >= 0; the driver's round-down sum is <= the exact sum and within n 2^-52 of it;
- table: every box value is finite and >= 0, and 0 where its info flag is set; spot checks: for every sampled
  sub-cell the stored Corr-_k equals the minimum of the table over its stored index ranges and Delta_k equals
  dn((1/2) dn(Corr-_k D-_k)) recomputed here (math.nextafter); a sampled sub-cell without a covered range has
  Delta_k = 0;
- shard ids unique; t of a correction shard equals the t of its audited level.
usage: python3 ovl_sum.py --work OW [--partial] [--log FILE]
       python3 ovl_sum.py --selftest CLEAN_WORK SCRATCH   (ten corrupted copies of a clean directory)
The last line is 'errors: K'; exit code 0 if K = 0.
"""
import argparse
import importlib.util
import json
import math
import os
import sys
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))


def _load_vp_sum():
    for d in (os.path.normpath(os.path.join(HERE, '..', '..', 'verified_proto')), HERE):
        p = os.path.join(d, 'vp_sum.py')
        if os.path.exists(p):
            sys.dont_write_bytecode = True
            spec = importlib.util.spec_from_file_location('vp_sum_ro', p)
            mod = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(mod)
            return mod
    raise ImportError('vp_sum.py not found')


VS = _load_vp_sum()


def dn(x):
    return math.nextafter(x, -math.inf)


def summarize(work, partial=False, out=print):
    errors = []

    def err(msg):
        errors.append(msg)
        if len(errors) <= 30:
            out('ERROR ' + msg)

    with open(os.path.join(work, 'manifest.json')) as f:
        man = json.load(f)
    awork = os.path.normpath(os.path.join(work, man['audited_work']))
    out('audited work directory: %s' % awork)
    if VS.sha256_file(os.path.join(awork, 'manifest.json')) != man['audited_manifest_sha256']:
        err('audited manifest sha256 differs from the correction manifest')
    out('---- audited sum (vp_sum.summarize) ----')
    ares = VS.summarize(awork, partial=partial, out=lambda s: out('  ' + s))
    out('---- correction ----')
    if ares['errors'] > 0:
        err('the audited sum has %d errors' % ares['errors'])
    with open(os.path.join(awork, 'manifest.json')) as f:
        aman = json.load(f)
    lev_t = {lv['j']: lv['t'] for lv in aman['levels']}
    wj = {lv['j']: Fraction(float(lv['t'])) - Fraction(float(lv['t_prev'])) for lv in aman['levels']}
    ids = [s['id'] for s in man['shards']]
    if len(set(ids)) != len(ids):
        err('duplicate correction shard ids')
    corr = {}
    nmiss = 0
    nsh = 0
    tot_sel = 0
    tot_pos = 0
    for sh in man['shards']:
        sid = sh['id']
        npz = os.path.join(work, 'shards', sid + '.npz')
        done = os.path.join(work, 'done', sid + '.json')
        if not (os.path.exists(npz) and os.path.exists(done)):
            nmiss += 1
            continue
        with open(done) as f:
            rec = json.load(f)
        hx = VS.sha256_file(npz)
        if rec.get('sha256') != hx:
            err('%s: npz hash differs from the done record' % sid)
            continue
        Z = np.load(npz, allow_pickle=False)
        meta = json.loads(str(Z['meta']))
        bad = False
        for k in ('id', 'j', 't', 'band'):
            if meta.get(k) != sh.get(k):
                err('%s: metadata %s differs from the manifest' % (sid, k))
                bad = True
        if meta.get('params') != man['params'] or meta.get('code') != man['code']:
            err('%s: parameters or code hashes differ from the manifest' % sid)
            bad = True
        if lev_t.get(sh['j']) != sh['t']:
            err('%s: t %s differs from the audited level %s' % (sid, sh['t'], lev_t.get(sh['j'])))
            bad = True
        a_npz = os.path.join(awork, 'shards', sid + '.npz')
        a_done = os.path.join(awork, 'done', sid + '.json')
        if not (os.path.exists(a_npz) and os.path.exists(a_done)):
            err('%s: audited shard missing' % sid)
            continue
        with open(a_done) as f:
            arec = json.load(f)
        ah = VS.sha256_file(a_npz)
        if not (meta.get('audited_sha256') == arec.get('sha256') == ah == rec.get('audited_sha256')):
            err('%s: audited npz hash differs (correction %s, audited done %s, audited file %s)' % (
                sid, meta.get('audited_sha256'), arec.get('sha256'), ah))
            bad = True
        A = np.load(a_npz, allow_pickle=False)
        nA = int(A['Lpos'].size)
        ameta = json.loads(str(A['meta']))
        n_sub = ameta['counts']['n_sub']
        pop = int(np.unpackbits(A['mask'])[:n_sub].sum())
        D = Z['Delta']
        if D.size != nA or pop != nA:
            err('%s: %d Delta values, %d audited values, mask popcount %d' % (sid, D.size, nA, pop))
            bad = True
        if not np.all(np.isfinite(D)) or np.any(D < 0.0):
            err('%s: a Delta value is negative or not finite' % sid)
            bad = True
        if bad:
            continue
        S = VS.to_frac(VS.exact_sum(D))
        dsum = float(Z['dsum'][0])
        if Fraction(dsum) > S or float(S - Fraction(dsum)) > D.size * 2.0 ** -52 * max(dsum, 1e-300) + 1e-300:
            err('%s: driver sum %r inconsistent with the exact sum %r' % (sid, dsum, float(S)))
            continue
        # table and spot checks
        val = Z['box_val']
        info = Z['box_info']
        if not np.all(np.isfinite(val)) or np.any(val < 0.0) or np.any((info[:, 5] != 0.0) & (val != 0.0)):
            err('%s: invalid table value' % sid)
            continue
        GR = Z['group_r3']
        SR = Z['s_ranges']
        PR = Z['phi_ranges']
        box = Z['box']
        TAB = np.zeros((GR.shape[0], SR.shape[0], PR.shape[0]))
        okb = True
        for b in range(box.shape[0]):
            g = np.nonzero((GR[:, 0] == box[b, 0]) & (GR[:, 1] == box[b, 1]))[0]
            j = np.nonzero((SR[:, 0] == box[b, 2]) & (SR[:, 1] == box[b, 3]))[0]
            p = np.nonzero((PR[:, 0] == box[b, 4]) & (PR[:, 1] == box[b, 5]))[0]
            if g.size != 1 or j.size != 1 or p.size != 1:
                okb = False
                break
            TAB[g[0], j[0], p[0]] = val[b]
        if not okb:
            err('%s: a table box is not on the grid' % sid)
            continue
        si = Z['samp_idx']
        for q in range(si.size):
            k = int(si[q])
            r = Z['samp_rng'][q]
            cst = float(Z['samp_corr'][q])
            dk = float(Z['samp_d'][q])
            if r[0] < 0:
                if D[k] != 0.0:
                    err('%s: sampled sub-cell %d without a covered range has Delta %r' % (sid, k, D[k]))
                continue
            cm = float(TAB[r[0]:r[1] + 1, r[2]:r[3] + 1, r[4]:r[5] + 1].min())
            if cm > 0.0 and cst != cm:
                err('%s: sampled sub-cell %d: stored Corr %r, table minimum %r' % (sid, k, cst, cm))
                continue
            want = 0.0
            if cm > 0.0 and dk > 0.0:
                v = dn(0.5 * dn(cm * dk))
                want = v if v > 0.0 else 0.0
            if D[k] != want:
                err('%s: sampled sub-cell %d: Delta %r, recomputed %r' % (sid, k, D[k], want))
        nsh += 1
        tot_sel += D.size
        tot_pos += int((D > 0).sum())
        corr.setdefault(sh['j'], Fraction(0))
        corr[sh['j']] += S
    total_c = Fraction(0)
    out('level  t          correction sum_k Delta_k (rounded down)   w_j * that')
    for j in sorted(corr):
        out('  %3d  %-9s  %.10e   %.10e' % (j, lev_t[j], VS.round_down(corr[j]), VS.round_down(wj[j] * corr[j])))
        total_c += wj[j] * corr[j]
    out('correction shards present %d, missing %d; selected sub-cells %d, with Delta > 0 %d' % (
        nsh, nmiss, tot_sel, tot_pos))
    out('correction sum_j w_j sum_k Delta_k = %.12e (exact, rounded down)' % VS.round_down(total_c))
    res = dict(errors=len(errors), correction=total_c, audited=ares, corrected=None)
    if errors:
        out('no corrected value (errors)')
    else:
        audited_val = ares['final'] if ares['final'] is not None else ares.get('partial_value')
        if audited_val is None or ares['errors'] > 0:
            out('no corrected value (the audited sum gave no value)')
        else:
            tot = ares['total'] + total_c
            v = VS.round_down(tot)
            kind = 'FINAL' if (ares['final_line'] and nmiss == 0) else 'PARTIAL'
            out('%s corrected: gap term >= %.12e (%r)   [audited %.12e + correction %.12e, exact sum rounded down '
                'once]' % (kind, v, v, VS.round_down(ares['total']), VS.round_down(total_c)))
            res['corrected'] = v
    out('errors: %d' % len(errors))
    return res


def _rewrite_npz(path, **changes):
    Z = dict(np.load(path, allow_pickle=False))
    for k, v in changes.items():
        Z[k] = v
    tmp = path + '.tmp.npz'
    np.savez_compressed(tmp, **Z)
    os.replace(tmp, path)


def _set_done_hash(work, sid):
    p = os.path.join(work, 'done', sid + '.json')
    rec = json.load(open(p))
    rec['sha256'] = VS.sha256_file(os.path.join(work, 'shards', sid + '.npz'))
    json.dump(rec, open(p, 'w'))


def selftest(clean, base):
    """corrupted copies of a clean correction work directory: each must give an error, or (absent shard) a corrected
    value not above the clean one"""
    import shutil
    quiet = []
    ref = summarize(clean, True, quiet.append)
    if ref['errors'] or ref['corrected'] is None:
        print('selftest: the clean directory gives errors or no value')
        return 1
    v0 = ref['corrected']
    man = json.load(open(os.path.join(clean, 'manifest.json')))
    awork = os.path.normpath(os.path.join(clean, man['audited_work']))
    sid = man['shards'][0]['id']

    def fresh(name):
        w = os.path.join(base, name)
        if os.path.exists(w):
            shutil.rmtree(w)
        shutil.copytree(clean, w)
        m = json.load(open(os.path.join(w, 'manifest.json')))
        m['audited_work'] = os.path.relpath(awork, w)
        json.dump(m, open(os.path.join(w, 'manifest.json'), 'w'))
        return w
    cases = []
    npz = lambda w: os.path.join(w, 'shards', sid + '.npz')  # noqa: E731

    def c_delta_up(w):          # one Delta raised, hash and done record left
        D = np.load(npz(w))['Delta'].copy()
        D[5] *= 2.0
        _rewrite_npz(npz(w), Delta=D)

    def c_delta_up_rehash(w):   # one Delta raised, done record updated (the driver sum then disagrees)
        D = np.load(npz(w))['Delta'].copy()
        D[np.argmax(D)] *= 1.5
        _rewrite_npz(npz(w), Delta=D)
        _set_done_hash(w, sid)

    def c_delta_neg(w):
        D = np.load(npz(w))['Delta'].copy()
        D[7] = -1e-12
        _rewrite_npz(npz(w), Delta=D, dsum=np.array([float(np.sum(D)) - 1e-9]))
        _set_done_hash(w, sid)

    def c_delta_drop(w):
        D = np.load(npz(w))['Delta'][:-1].copy()
        _rewrite_npz(npz(w), Delta=D)
        _set_done_hash(w, sid)

    def c_audited_hash(w):
        Z = np.load(npz(w))
        meta = json.loads(str(Z['meta']))
        meta['audited_sha256'] = '0' * 64
        _rewrite_npz(npz(w), meta=np.array(json.dumps(meta, sort_keys=True)))
        _set_done_hash(w, sid)

    def c_params(w):
        Z = np.load(npz(w))
        meta = json.loads(str(Z['meta']))
        meta['params']['nth'] = 96
        _rewrite_npz(npz(w), meta=np.array(json.dumps(meta, sort_keys=True)))
        _set_done_hash(w, sid)

    def c_table_up(w):          # table entry of a sampled sub-cell's argmin box raised, Delta recomputed there
        Z = np.load(npz(w))
        arg = Z['samp_arg']
        k = int(np.nonzero(arg >= 0)[0][0])
        val = Z['box_val'].copy()
        val[arg[k]] *= 3.0
        _rewrite_npz(npz(w), box_val=val)
        _set_done_hash(w, sid)

    def c_samp_corr(w):         # stored Corr of a sample changed
        Z = np.load(npz(w))
        c = Z['samp_corr'].copy()
        k = int(np.nonzero(c > 0)[0][0])
        c[k] *= 1.01
        _rewrite_npz(npz(w), samp_corr=c)
        _set_done_hash(w, sid)

    def c_level_t(w):
        m = json.load(open(os.path.join(w, 'manifest.json')))
        m['shards'][0]['t'] = '0.0125'
        json.dump(m, open(os.path.join(w, 'manifest.json'), 'w'))

    def c_missing(w):           # an absent correction shard: valid, the corrected value must not grow
        os.remove(npz(w))

    cases = [('Delta raised, hash not updated', c_delta_up, 'error'),
             ('Delta raised, done record updated', c_delta_up_rehash, 'error'),
             ('negative Delta', c_delta_neg, 'error'),
             ('one Delta dropped', c_delta_drop, 'error'),
             ('audited hash changed', c_audited_hash, 'error'),
             ('parameters changed', c_params, 'error'),
             ('table entry raised', c_table_up, 'error'),
             ('stored Corr of a sample changed', c_samp_corr, 'error'),
             ('level t of a shard changed', c_level_t, 'error'),
             ('correction shard missing', c_missing, 'value')]
    nbad = 0
    for name, fn, want in cases:
        w = fresh('case')
        fn(w)
        out = []
        r = summarize(w, True, out.append)
        if want == 'error':
            ok = r['errors'] > 0 and r['corrected'] is None
        else:
            ok = r['errors'] == 0 and r['corrected'] is not None and r['corrected'] <= v0
        nbad += 0 if ok else 1
        print('selftest %-40s errors %d corrected %r: %s' % (name, r['errors'], r['corrected'], 'ok' if ok else 'FAILED'))
    shutil.rmtree(os.path.join(base, 'case'), ignore_errors=True)
    print('selftest failures: %d' % nbad)
    return nbad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--work')
    ap.add_argument('--partial', action='store_true')
    ap.add_argument('--log')
    ap.add_argument('--selftest', nargs=2, metavar=('CLEAN_WORK', 'SCRATCH'))
    a = ap.parse_args()
    if a.selftest:
        sys.exit(1 if selftest(a.selftest[0], a.selftest[1]) else 0)
    logf = open(a.log, 'w') if a.log else None

    def out(s):
        print(s, flush=True)
        if logf:
            logf.write(s + '\n')
    res = summarize(a.work, a.partial, out)
    if logf:
        logf.close()
    sys.exit(0 if res['errors'] == 0 else 1)


if __name__ == '__main__':
    main()
