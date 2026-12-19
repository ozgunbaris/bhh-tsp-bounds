"""Independent re-summation of a vp_run.py work directory (task D): the verified value of the gap term.

Reads <work>/manifest.json, every <work>/done/<id>.json and <work>/shards/<id>.npz, and optionally the summary lines
that vp_run.py printed (--lines FILE ...).  It imports only numpy and the Python standard library (no numba, no vp_*
module), and it does not use the shard sums of the driver: every sum is recomputed from the stored values.

Checks per shard (any failure is an error; an error means no final value and exit code 1, also with --partial; without
--partial a missing shard is an error too):
- the npz exists, its sha256 equals the done record (and the summary line, if given);
- the metadata of the npz (id, level j, t, band, columns, parameters, code hashes) equals the manifest, and the t of
  the shard equals the t of its level (task F, F2);
- counts: cells = manifest cells, per-column cells = manifest, n_sub = 4 cells, the bit mask has n_sub bits (padding
  bits 0), its population count = number of stored values = n_pos = sum of the per-column counts; every stored value
  is finite and > 0; the done record has the same counts and sums as the npz;
- the driver's round-down sums (shard and per column) are <= the exact sums computed here, and within
  n_pos * 2^-52 of them.
Level grid: t_j = k_j/1600 with the G1 steps of DESIGN 3.3 (recomputed here), t_0 = 0, weights w_j = t_j - t_{j-1}
in exact rational arithmetic from the binary64 t_j of the manifest.  The manifest's t_{j-1} must equal both the t of
the previous manifest level and the previous G1 point.  Columns of a level must be covered by its shards without gaps
or overlaps, and shard ids must be unique.  Completeness (task H1): the manifest records for every selected level its
number of columns n_cols and cells n_cells (vp_run.py plan); a selected level must have at least one shard, its last
shard must end at column n_cols, its shards must hold n_cells cells, and the n_cells of each shard must equal the sum
of its per-column counts.  A manifest without n_cols and n_cells (written before task H1) is an error.
Sums use only the levels without a level error (grid, columns, duplicate ids) and only the shards without an error
(task F, F1).  With errors, no FINAL line is printed and the exit code is 1; with --partial the sum over the remaining
levels and shards is still printed, labelled 'PARTIAL with errors'.

Sums: each stored L_k is a binary64 lower bound; their sum over a level is computed exactly (integer arithmetic on
the binary64 significands, grouped by exponent; cross-checked with math.fsum).  The value of the gap term is
  sum_j w_j sum_k max(0, L_k(t_j))
in exact rational arithmetic, rounded down to binary64 once at the end (Theorem 10 with Lemma 1).  Per-level values
are printed rounded down.  The shadow (floating-point (c), accurate main integrals with the verified tables) is
summed in floating point and is not a bound.

usage: python3 vp_sum.py --work W [--partial] [--lines FILE ...] [--band LO HI] [--classes] [--log FILE]
       python3 vp_sum.py --selftest DIR [--against FILE]
            synthetic work directories: clean, corrupted, incomplete; with --against, the summation and the command
            line of another copy of vp_sum.py are tested (to show that a test fails on the code before a fix)
The last line is 'errors: K' (K must be 0 for a final value).  Exit code: 0 if K = 0, else 1 (also with --partial).
"""
import argparse
import collections
import hashlib
import importlib.util
import json
import math
import os
import shutil
import subprocess
import sys
from fractions import Fraction

import numpy as np

TUNIT = 1600
G1_SPEC = ((32, 1), (96, 2), (240, 4), (480, 8), (800, 16))
# per-column aggregate columns written by vp_run.py (checked against the names stored in each npz)
AG_NAMES = ['cells', 'computed', 'skipped', 'subpos', 'ver_dn', 'shadow', 'M_acc', 'rows', 'boxes', 'box_invalid',
            'sub_T00gt1', 'sub_zinv', 'sub_nonfinite', 'cells_badp', 'audit_cells', 'audit_ver', 'audit_subpos',
            'skip_shadow_pos', 'skip_shadow_neg', 'u_steps', 'early_stop', 'mv_fallbacks', 'rows_hull_differ',
            'bins_used']
AG = {n: i for i, n in enumerate(AG_NAMES)}
CA_NAMES = ['cells', 'subpos', 'ver', 'shadow', 'M_acc', 'M_ver', 'M_acc_bounded', 'shadow_bounded']
CA = {n: i for i, n in enumerate(CA_NAMES)}
COUNT_KEYS = ['n_cells', 'n_sub', 'n_pos', 'n_skipped', 'n_badp', 'n_rows', 'n_boxes', 'n_box_invalid', 'n_sub_t00',
              'n_sub_zinv', 'n_sub_nonfinite', 'n_audit', 'n_audit_pos', 'n_rows_hull_differ', 'n_computed']
ULP = 2.0 ** -52


# ------------------------------------------------------------------------------------------------ exact arithmetic
def g1_grid():
    ks = []
    k = 0
    for end, step in G1_SPEC:
        while k < end:
            k += step
            ks.append(k)
    return ks


def exact_sum(x):
    """exact sum of the finite binary64 values x (numpy array) as a pair (N, E) with value N * 2^E (Python ints)"""
    x = np.asarray(x, dtype=np.float64)
    if x.size == 0:
        return 0, 0
    if not np.all(np.isfinite(x)):
        raise ValueError('non-finite value')
    m, e = np.frexp(x)                         # x = m 2^e, 0.5 <= |m| < 1
    mi = (m * 2.0 ** 53).astype(np.int64)      # exact: |m| 2^53 is an integer below 2^53
    ee = e.astype(np.int64) - 53
    if not np.array_equal(np.ldexp(mi.astype(np.float64), ee), x):
        raise ValueError('significand split not exact')
    order = np.argsort(ee, kind='stable')
    ee = ee[order]
    mi = mi[order]
    hi = mi >> 26                               # |hi| < 2^27, floor division for negatives
    lo = mi - (hi << 26)                        # 0 <= lo < 2^26
    starts = np.flatnonzero(np.r_[True, ee[1:] != ee[:-1]])
    shi = np.add.reduceat(hi, starts)          # exact: at most 2^27 * n < 2^63 for n < 2^36
    slo = np.add.reduceat(lo, starts)
    emin = int(ee[0])
    N = 0
    for k, s0 in enumerate(starts):
        N += ((int(shi[k]) << 26) + int(slo[k])) << (int(ee[s0]) - emin)
    return N, emin


def to_frac(p):
    N, E = p
    return Fraction(N) * Fraction(2) ** E


def round_down(F):
    """largest binary64 <= the rational F"""
    d = float(F)                                # correctly rounded (int / int true division)
    if Fraction(d) > F:
        d = math.nextafter(d, -math.inf)
    return d


def round_up(F):
    d = float(F)
    if Fraction(d) < F:
        d = math.nextafter(d, math.inf)
    return d


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for blk in iter(lambda: f.read(1 << 20), b''):
            h.update(blk)
    return h.hexdigest()


def read_lines(paths):
    out = {}
    for p in paths or []:
        with open(p) as f:
            for ln in f:
                ln = ln.strip()
                k = ln.find('SHARD ')
                if k < 0:
                    continue
                parts = ln[k:].split()
                rec = {'id': parts[1]}
                for q in parts[2:]:
                    if '=' in q:
                        a, b = q.split('=', 1)
                        rec[a] = b
                out[rec['id']] = rec
    return out


# ------------------------------------------------------------------------------------------------ main check
def summarize(work, partial=False, lines=None, band=None, classes=False, out=print):
    errors = []
    nolines = []

    def err(msg):
        errors.append(msg)
        if len(errors) <= 30:
            out('ERROR ' + msg)

    with open(os.path.join(work, 'manifest.json')) as f:
        man = json.load(f)
    lrec = read_lines(lines)
    levels = man['levels']
    ks = g1_grid()
    if len(levels) != len(ks):
        err('manifest has %d levels, G1 has %d' % (len(levels), len(ks)))
    # level grid.  A level with an error here is left out of every sum (task F, F1): its weight w_j = t_j - t_{j-1}
    # is used only if t_j and t_{j-1} are the G1 points of position j, so that the intervals (t_{j-1}, t_j] of the
    # summed levels are disjoint.
    lev_bad = [False] * len(levels)
    tprev = 0.0
    for q, lv in enumerate(levels):
        t = float(lv['t'])
        tp = float(lv['t_prev'])
        if q >= len(ks):
            err('level %d: beyond the %d levels of G1' % (q + 1, len(ks)))
            lev_bad[q] = True
        elif not (lv['j'] == q + 1 and lv['k'] == ks[q] and t == ks[q] / TUNIT and repr(t) == lv['t']):
            err('level %d: t %s is not k/1600 of G1 (k %d)' % (q + 1, lv['t'], ks[q]))
            lev_bad[q] = True
        gprev = (ks[q - 1] / TUNIT if q > 0 else 0.0) if q < len(ks) else tprev
        if tp != tprev or tp != gprev:
            err('level %d: t_prev %s differs from the previous level %r or from the previous G1 point %r' % (
                q + 1, lv['t_prev'], tprev, gprev))
            lev_bad[q] = True
        if not (t > tp):
            err('level %d: t not increasing' % (q + 1))
            lev_bad[q] = True
        tprev = t
    shards_by_j = {}
    for s in man['shards']:
        shards_by_j.setdefault(s['j'], []).append(s)
    ids = [s['id'] for s in man['shards']]
    dup_ids = set(x for x, n in collections.Counter(ids).items() if n > 1)
    dup_j = set()
    if dup_ids:
        err('duplicate shard ids in the manifest: %s' % ', '.join(sorted(dup_ids)[:5]))
        dup_j = set(s['j'] for s in man['shards'] if s['id'] in dup_ids)
    lev_out = []
    total = Fraction(0)
    shadow_total = 0.0
    nmissing = 0
    nbad_shards = 0
    nbad_levels = 0
    cls_tot = None
    band_rows = []
    for q, lv in enumerate(levels):
        j = lv['j']
        t = float(lv['t'])
        w = Fraction(t) - Fraction(float(lv['t_prev']))
        shs = shards_by_j.get(j, [])
        if not lv['selected']:
            lev_out.append(dict(j=j, t=t, w=w, present=0, nshard=0, val=None))
            continue
        nerr_level = len(errors)
        # columns of the level must be covered by its shards without gaps or overlaps
        cols = sorted((s['col_lo'], s['col_hi']) for s in shs)
        for a, b in zip(cols, cols[1:]):
            if a[1] != b[0]:
                err('level %d: shard columns not contiguous: %s %s' % (j, a, b))
        if cols and cols[0][0] != 0:
            err('level %d: first column %d' % (j, cols[0][0]))
        # completeness (task H1; audit v3 F2 second half, audit v4 item 2, mutant S10)
        if not shs:
            err('level %d: selected, but no shard in the manifest' % j)
        if not ('n_cols' in lv and 'n_cells' in lv):
            err('level %d: the manifest does not record the number of columns and cells of the level (a manifest '
                'written before task H1); completeness cannot be checked' % j)
        else:
            if cols and cols[-1][1] != lv['n_cols']:
                err('level %d: the last shard ends at column %d, the level has %d columns' % (j, cols[-1][1],
                                                                                            lv['n_cols']))
            if sum(s['n_cells'] for s in shs) != lv['n_cells']:
                err('level %d: the shards hold %d cells, the level has %d' % (j, sum(s['n_cells'] for s in shs),
                                                                            lv['n_cells']))
        for s in shs:
            if not (len(s['col_cells']) == s['col_hi'] - s['col_lo'] == len(s['col_rows']) == len(s['col_r3lo']) ==
                    len(s['col_r3hi'])):
                err('shard %s: the manifest lists %d column counts for the columns %d .. %d' % (
                    s['id'], len(s['col_cells']), s['col_lo'], s['col_hi'] - 1))
            if s['n_cells'] != sum(s['col_cells']):
                err('shard %s: manifest n_cells %d differs from the sum %d of its column counts' % (
                    s['id'], s['n_cells'], sum(s['col_cells'])))
        lev_ok = not lev_bad[q] and j not in dup_j and len(errors) == nerr_level
        parts = []
        sh_sum = 0.0
        present = 0
        cnt = dict.fromkeys(COUNT_KEYS, 0)
        aud = 0.0
        skneg = 0.0
        skpos = 0.0
        bandp = []
        for s in shs:
            sid = s['id']
            npz_path = os.path.join(work, 'shards', sid + '.npz')
            done_path = os.path.join(work, 'done', sid + '.json')
            if not (os.path.exists(npz_path) and os.path.exists(done_path)):
                nmissing += 1
                if not partial:
                    err('shard %s missing' % sid)
                continue
            # a shard with any error below is left out of every sum (task F, F1)
            nerr_shard = len(errors)
            with open(done_path) as f:
                rec = json.load(f)
            hx = sha256_file(npz_path)
            if rec.get('sha256') != hx:
                err('shard %s: sha256 %s differs from the done record %s' % (sid, hx, rec.get('sha256')))
                nbad_shards += 1
                continue
            if sid in lrec and lrec[sid].get('sha256') != hx:
                err('shard %s: sha256 differs from the summary line' % sid)
                nbad_shards += 1
                continue
            if lines and sid not in lrec:
                nolines.append(sid)          # warning only: a run killed between the done record and the line
            d = np.load(npz_path, allow_pickle=False)
            meta = json.loads(str(d['meta']))
            ok = True
            for key in ('id', 'j', 't', 'band', 'col_lo', 'col_hi'):
                if meta.get(key) != s[key]:
                    err('shard %s: meta %s = %r, manifest %r' % (sid, key, meta.get(key), s[key]))
                    ok = False
            # the shard was computed at its own t (vp_run.run_shard uses the shard's t): it must be the t of its level
            # (task F, F2), else L_k(t') would be weighted with w_j
            if s['t'] != lv['t']:
                err('shard %s: t %s differs from the t %s of its level %d' % (sid, s['t'], lv['t'], j))
                ok = False
            if meta.get('params') != man['params']:
                err('shard %s: parameters differ from the manifest' % sid)
                ok = False
            if meta.get('code') != man['code']:
                err('shard %s: code hashes differ from the manifest' % sid)
                ok = False
            if meta.get('ag_names') != AG_NAMES or meta.get('ca_names') != CA_NAMES:
                err('shard %s: aggregate layout differs' % sid)
                ok = False
            if not ok:
                nbad_shards += 1
                continue
            c = meta['counts']
            L = d['Lpos']
            mask = np.unpackbits(d['mask'])
            AGG = d['col_agg']
            nsub = c['n_sub']
            if c['n_cells'] != s['n_cells'] or nsub != 4 * s['n_cells']:
                err('shard %s: %d cells (%d sub-cells), manifest %d' % (sid, c['n_cells'], nsub, s['n_cells']))
                ok = False
            if not np.array_equal(AGG[:, AG['cells']].astype(np.int64), np.array(s['col_cells'], np.int64)):
                err('shard %s: per-column cells differ from the manifest' % sid)
                ok = False
            if not np.array_equal(d['col_idx'], np.arange(s['col_lo'], s['col_hi'])):
                err('shard %s: column indices differ' % sid)
                ok = False
            if not (np.array_equal(d['col_r3'][:, 0], np.array(s['col_r3lo'])) and
                    np.array_equal(d['col_r3'][:, 1], np.array(s['col_r3hi']))):
                err('shard %s: column edges differ from the manifest' % sid)
                ok = False
            if mask.size < nsub or mask.size - nsub >= 8 or np.any(mask[nsub:]):
                err('shard %s: mask of %d bits for %d sub-cells' % (sid, mask.size, nsub))
                ok = False
            npop = int(mask[:nsub].sum())
            if not (npop == L.size == c['n_pos'] == int(AGG[:, AG['subpos']].sum())):
                err('shard %s: positive sub-cells: mask %d, values %d, count %d, columns %d' % (
                    sid, npop, L.size, c['n_pos'], int(AGG[:, AG['subpos']].sum())))
                ok = False
            if not (np.all(np.isfinite(L)) and np.all(L > 0.0)):
                err('shard %s: stored values not finite and positive' % sid)
                ok = False
            if rec.get('counts') != c or rec.get('vsum') != meta['vsum'] or rec.get('ssum') != meta['ssum']:
                err('shard %s: done record differs from the npz metadata' % sid)
                ok = False
            if sid in lrec:
                lr = lrec[sid]
                for key, val in (('cells', c['n_cells']), ('subpos', c['n_pos']), ('skipped', c['n_skipped'])):
                    if int(lr.get(key, -1)) != val:
                        err('shard %s: summary line %s = %s, npz %d' % (sid, key, lr.get(key), val))
                        ok = False
                if lr.get('vsum') != meta['vsum']:
                    err('shard %s: summary line vsum differs' % sid)
                    ok = False
            if not ok:
                nbad_shards += 1
                continue
            ex = exact_sum(L)
            exf = to_frac(ex)
            vs = float(d['vsum'][0])
            if repr(vs) != meta['vsum']:
                err('shard %s: vsum array and metadata differ' % sid)
            if not (Fraction(vs) <= exf):
                err('shard %s: driver sum %r above the exact sum %r' % (sid, vs, float(exf)))
            if exf - Fraction(vs) > Fraction(ULP) * max(L.size, 1) * exf:
                err('shard %s: driver sum %r too far below the exact sum %r' % (sid, vs, float(exf)))
            fs = math.fsum(L.tolist())
            if fs != float(exf):
                err('shard %s: fsum %r differs from the rounded exact sum %r' % (sid, fs, float(exf)))
            # per column
            npc = AGG[:, AG['subpos']].astype(np.int64)
            off = np.r_[0, np.cumsum(npc)]
            bandp_shard = []
            for qc in range(AGG.shape[0]):
                cx = to_frac(exact_sum(L[off[qc]:off[qc + 1]]))
                cv = AGG[qc, AG['ver_dn']]
                if not (Fraction(float(cv)) <= cx) or cx - Fraction(float(cv)) > Fraction(ULP) * max(npc[qc], 1) * cx:
                    err('shard %s column %d: driver column sum %r, exact %r' % (sid, qc, cv, float(cx)))
                if band is not None:
                    r3a, r3b = d['col_r3'][qc]
                    if r3a >= band[0] and r3b <= band[1]:
                        bandp_shard.append((cx, float(AGG[qc, AG['shadow']]), float(AGG[qc, AG['M_acc']]),
                                            int(AGG[qc, AG['cells']])))
            if repr(float(AGG[:, AG['shadow']].sum())) != meta['ssum'] and \
                    abs(float(AGG[:, AG['shadow']].sum()) - float(meta['ssum'])) > 1e-12 * abs(float(meta['ssum'])):
                err('shard %s: shadow sum of the columns differs from the metadata' % sid)
            if len(errors) > nerr_shard:
                nbad_shards += 1
                continue
            parts.append(ex)
            bandp.extend(bandp_shard)
            sh_sum += float(AGG[:, AG['shadow']].sum())
            for key in COUNT_KEYS:
                cnt[key] += c[key]
            aud += float(AGG[:, AG['audit_ver']].sum())
            skneg += float(AGG[:, AG['skip_shadow_neg']].sum())
            skpos += float(AGG[:, AG['skip_shadow_pos']].sum())
            CAG = d['cls_agg']
            cls_tot = CAG.copy() if cls_tot is None else cls_tot + CAG
            present += 1
        # exact level sum
        if parts:
            emin = min(p[1] for p in parts)
            lev = Fraction(sum(p[0] << (p[1] - emin) for p in parts)) * Fraction(2) ** emin
        else:
            lev = Fraction(0)
        complete = present == len(shs)
        if lev_ok:
            total += w * lev
            shadow_total += float(w) * sh_sum
        else:
            nbad_levels += 1
        lev_out.append(dict(j=j, t=t, w=w, present=present, nshard=len(shs), val=lev, shadow=sh_sum, cnt=cnt,
                            audit=aud, skneg=skneg, skpos=skpos, complete=complete, left_out=not lev_ok))
        if band is not None and bandp and lev_ok:
            bx = sum(p[0] for p in bandp)
            band_rows.append((j, t, bx, sum(p[1] for p in bandp), sum(p[2] for p in bandp), sum(p[3] for p in bandp),
                              len(bandp)))
    # report
    sel = [x for x in lev_out if x['val'] is not None]
    out('vp_sum.py: work %s; manifest: %d levels (%d selected), %d shards; kind %s, skip_eps %s, audit_mod %s, nq %s,'
        ' refine_sing %s' % (work, len(levels), len(sel), len(man['shards']), man['params']['kind'],
                             man['params']['skip_eps'], man['params']['audit_mod'], man['params']['nq'],
                             man['params']['refine_sing']))
    out('per level: j, t_j, w_j, shards present/total, cells, skipped, positive sub-cells, Z_k invalid, T00+ > 1, '
        'badp, verified level value sum_k max(0, L_k) (exact, rounded down), shadow, verified/shadow, w_j * value')
    for x in sel:
        if x['present'] == 0:
            continue
        c = x['cnt']
        v = round_down(x['val'])
        out('  %3d %-9s %-8.6g %3d/%-3d %9d %8d %9d %6d %7d %4d  %.10e  %.10e  %.6f  %.6e%s' % (
            x['j'], repr(x['t']), float(x['w']), x['present'], x['nshard'], c['n_cells'], c['n_skipped'], c['n_pos'],
            c['n_sub_zinv'], c['n_sub_t00'], c['n_badp'], v, x['shadow'], v / x['shadow'] if x['shadow'] > 0 else 0,
            round_down(x['w'] * x['val']), '  LEFT OUT (level error)' if x['left_out'] else ''))
        out('       audit of skipped cells: %d cells, positive verified value they would add %.3e (not summed); '
            'shadow of skipped cells: positive %.3e, negative %.3e; boxes %d (invalid %d); rows with differing hulls '
            '%d; computed cells %d' % (c['n_audit'], x['audit'], x['skpos'], x['skneg'], c['n_boxes'],
                                        c['n_box_invalid'], c['n_rows_hull_differ'], c['n_computed']))
    if band is not None:
        out('band r3 in [%g, %g] (columns inside the band): level, columns, cells, verified (exact, rounded down), '
            'shadow, accurate int rho G' % (band[0], band[1]))
        for (j, t, bx, bs, bm, bc, nc) in band_rows:
            out('  %3d t = %-8r columns %2d cells %8d verified %.10e shadow %.10e (verified/shadow %.6f) int rho G '
                '%.6e' % (j, t, nc, bc, round_down(bx), bs, round_down(bx) / bs if bs > 0 else 0, bm))
    if classes and cls_tot is not None:
        names = ['skipped', 'bad', 'trivial', 'peano', 'gradient', 'fallback1', 'twostate', 'threestate', 'corner']
        out('by cell class (all present shards, unweighted sums over levels): cells, positive sub-cells, verified, '
            'shadow, shadow - verified, accurate int rho G, M- loss of bounded cells (percent)')
        for k, nm in enumerate(names):
            r = cls_tot[k]
            if r[CA['cells']] == 0:
                continue
            ml = 100 * (r[CA['M_acc_bounded']] - r[CA['M_ver']]) / r[CA['M_acc_bounded']] \
                if r[CA['M_acc_bounded']] > 0 else 0.0
            out('  %-10s %10d %10d %.6e %.6e %.4e %.6e %.3f' % (
                nm, r[CA['cells']], r[CA['subpos']], r[CA['ver']], r[CA['shadow']], r[CA['shadow']] - r[CA['ver']],
                r[CA['M_acc']], ml))
    complete = nmissing == 0 and all(x['complete'] for x in sel)
    value = round_down(total)      # levels without a level error, shards without an error
    out('shards missing: %d' % nmissing)
    if lines:
        out('summary lines: %d shards matched; %d shards with a valid done record have no line (warning, not an error;'
            ' %s)' % (sum(1 for x in lrec if x in set(ids)), len(nolines), ', '.join(nolines[:5])))
    # 'final' is the printed value when there are no errors (FINAL, or PARTIAL for an incomplete run), else None;
    # 'partial_value' is the printed PARTIAL value (with or without errors), else None (task F, F1)
    res = dict(errors=len(errors), final=None, partial_value=None, final_line=False, total=total,
               shadow=shadow_total, levels=lev_out, complete=complete, levels_left_out=nbad_levels,
               shards_left_out=nbad_shards)
    if errors:
        out('left out of every sum: %d levels with a level error, %d shards with an error' % (nbad_levels, nbad_shards))
        out('no final value (errors)')
        if not partial:
            out('errors: %d' % len(errors))
            return res
        out('PARTIAL with errors (%d errors; %d of %d levels selected, %d levels and %d shards left out, %d shards '
            'missing): sum over the levels and shards without errors %.12e (%r); exit code 1: find the cause of every '
            'error before this value is used' % (len(errors), len(sel), len(levels), nbad_levels, nbad_shards, nmissing,
                                                  value, value))
        res.update(partial_value=value)
    elif complete and len(sel) == len(levels):
        out('FINAL: gap term (1/2)E°[A(o)] >= %.12e   (sum_j w_j sum_k max(0, L_k), exact, rounded down; %r)' % (
            value, value))
        res.update(final=value, final_line=True)
    else:
        out('PARTIAL (%d of %d levels selected, %d shards missing): sum over the present shards %.12e (%r), a valid '
            'lower bound of the gap term because absent shards and levels contribute 0 (Theorem 10, Lemma 2)' % (
                len(sel), len(levels), nmissing, value, value))
        res.update(final=value, partial_value=value)
    out('shadow total sum_j w_j (shadow level value): %.12e (floating point, not a bound)' % shadow_total)
    out('errors: %d' % len(errors))
    return res


# ------------------------------------------------------------------------------------------------ self-test
def _dn_add(a, b):
    """a + b rounded down (TwoSum error term decides the direction)"""
    s = a + b
    bb = s - a
    e = (a - (s - bb)) + (b - bb)
    return math.nextafter(s, -math.inf) if e < 0.0 else s


def _write_synth(work, nlev_sel, rng, params, code, levsum=None):
    """synthetic work directory in the format of vp_run.py; returns the exact total.  If levsum is a dict, it receives
    {j: (w_j, exact level sum)} for the selected levels."""
    os.makedirs(os.path.join(work, 'shards'))
    os.makedirs(os.path.join(work, 'done'))
    ks = g1_grid()
    levels = []
    tprev = 0.0
    sel = set(int(x) for x in rng.choice(len(ks), nlev_sel, replace=False))
    shards = []
    total = Fraction(0)
    for q, k in enumerate(ks):
        t = k / TUNIT
        levels.append(dict(j=q + 1, k=k, t=repr(t), t_prev=repr(tprev), selected=q in sel))
        w = Fraction(t) - Fraction(tprev)
        tprev = t
        if q not in sel:
            continue
        nb = int(rng.integers(1, 4))
        col = 0
        ncell_lev = 0
        lev = Fraction(0)
        for b in range(nb):
            ncol = int(rng.integers(1, 4))
            cc = [int(x) for x in rng.integers(0, 300, ncol)]
            r3lo = [0.1 * b + 0.01 * i for i in range(ncol)]
            r3hi = [x + 0.01 for x in r3lo]
            sid = 'L%03d_B%02d' % (q + 1, b)
            s = dict(id=sid, j=q + 1, t=repr(t), band=b, col_lo=col, col_hi=col + ncol, r3_lo=r3lo[0],
                     r3_hi=r3hi[-1], n_cells=sum(cc), n_rows=ncol, col_cells=cc, col_rows=[1] * ncol,
                     col_r3lo=r3lo, col_r3hi=r3hi)
            col += ncol
            ncell_lev += sum(cc)
            shards.append(s)
            n = sum(cc)
            mask = rng.random(4 * n) < 0.6
            npos = int(mask.sum())
            L = 10.0 ** rng.uniform(-16, -5, npos)
            if npos > 3:
                L[0] = 5e-324            # subnormal
                L[1] = np.nextafter(1e-300, 1.0)
            AGG = np.zeros((ncol, len(AG_NAMES)))
            o = 0
            for q2 in range(ncol):
                sub = mask[4 * sum(cc[:q2]):4 * sum(cc[:q2 + 1])]
                m = int(sub.sum())
                AGG[q2, AG['cells']] = cc[q2]
                AGG[q2, AG['subpos']] = m
                y = 0.0
                for v in L[o:o + m].tolist():
                    y = _dn_add(y, v)
                AGG[q2, AG['ver_dn']] = y
                AGG[q2, AG['shadow']] = y * 1.01
                o += m
            vs = 0.0
            for v in L.tolist():
                vs = _dn_add(vs, v)
            ss = float(AGG[:, AG['shadow']].sum())
            counts = dict.fromkeys(COUNT_KEYS, 0)
            counts.update(n_cells=n, n_sub=4 * n, n_pos=npos, n_computed=n)
            meta = dict(id=sid, j=q + 1, t=repr(t), band=b, col_lo=s['col_lo'], col_hi=s['col_hi'], params=params,
                        code=code, counts=counts, vsum=repr(vs), ssum=repr(ss), format=1, ag_names=AG_NAMES,
                        ca_names=CA_NAMES)
            p = os.path.join(work, 'shards', sid + '.npz')
            np.savez_compressed(p, meta=np.array(json.dumps(meta, sort_keys=True)), Lpos=L, mask=np.packbits(mask),
                                col_idx=np.arange(s['col_lo'], s['col_hi'], dtype=np.int64),
                                col_r3=np.array([r3lo, r3hi]).T.copy(), col_agg=AGG, cls_agg=np.zeros((9, 8)),
                                vsum=np.array([vs]), ssum=np.array([ss]))
            rec = dict(id=sid, sha256=sha256_file(p), counts=counts, vsum=repr(vs), ssum=repr(ss))
            with open(os.path.join(work, 'done', sid + '.json'), 'w') as f:
                json.dump(rec, f)
            lev += sum((Fraction(v) for v in L.tolist()), Fraction(0))
        levels[-1]['n_cols'] = col
        levels[-1]['n_cells'] = ncell_lev
        total += w * lev
        if levsum is not None:
            levsum[q + 1] = (w, lev)
    man = dict(levels=levels, params=params, code=code, shards=shards)
    with open(os.path.join(work, 'manifest.json'), 'w') as f:
        json.dump(man, f)
    return total


def _load_module(path):
    spec = importlib.util.spec_from_file_location('vp_sum_under_test', path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def selftest(base, against=None):
    """synthetic work directories.  The module under test S is this file, or the copy of vp_sum.py given by against
    (its summarize, exact_sum, to_frac, round_down, round_up and its command line); the synthetic directories, the
    corruptions and the expected values come from this file."""
    S = _load_module(against) if against else sys.modules[__name__]
    script = os.path.abspath(against if against else __file__)
    print('vp_sum.py self-test of %s (sha256 %s)' % (script, sha256_file(script)))
    rng = np.random.default_rng(9301)
    params = dict(kind='aligned', skip_eps=0.0, audit_mod=50, nq=2, refine_sing=1)
    code = {'vp_run.py': 'x'}
    fails = 0
    quiet = (lambda s: None)
    os.makedirs(base, exist_ok=True)

    def fresh(name, nsel, levsum=None, seed=None):
        w = os.path.join(base, name)
        if os.path.exists(w):
            shutil.rmtree(w)
        g = np.random.default_rng(rng.integers(1 << 30) if seed is None else seed)
        return w, _write_synth(w, nsel, g, params, code, levsum)

    # exact_sum against Fraction sums, including negative, subnormal and huge values
    for it in range(300):
        n = int(rng.integers(0, 2000))
        x = 10.0 ** rng.uniform(-320, 300, n) * rng.choice([-1.0, 1.0], n)
        x[rng.random(n) < 0.05] = 0.0
        ex = sum((Fraction(v) for v in x.tolist()), Fraction(0))
        if S.to_frac(S.exact_sum(x)) != ex:
            fails += 1
    print('[%s] exact_sum: 300 arrays against Fraction sums' % ('ok' if fails == 0 else 'FAIL'))
    # clean, complete selection of 150 levels is too large: select all levels with few shards
    w, tot = fresh('clean', 150)
    r = S.summarize(w, out=quiet)
    if not (r['errors'] == 0 and r['final'] == round_down(tot) and r['complete']):
        fails += 1
        print('  FAIL clean: errors %d, final %r, expected %r' % (r['errors'], r['final'], round_down(tot)))
    print('[%s] clean synthetic run: 150 levels, final value equals the rounded-down Fraction total %r' % (
        'ok' if r['final'] == round_down(tot) else 'FAIL', round_down(tot)))
    # corruptions, each must give errors > 0 and no final value
    cases = []

    def corrupt_byte(w):
        sh = sorted(os.listdir(os.path.join(w, 'shards')))[0]
        p = os.path.join(w, 'shards', sh)
        with open(p, 'r+b') as f:
            f.seek(200)
            b = f.read(1)
            f.seek(200)
            f.write(bytes([b[0] ^ 4]))
    cases.append(('one byte of an npz changed', corrupt_byte))

    def remove_shard(w):
        sh = sorted(os.listdir(os.path.join(w, 'done')))[1]
        os.remove(os.path.join(w, 'done', sh))
    cases.append(('a done record removed', remove_shard))

    def change_count(w):
        sh = sorted(os.listdir(os.path.join(w, 'done')))[2]
        p = os.path.join(w, 'done', sh)
        rec = json.load(open(p))
        rec['counts']['n_pos'] += 1
        json.dump(rec, open(p, 'w'))
    cases.append(('a count in a done record changed', change_count))

    def change_manifest_cells(w):
        p = os.path.join(w, 'manifest.json')
        man = json.load(open(p))
        man['shards'][3]['n_cells'] += 1
        man['shards'][3]['col_cells'][0] += 1
        json.dump(man, open(p, 'w'))
    cases.append(('manifest cell count changed (a cell not processed)', change_manifest_cells))

    def rewrite_value(w):
        # one stored value replaced and the hash updated: the driver's sums in the metadata no longer match
        sh = sorted(os.listdir(os.path.join(w, 'shards')))[0]
        p = os.path.join(w, 'shards', sh)
        d = dict(np.load(p, allow_pickle=False))
        L = d['Lpos'].copy()
        L[np.argmax(L)] *= 4.0
        d['Lpos'] = L
        np.savez_compressed(p, **d)
        dp = os.path.join(w, 'done', sh.replace('.npz', '.json'))
        rec = json.load(open(dp))
        rec['sha256'] = sha256_file(p)
        json.dump(rec, open(dp, 'w'))
    cases.append(('a stored value enlarged, hash updated', rewrite_value))

    def change_code(w):
        sh = sorted(os.listdir(os.path.join(w, 'shards')))[0]
        p = os.path.join(w, 'shards', sh)
        d = dict(np.load(p, allow_pickle=False))
        meta = json.loads(str(d['meta']))
        meta['code'] = {'vp_run.py': 'y'}
        d['meta'] = np.array(json.dumps(meta, sort_keys=True))
        np.savez_compressed(p, **d)
        dp = os.path.join(w, 'done', sh.replace('.npz', '.json'))
        rec = json.load(open(dp))
        rec['sha256'] = sha256_file(p)
        json.dump(rec, open(dp, 'w'))
    cases.append(('code hash of a shard differs from the manifest', change_code))

    def change_t(w):
        p = os.path.join(w, 'manifest.json')
        man = json.load(open(p))
        man['levels'][5]['t'] = repr(float(man['levels'][5]['t']) * (1 + 1e-15))
        json.dump(man, open(p, 'w'))
    cases.append(('a level t moved off the G1 grid', change_t))

    def change_mask(w):
        sh = sorted(os.listdir(os.path.join(w, 'shards')))[1]
        p = os.path.join(w, 'shards', sh)
        d = dict(np.load(p, allow_pickle=False))
        m = np.unpackbits(d['mask'])
        k = int(np.flatnonzero(m == 0)[0])
        m[k] = 1
        d['mask'] = np.packbits(m)
        np.savez_compressed(p, **d)
        dp = os.path.join(w, 'done', sh.replace('.npz', '.json'))
        rec = json.load(open(dp))
        rec['sha256'] = sha256_file(p)
        json.dump(rec, open(dp, 'w'))
    cases.append(('a mask bit set without a value, hash updated', change_mask))

    for name, fn in cases:
        w, tot = fresh('case', 40)
        fn(w)
        r = S.summarize(w, out=quiet)
        ok = r['errors'] > 0 and r['final'] is None
        if not ok:
            fails += 1
        print('[%s] %s: errors %d, final value %s' % ('ok' if ok else 'FAIL', name, r['errors'], r['final']))
    # partial mode: a missing shard lowers the value and is still reported
    w, tot = fresh('partial', 40)
    sh = sorted(os.listdir(os.path.join(w, 'done')))[0]
    os.remove(os.path.join(w, 'done', sh))
    r = S.summarize(w, partial=True, out=quiet)
    ok = r['errors'] == 0 and r['final'] is not None and r['final'] <= round_down(tot) and not r['complete']
    if not ok:
        fails += 1
    print('[%s] partial mode with one shard absent: value %r <= complete value %r' % (
        'ok' if ok else 'FAIL', r['final'], round_down(tot)))
    # summary lines: a line with a different hash is detected
    w, tot = fresh('lines', 20)
    lp = os.path.join(w, 'lines.txt')
    with open(lp, 'w') as f:
        for fn in sorted(os.listdir(os.path.join(w, 'done'))):
            rec = json.load(open(os.path.join(w, 'done', fn)))
            c = rec['counts']
            f.write('SHARD %s j=0 t=0 band=0 cells=%d computed=0 skipped=%d subpos=%d zinv=0 badp=0 vsum=%s ssum=%s '
                    'sha256=%s\n' % (rec['id'], c['n_cells'], c['n_skipped'], c['n_pos'], rec['vsum'], rec['ssum'],
                                     rec['sha256']))
    r1 = S.summarize(w, lines=[lp], out=quiet)
    txt = open(lp).read().splitlines()
    txt[0] = txt[0][:-1] + ('0' if txt[0][-1] != '0' else '1')
    open(lp, 'w').write('\n'.join(txt) + '\n')
    r2 = S.summarize(w, lines=[lp], out=quiet)
    ok = r1['errors'] == 0 and r2['errors'] > 0
    if not ok:
        fails += 1
    print('[%s] summary lines: matching lines accepted (errors %d), one changed hash detected (errors %d)' % (
        'ok' if ok else 'FAIL', r1['errors'], r2['errors']))
    fails += _selftest_fix_f(S, script, fresh)
    shutil.rmtree(base, ignore_errors=True)
    print('total failures: %d' % fails)
    return fails


def _selftest_fix_f(S, script, fresh):
    """tests of task F (FIXES.md).  F3: round_down and round_up against their definition (the earlier test compared
    round_down with itself).  F1, F2 and the corruptions of F3: corrupted work directories, each summed in strict mode
    and with --partial, through summarize() and through the command line.  Strict: errors > 0, no value, no FINAL line,
    exit code 1.  --partial: errors > 0, no FINAL line, exit code 1, and a PARTIAL value equal to the sum over the levels
    and shards without errors, computed here from the synthetic data (exact, rounded down).  Clean directories keep
    exit code 0."""
    fails = 0
    # round_down, round_up: random rationals from 2^-1162 to 2^961, binary64 values, midpoints of neighbours
    nbad = 0
    g = np.random.default_rng(9302)
    for it in range(20000):
        kind = it % 3
        if kind == 0:
            F = Fraction(int(g.integers(1, 1 << 62)), int(g.integers(1, 1 << 62))) * \
                Fraction(2) ** int(g.integers(-1100, 900))
        else:
            x = float(10.0 ** g.uniform(-320, 300))
            F = Fraction(x) if kind == 1 else (Fraction(x) + Fraction(math.nextafter(x, math.inf))) / 2
        if g.random() < 0.5:
            F = -F
        d = S.round_down(F)
        u = S.round_up(F)
        if not (math.isfinite(d) and Fraction(d) <= F < Fraction(math.nextafter(d, math.inf))):
            nbad += 1
        if not (math.isfinite(u) and Fraction(math.nextafter(u, -math.inf)) < F <= Fraction(u)):
            nbad += 1
    fails += nbad
    print('[%s] round_down and round_up against the definition (largest binary64 <= F, smallest >= F): 20000 '
          'rationals, %d failures' % ('ok' if nbad == 0 else 'FAIL', nbad))

    def npz_path(w, sid):
        return os.path.join(w, 'shards', sid + '.npz')

    def shard_val(w, sid):
        L = np.load(npz_path(w, sid), allow_pickle=False)['Lpos']
        return sum((Fraction(v) for v in L.tolist()), Fraction(0))

    def pick(w):
        """first shard id (sorted) with at least 4 stored values"""
        for f in sorted(os.listdir(os.path.join(w, 'shards'))):
            if np.load(os.path.join(w, 'shards', f), allow_pickle=False)['Lpos'].size >= 4:
                return f[:-4]
        raise RuntimeError('no shard with 4 values')

    def level_of(sid):
        return int(sid[1:4])

    def rewrite(w, sid, fn):
        """apply fn(d, meta) to the npz of shard sid and update its done record (hash, sums, counts)"""
        p = npz_path(w, sid)
        d = dict(np.load(p, allow_pickle=False))
        meta = json.loads(str(d['meta']))
        fn(d, meta)
        d['meta'] = np.array(json.dumps(meta, sort_keys=True))
        np.savez_compressed(p, **d)
        dp = os.path.join(w, 'done', sid + '.json')
        with open(dp) as f:
            rec = json.load(f)
        rec.update(sha256=sha256_file(p), vsum=meta['vsum'], ssum=meta['ssum'], counts=meta['counts'])
        with open(dp, 'w') as f:
            json.dump(rec, f)

    def edit_manifest(w, fn):
        p = os.path.join(w, 'manifest.json')
        with open(p) as f:
            man = json.load(f)
        fn(man)
        with open(p, 'w') as f:
            json.dump(man, f)

    def all_but(ls, js=(), shard=None):
        """exact sum_j w_j S_j over the selected levels not in js, minus w_j * (value of one shard (j, value))"""
        tot = sum((wj * sj for j, (wj, sj) in ls.items() if j not in js), Fraction(0))
        if shard is not None:
            tot -= ls[shard[0]][0] * shard[1]
        return tot

    def c_tprev(w, ls):
        def f(man):
            for lv in man['levels'][100:]:
                lv['t_prev'] = '0.0'
        edit_manifest(w, f)
        return all_but(ls, js=range(101, 151))

    def c_t_off(w, ls):
        j = sorted(ls)[1]

        def f(man):
            lv = man['levels'][j - 1]
            lv['t'] = repr(float(lv['t']) * (1 + 1e-15))
        edit_manifest(w, f)
        return all_but(ls, js=(j, j + 1))          # the level and the next one (its t_prev) are left out

    def c_chain(w, ls):
        j = sorted(ls)[1]
        assert j + 1 in ls

        def f(man):
            tj = repr(float(man['levels'][j - 1]['t']) * (1 - 1e-6))
            man['levels'][j - 1]['t'] = tj
            man['levels'][j]['t_prev'] = tj        # consistent chain, off the G1 grid
        edit_manifest(w, f)
        return all_but(ls, js=(j, j + 1))          # level j+1 has the chain right but not the G1 weight

    def c_vsum_above(w, ls):
        sid = pick(w)
        v = shard_val(w, sid)

        def f(d, meta):
            vs = round_up(v)
            if Fraction(vs) <= v:
                vs = math.nextafter(vs, math.inf)
            d['vsum'] = np.array([vs])
            meta['vsum'] = repr(vs)
        rewrite(w, sid, f)
        return all_but(ls, shard=(level_of(sid), v))

    def c_dup(w, ls):
        sid = pick(w)
        new = sid[:5] + 'B99'
        shutil.copy(npz_path(w, sid), npz_path(w, new))
        shutil.copy(os.path.join(w, 'done', sid + '.json'), os.path.join(w, 'done', new + '.json'))
        rewrite(w, new, lambda d, meta: meta.update(id=new))

        def f(man):
            s = [x for x in man['shards'] if x['id'] == sid][0]
            s2 = dict(s)
            s2['id'] = new
            man['shards'].append(s2)
        edit_manifest(w, f)
        return all_but(ls, js=(level_of(sid),))    # overlapping columns: the level is left out

    def c_extra(w, ls):
        sid = pick(w)
        new = 'L151_B00'
        shutil.copy(npz_path(w, sid), npz_path(w, new))
        shutil.copy(os.path.join(w, 'done', sid + '.json'), os.path.join(w, 'done', new + '.json'))
        rewrite(w, new, lambda d, meta: meta.update(id=new, j=151, t='0.51'))

        def f(man):
            man['levels'].append(dict(j=151, k=816, t='0.51', t_prev=man['levels'][-1]['t'], selected=True))
            s = dict([x for x in man['shards'] if x['id'] == sid][0])
            s.update(id=new, j=151, t='0.51')
            man['shards'].append(s)
        edit_manifest(w, f)
        return all_but(ls)                         # the level beyond G1 is left out

    def c_relabel(w, ls):
        with open(os.path.join(w, 'manifest.json')) as f:
            sid = json.load(f)['shards'][0]['id']
        v = shard_val(w, sid)
        t_last = repr(g1_grid()[-1] / TUNIT)
        assert level_of(sid) != len(g1_grid())

        def f(man):
            for s in man['shards']:
                if s['id'] == sid:
                    s['t'] = t_last
        edit_manifest(w, f)
        rewrite(w, sid, lambda d, meta: meta.update(t=t_last))
        return all_but(ls, shard=(level_of(sid), v))

    def c_zero(w, ls):
        sid = pick(w)
        v = shard_val(w, sid)

        def f(d, meta):
            L = d['Lpos'].copy()
            L[int(np.argmin(L))] = 0.0
            AGG = d['col_agg'].copy()
            off = np.r_[0, np.cumsum(AGG[:, AG['subpos']].astype(np.int64))]
            for qc in range(AGG.shape[0]):
                y = 0.0
                for x in L[off[qc]:off[qc + 1]].tolist():
                    y = _dn_add(y, x)
                AGG[qc, AG['ver_dn']] = y
            vs = 0.0
            for x in L.tolist():
                vs = _dn_add(vs, x)
            d['Lpos'] = L
            d['col_agg'] = AGG
            d['vsum'] = np.array([vs])
            meta['vsum'] = repr(vs)
        rewrite(w, sid, f)
        return all_but(ls, shard=(level_of(sid), v))

    def c_byte(w, ls):
        sid = pick(w)
        v = shard_val(w, sid)
        with open(npz_path(w, sid), 'r+b') as f:
            f.seek(200)
            b = f.read(1)
            f.seek(200)
            f.write(bytes([b[0] ^ 4]))
        return all_but(ls, shard=(level_of(sid), v))

    # task H1: completeness of a level (audit v3 F2 second half, audit v4 item 2) and the manifest cell counts (S10)
    def two_shard_level(w):
        """the first selected level with at least two shards, and its shards in column order"""
        with open(os.path.join(w, 'manifest.json')) as f:
            man = json.load(f)
        by = {}
        for x in man['shards']:
            by.setdefault(x['j'], []).append(x)
        for j in sorted(by):
            if len(by[j]) >= 2:
                return j, sorted(by[j], key=lambda x: x['col_lo'])
        raise RuntimeError('no level with two shards')

    def c_last_shard(w, ls):
        j, shs = two_shard_level(w)
        last = shs[-1]['id']
        edit_manifest(w, lambda man: man.update(shards=[x for x in man['shards'] if x['id'] != last]))
        return all_but(ls, js=(j,))                # the level is left out (its files stay on disk)

    def c_no_shard(w, ls):
        j = sorted(ls)[2]
        edit_manifest(w, lambda man: man.update(shards=[x for x in man['shards'] if x['j'] != j]))
        return all_but(ls, js=(j,))

    def c_man_ncells(w, ls):
        sid = pick(w)

        def f(man):
            for x in man['shards']:
                if x['id'] == sid:
                    x['n_cells'] += 1              # the column counts stay: n_cells differs from their sum
        edit_manifest(w, f)
        return all_but(ls, js=(level_of(sid),))

    def c_npz_ncells(w, ls):
        sid = pick(w)
        v = shard_val(w, sid)

        def f(d, meta):
            c = meta['counts']
            m = np.unpackbits(d['mask'])[:c['n_sub']]
            c['n_cells'] += 1
            c['n_sub'] += 4
            d['mask'] = np.packbits(np.concatenate([m, np.zeros(4, np.uint8)]))
        rewrite(w, sid, f)                         # per-column counts unchanged: only n_cells against the manifest
        return all_but(ls, shard=(level_of(sid), v))

    def c_level_ncells(w, ls):
        j = sorted(ls)[3]

        def f(man):
            man['levels'][j - 1]['n_cells'] += 1
        edit_manifest(w, f)
        return all_but(ls, js=(j,))

    def c_level_ncols(w, ls):
        j = sorted(ls)[4]

        def f(man):
            man['levels'][j - 1]['n_cols'] += 1    # as if the shards of the last column were not planned
        edit_manifest(w, f)
        return all_but(ls, js=(j,))

    def c_old_manifest(w, ls):
        j = sorted(ls)[5]

        def f(man):
            del man['levels'][j - 1]['n_cols']
            del man['levels'][j - 1]['n_cells']
        edit_manifest(w, f)
        return all_but(ls, js=(j,))

    def cli(w, *args):
        p = subprocess.run([sys.executable, script, '--work', w] + list(args), capture_output=True, text=True,
                           timeout=1800)
        out = p.stdout.splitlines()
        return p.returncode, any(x.startswith('FINAL') for x in out), any(x.startswith('PARTIAL') for x in out)

    fcases = [
        ('F1: t_prev = 0 for the levels 101 to 150 (audit v3 input, 150 levels, seed 78)', c_tprev, 150, 78),
        ('F1: a selected level t moved off the G1 grid (40 levels)', c_t_off, 40, None),
        ('F1: a level t lowered by 1e-6 relative and the next t_prev with it, a consistent chain off G1 (150 levels)',
         c_chain, 150, None),
        ('F1, F3 (S13): driver shard sum one step above the exact sum, hash updated (150 levels)', c_vsum_above, 150,
         None),
        ('F1, F3 (S08): a shard listed twice under two ids, overlapping columns (150 levels)', c_dup, 150, None),
        ('F1: an extra level 151 (t = 0.51) beyond G1 with one shard (40 levels)', c_extra, 40, None),
        ('F2: shard L001_B00 relabelled with t = 0.5 in the manifest and the npz, hash updated (audit v3 input, 150 '
         'levels, seed 77)', c_relabel, 150, 77),
        ('F1, F3 (S07): smallest stored value set to 0, driver sums recomputed, hash updated (40 levels)', c_zero, 40,
         None),
        ('F1: one byte of an npz changed (40 levels)', c_byte, 40, None),
        ('H1: the last shard of a level removed from the manifest, its files kept (40 levels)', c_last_shard, 40, None),
        ('H1: every shard of a selected level removed from the manifest (40 levels)', c_no_shard, 40, None),
        ('H1: manifest n_cells of a shard one above the sum of its column counts (40 levels)', c_man_ncells, 40, None),
        ('H1 (S10): npz n_cells one above the manifest, n_sub and the mask padded with it, per-column counts '
         'unchanged, hash updated (40 levels)', c_npz_ncells, 40, None),
        ('H1: level n_cells in the manifest one above the sum over its shards (40 levels)', c_level_ncells, 40, None),
        ('H1: level n_cols in the manifest one above the end of its last shard (40 levels)', c_level_ncols, 40, None),
        ('H1: a level without n_cols and n_cells (manifest written before task H1) (40 levels)', c_old_manifest, 40,
         None),
    ]
    for name, fn, nsel, seed in fcases:
        ls = {}
        w, tot = fresh('fcase', nsel, ls, seed)
        exp = fn(w, ls)
        ts, tp = [], []
        rs = S.summarize(w, out=ts.append)
        rp = S.summarize(w, partial=True, out=tp.append)
        fin_s = any(x.startswith('FINAL') or x.startswith('PARTIAL') for x in ts)     # strict: no value at all
        fin_p = any(x.startswith('FINAL') for x in tp)
        par_p = any(x.startswith('PARTIAL') for x in tp)
        pv = rp.get('partial_value')
        rc_s, cfin_s, cpar_s = cli(w)
        rc_p, cfin_p, cpar_p = cli(w, '--partial')
        ok_s = rs['errors'] > 0 and rs['final'] is None and not fin_s and rc_s == 1 and not cfin_s and not cpar_s
        ok_p = (rp['errors'] > 0 and rp['final'] is None and not fin_p and par_p and pv is not None and
                pv == round_down(exp) and pv <= round_down(tot) and rc_p == 1 and not cfin_p and cpar_p)
        if not (ok_s and ok_p):
            fails += 1
        print('[%s] %s\n       strict: errors %d, value %r, FINAL or PARTIAL line %s, exit code %d; --partial: errors %d, '
              'final %r, FINAL line %s, PARTIAL value %r, expected %r (levels and shards without errors; complete '
              'clean total %r), exit code %d, FINAL line on the command line %s' % (
                  'ok' if ok_s and ok_p else 'FAIL', name, rs['errors'], rs['final'], fin_s, rc_s, rp['errors'],
                  rp['final'], fin_p, pv, round_down(exp), round_down(tot), rc_p, cfin_p))
    # clean directories keep exit code 0: complete (FINAL), and one shard absent (PARTIAL with --partial only)
    w, tot = fresh('cli_clean', 150)
    rc1, f1, _ = cli(w)
    rc2, f2, _ = cli(w, '--partial')
    w, tot = fresh('cli_partial', 40)
    os.remove(os.path.join(w, 'done', sorted(os.listdir(os.path.join(w, 'done')))[0]))
    rc3, f3, p3 = cli(w, '--partial')
    rc4, f4, _ = cli(w)
    ok = rc1 == 0 and f1 and rc2 == 0 and f2 and rc3 == 0 and p3 and not f3 and rc4 == 1 and not f4
    if not ok:
        fails += 1
    print('[%s] command line on clean directories: complete, strict exit %d FINAL %s; complete, --partial exit %d '
          'FINAL %s; one shard absent, --partial exit %d PARTIAL %s FINAL %s; one shard absent, strict exit %d FINAL '
          '%s' % ('ok' if ok else 'FAIL', rc1, f1, rc2, f2, rc3, p3, f3, rc4, f4))
    return fails


class Tee:
    def __init__(self, path):
        self.f = open(path, 'w')

    def __call__(self, s):
        print(s, flush=True)
        self.f.write(s + '\n')
        self.f.flush()


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--work')
    ap.add_argument('--partial', action='store_true')
    ap.add_argument('--lines', nargs='*')
    ap.add_argument('--band', nargs=2, type=float)
    ap.add_argument('--classes', action='store_true')
    ap.add_argument('--log')
    ap.add_argument('--selftest')
    ap.add_argument('--against')
    a = ap.parse_args()
    if a.selftest:
        sys.exit(1 if selftest(a.selftest, a.against) else 0)
    out = Tee(a.log) if a.log else print
    r = summarize(a.work, a.partial, a.lines, a.band, a.classes, out)
    # any error gives exit code 1, also with --partial (task F, F1)
    sys.exit(0 if r['errors'] == 0 else 1)


if __name__ == '__main__':
    main()
