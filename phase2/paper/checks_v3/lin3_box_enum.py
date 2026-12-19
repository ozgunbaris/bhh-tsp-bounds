#!/usr/bin/env python3
"""Finding 7 of paper/review_proof_note_v2.md: enumerate the table boxes of the audited gap run and count the boxes on
which vp_tables.lin3 gives a nonpositive lower bound of r2 = r3 - s.

Condition (derived in paper/proof_note_lower_06690_v3.md, Section 6.2a, from vp_tables.py of the run):
  lin3(0.0, 1.0, -1.0, r3a, r3b, sa, sb) returns lo = dn(dn(0.0 + r3a) - sb); dn always steps one double down, so
  lo <= 0 exactly when sb >= nextafter(r3a, -inf).  gbox calls lin3 with (r3a, sb) = (r3lo, shi) and at the points
  (x3, xs) with x3 >= r3lo and xs <= shi.  far_tables and bonus_tables accept a box only if dn(r3lo - shi) > 0, that
  is shi < r3lo.  Hence a nonpositive r2 lower bound occurs in some gbox call of a box exactly when the box is accepted
  and shi == nextafter(r3lo, -inf) (integer distance 1 between the bit patterns of r3lo and shi).

The script
  1. extracts the source archive (src.b64) from the job file, checks its sha256 against the job file and the run log,
     checks every file hash of the job header and of the run log 'source' lines, and compares them with the files of
     P2 (information only);
  2. imports vp_run.py from the extracted archive and repeats, for each of the 150 levels of G1 and each column, the
     steps of vp_run.run_shard that produce the table boxes (VC.column_edges, VC.column_cells, hulls_column,
     table_boxes) with the run's parameters (kind aligned, NDIV 100, RMAX 2.3, HPHI 0.01);
  3. per level counts cells, table boxes with BOK = 1, boxes refused by the validity test of far_tables (the run log
     prints both counts per level as 'boxes N (invalid M)'), boxes with shi == nextafter(r3lo, -inf), boxes where the
     literal lin3 expression is <= 0, and the smallest bit distance r3lo - shi over the accepted boxes;
  4. compares cells, boxes and invalid boxes with the run log, level by level, and writes a JSON result.

Usage (from any directory; Mac: nice -n 15, at most 2 worker processes):
  nice -n 15 python3 -I lin3_box_enum.py --p2 P2 --src DIR_EMPTY_OR_ABSENT --workers 2 --out lin3_box_enum_result.json
"""
import argparse
import base64
import hashlib
import io
import json
import multiprocessing as mp
import os
import re
import sys
import tarfile
import time

JOB_REL = 'gap2/overlap/code/jobs/bhh_gap2_ovl_full_named_gap2full_serverA.nomad'
LOG_REL = 'gap2/cluster/results/bhh-gap2-full_e166a7b9_stdout.txt'
JOB_SHA_EXPECTED = ('a71bea9a2f88499aae0235b411ed3e0d80ff657ec056b769d805d2e9064c187d',  # submitted job file
                    'c7cfe454cf621be114dfe13bfb392fc2e4ab752b96b7d3a8235676d84a5e39b5')  # release copy: host name and rules path replaced by placeholders
NEAR_DIST = 2 ** 44          # bit distance below which a row is recomputed from all its cells (mode rows)


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha256_file(p):
    with open(p, 'rb') as f:
        return sha256_bytes(f.read())


def extract_archive(job_path, dest):
    text = open(job_path).read()
    expected = re.search(r'EXPECTED = "([0-9a-f]{64})"', text).group(1)
    header = re.findall(r'^#   (\S+) ([0-9a-f]{64}) (\d+) bytes$', text, re.M)
    i = text.index('destination = "local/src.b64"')
    j = text.index('<<EOF\n', i) + len('<<EOF\n')
    k = text.index('\nEOF', j)
    raw = base64.b64decode(text[j:k])
    digest = sha256_bytes(raw)
    if digest != expected:
        raise SystemExit('archive sha256 %s differs from the job file %s' % (digest, expected))
    if os.path.exists(dest) and os.listdir(dest):
        raise SystemExit('extraction directory %s is not empty' % dest)
    os.makedirs(dest, exist_ok=True)
    with tarfile.open(fileobj=io.BytesIO(raw), mode='r:gz') as tar:
        tar.extractall(dest, filter='data')
    files = []
    for rel, h, size in header:
        p = os.path.join(dest, rel)
        b = open(p, 'rb').read()
        ok = sha256_bytes(b) == h and len(b) == int(size)
        files.append(dict(file=rel, sha256=h, bytes=int(size), archive_ok=ok))
        if not ok:
            raise SystemExit('file %s of the archive does not match the job header' % rel)
    return digest, files


def check_log(log_path, digest, files):
    lines = open(log_path).read().splitlines()
    k0 = [q for q, ln in enumerate(lines) if ln.startswith('=== command: vp_sum.py --work ')]
    if len(k0) != 1:
        raise SystemExit('run log: expected one vp_sum.py --work command')
    adig = [ln.split()[-1] for ln in lines if ln.startswith('source archive sha256 ')]
    src = {}
    for ln in lines:
        m = re.match(r'^source (\S+) ([0-9a-f]{64}) (\d+) bytes$', ln)
        if m:
            src[m.group(1)] = m.group(2)
    if adig != [digest]:
        raise SystemExit('run log archive hash %r differs from %s' % (adig, digest))
    for f in files:
        if src.get(f['file']) != f['sha256']:
            raise SystemExit('run log hash of %s differs' % f['file'])
        f['runlog_ok'] = True
    # per-level counts printed by vp_sum.py
    lev = {}
    cur = None
    for ln in lines[k0[0]:]:
        if ln.startswith('=== exit code'):
            break
        m = re.match(r'^\s+(\d+) (\S+)\s+(\S+)\s+(\d+)/(\d+)\s+(\d+)\s', ln)
        if m and cur is None or (m and int(m.group(1)) == (cur or 0) + 1):
            cur = int(m.group(1))
            lev[cur] = dict(t=m.group(2), cells=int(m.group(6)))
            continue
        m2 = re.search(r'boxes (\d+) \(invalid (\d+)\); rows with differing hulls (\d+); computed cells (\d+)', ln)
        if m2 and cur is not None and 'boxes' not in lev[cur]:
            lev[cur]['boxes'] = int(m2.group(1))
            lev[cur]['invalid'] = int(m2.group(2))
            lev[cur]['hulldiff'] = int(m2.group(3))
    return lev


def compare_p2(p2, files):
    for f in files:
        p = os.path.join(p2, f['file'])
        f['p2_equal'] = os.path.exists(p) and sha256_file(p) == f['sha256']


# ------------------------------------------------------------------------------------------- worker
_R = None


def _init(src):
    global _R
    os.environ['NUMBA_NUM_THREADS'] = '1'
    vp = os.path.join(src, 'gap2', 'verified_proto')
    os.environ['NUMBA_CACHE_DIR'] = os.path.join(vp, 'numba_cache')
    sys.dont_write_bytecode = True
    if vp not in sys.path:
        sys.path.insert(0, vp)
    import vp_run as R  # noqa: E402  (the archived driver)
    _R = R


def _box_stats(res, BOX, BOK, i, cnt, thr, best):
    import numpy as np
    r3lo = BOX[:, 0].copy()
    r3hi = BOX[:, 1].copy()
    slo = BOX[:, 2].copy()
    shi = BOX[:, 3].copy()
    bok = BOK == 1
    with np.errstate(invalid='ignore', over='ignore'):
        acc = bok & (r3lo > 0.0) & (r3hi > r3lo) & (slo >= 0.0) & (shi > slo) & \
            (np.nextafter(r3lo - shi, -np.inf) > 0.0)
        # the literal expression of lin3(0.0, 1.0, -1.0, r3lo, r3hi, slo, shi), lower end
        lin3lo = np.nextafter(np.nextafter(0.0 + r3lo, -np.inf) - shi, -np.inf)
    res['boxes_bok'] += int(bok.sum())
    res['invalid'] += int((bok & ~acc).sum())
    res['accepted'] += int(acc.sum())
    res['hazard_eq'] += int((acc & (shi == np.nextafter(r3lo, -np.inf))).sum())
    res['hazard_lin3'] += int((acc & (lin3lo <= 0.0)).sum())
    near = np.zeros(bok.shape[0], bool)
    if acc.any():
        d = np.full(bok.shape[0], np.iinfo(np.int64).max, np.int64)
        d[acc] = r3lo[acc].view(np.int64) - shi[acc].view(np.int64)
        for x in thr:
            cnt[str(x)] += int((d[acc] <= x).sum())
        q = int(np.argmin(d))
        if best[0] is None or int(d[q]) < best[0]:
            best[0] = int(d[q])
            best[1] = dict(column=i, box=q, row=q // 4, k=q % 4, r3lo=repr(float(r3lo[q])), r3hi=repr(float(r3hi[q])),
                           slo=repr(float(slo[q])), shi=repr(float(shi[q])),
                           r3lo_minus_shi=repr(float(r3lo[q] - shi[q])))
        near = acc & (d <= NEAR_DIST)
    # boxes near the hazard: accepted with a small bit distance, or refused by the validity test
    return near | (bok & ~acc)


def level_job(arg):
    """mode 'full': hulls of all cells (as vp_run.run_shard).  mode 'rows': the hull of the first cell of each row
    (all cells of a row whose first cell fails its hull check), which gives the same table boxes whenever every
    cell of a row has the same hull, as the run log states for every level ('rows with differing hulls 0'); the
    rows of boxes near the hazard (refused, or accepted with bit distance <= NEAR_DIST) are then recomputed from
    all their cells and compared."""
    import numpy as np
    j, t, mode = arg
    R = _R
    VC = R.VC
    t0 = time.time()
    E = np.empty((400, 2))
    FS = np.zeros(400, np.int64)
    ne = VC.column_edges(t, R.NDIV, R.RMAX, E, FS)
    PS = np.empty((R.COL_CAP, R.NP))
    res = dict(j=j, t=repr(t), mode=mode, ncols=int(ne - 1), cells=0, rows=0, boxes_bok=0, invalid=0, accepted=0,
               hazard_eq=0, hazard_lin3=0, hulldiff=(0 if mode == 'full' else None), hull_cells=0,
               near_rows=0, near_cells=0, near_mismatch=0, min_dist=None, min_box=None, dist_le=dict())
    thr = [1, 2, 4, 16, 2 ** 10, 2 ** 20, 2 ** 30, 2 ** 40]
    cnt = {str(x): 0 for x in thr}
    best = [None, None]
    for i in range(ne - 1):
        n = VC.column_cells(t, E, FS, i, R.NDIV, R.HPHI, PS)
        if n < 0:
            raise RuntimeError('column capacity exceeded: t %r column %d' % (t, i))
        nrow = int(PS[n - 1, VC.P_ROW]) + 1 if n > 0 else 0
        res['cells'] += int(n)
        res['rows'] += nrow
        if nrow == 0:
            continue
        P = PS[:n]
        if mode == 'full':
            sel = np.arange(n)
        else:
            rows = P[:, VC.P_ROW].astype(np.int64)
            _, first = np.unique(rows, return_index=True)
            sel = np.sort(first)
        Q = np.ascontiguousarray(P[sel])
        m = Q.shape[0]
        HB = np.empty((m, 5, 6))
        OKH = np.zeros(m, np.int64)
        R.hulls_column(Q, m, HB, OKH)
        if mode != 'full' and np.any(OKH == 0):
            badrows = set(int(r) for r in Q[OKH == 0, VC.P_ROW])
            rows = P[:, VC.P_ROW].astype(np.int64)
            extra = np.nonzero(np.isin(rows, list(badrows)))[0]
            sel = np.unique(np.concatenate([sel, extra]))
            Q = np.ascontiguousarray(P[sel])
            m = Q.shape[0]
            HB = np.empty((m, 5, 6))
            OKH = np.zeros(m, np.int64)
            R.hulls_column(Q, m, HB, OKH)
        res['hull_cells'] += int(m)
        BOX = np.empty((4 * nrow, 4))
        BOK = np.zeros(4 * nrow, np.int64)
        nd = R.table_boxes(Q, m, HB, OKH, nrow, BOX, BOK)
        if mode == 'full':
            res['hulldiff'] += int(nd)
        near = _box_stats(res, BOX, BOK, i, cnt, thr, best)
        if mode != 'full' and near.any():
            nrows_near = sorted(set(int(b) // 4 for b in np.nonzero(near)[0]))
            rows = P[:, VC.P_ROW].astype(np.int64)
            idx = np.nonzero(np.isin(rows, nrows_near))[0]
            Q2 = np.ascontiguousarray(P[idx])
            m2 = Q2.shape[0]
            HB2 = np.empty((m2, 5, 6))
            OKH2 = np.zeros(m2, np.int64)
            R.hulls_column(Q2, m2, HB2, OKH2)
            BOX2 = np.empty((4 * nrow, 4))
            BOK2 = np.zeros(4 * nrow, np.int64)
            nd2 = R.table_boxes(Q2, m2, HB2, OKH2, nrow, BOX2, BOK2)
            res['near_rows'] += len(nrows_near)
            res['near_cells'] += int(m2)
            bad = int(nd2)
            for r in nrows_near:
                for k in range(4):
                    b = 4 * r + k
                    if BOK2[b] != BOK[b] or (BOK[b] == 1 and not np.array_equal(BOX2[b], BOX[b])):
                        bad += 1
            res['near_mismatch'] += bad
    res['min_dist'] = best[0]
    res['min_box'] = best[1]
    res['dist_le'] = cnt
    res['seconds'] = time.time() - t0
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--p2', required=True)
    ap.add_argument('--src', required=True, help='empty or absent directory for the extracted archive')
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--levels', help='comma-separated level indices j (default: all 150)')
    ap.add_argument('--mode', default='rows', choices=['rows', 'full'])
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    job = os.path.join(a.p2, JOB_REL)
    log = os.path.join(a.p2, LOG_REL)
    tstart = time.time()
    jsha = sha256_file(job)
    if jsha not in JOB_SHA_EXPECTED:
        raise SystemExit('job file sha256 %s differs from %s' % (jsha, JOB_SHA_EXPECTED))
    digest, files = extract_archive(job, a.src)
    loglev = check_log(log, digest, files)
    compare_p2(a.p2, files)
    print('job file sha256 %s; archive sha256 %s (%d files, job header and run log agree; P2 copies equal: %d of %d)'
          % (jsha, digest, len(files), sum(f['p2_equal'] for f in files), len(files)), flush=True)
    _init(a.src)
    levels = [(j, t) for j, _, t in _R.g1_levels()]
    if a.levels:
        sel = set(int(x) for x in a.levels.split(','))
        levels = [x for x in levels if x[0] in sel]
    print('levels %d, workers %d, run parameters: kind aligned, NDIV %r, RMAX %r, HPHI %r' % (
        len(levels), a.workers, _R.NDIV, _R.RMAX, _R.HPHI), flush=True)
    # largest levels first
    order = [(j, t, a.mode) for j, t in sorted(levels, key=lambda x: x[0])]
    out = []
    if a.workers > 1:
        ctx = mp.get_context('spawn')
        with ctx.Pool(a.workers, initializer=_init, initargs=(a.src,)) as pool:
            for r in pool.imap_unordered(level_job, order):
                out.append(r)
                print('level %3d t %-8s cells %8d boxes %6d invalid %3d accepted %6d hazard %d min distance %s (%.0f s)'
                      % (r['j'], r['t'], r['cells'], r['boxes_bok'], r['invalid'], r['accepted'], r['hazard_eq'],
                         r['min_dist'], r['seconds']), flush=True)
    else:
        for x in order:
            r = level_job(x)
            out.append(r)
            print('level %3d t %-8s cells %8d boxes %6d invalid %3d accepted %6d hazard %d min distance %s (%.0f s)'
                  % (r['j'], r['t'], r['cells'], r['boxes_bok'], r['invalid'], r['accepted'], r['hazard_eq'],
                     r['min_dist'], r['seconds']), flush=True)
    out.sort(key=lambda r: r['j'])
    mism = []
    for r in out:
        L = loglev.get(r['j'])
        # mode rows needs 'rows with differing hulls 0' in the log; mode full compares its own count
        hd_ok = (L is not None) and (L['hulldiff'] == 0 if r['hulldiff'] is None else L['hulldiff'] == r['hulldiff'])
        if L is None or L['t'] != r['t'] or L['cells'] != r['cells'] or L['boxes'] != r['boxes_bok'] or \
                L['invalid'] != r['invalid'] or not hd_ok or r['near_mismatch'] != 0:
            mism.append(dict(j=r['j'], log=L, here=dict(t=r['t'], cells=r['cells'], boxes=r['boxes_bok'],
                                                        invalid=r['invalid'], hulldiff=r['hulldiff'])))
    tot = {k: sum(r[k] for r in out) for k in ('cells', 'rows', 'boxes_bok', 'invalid', 'accepted', 'hazard_eq',
                                               'hazard_lin3', 'hull_cells', 'near_rows', 'near_cells',
                                               'near_mismatch')}
    tot['hulldiff'] = None if any(r['hulldiff'] is None for r in out) else sum(r['hulldiff'] for r in out)
    tot['log_hulldiff'] = sum(loglev[r['j']]['hulldiff'] for r in out if r['j'] in loglev)
    tot['table_boxes'] = 4 * tot['rows']
    md = [r for r in out if r['min_dist'] is not None]
    rmin = min(md, key=lambda r: r['min_dist']) if md else None
    distle = {k: sum(r['dist_le'][k] for r in out) for k in out[0]['dist_le']} if out else {}
    result = dict(script=os.path.abspath(__file__), script_sha256=sha256_file(os.path.abspath(__file__)),
                  job_file=JOB_REL, job_sha256=jsha, archive_sha256=digest, files=files, run_log=LOG_REL,
                  run_log_sha256=sha256_file(log), python=sys.version.split()[0],
                  numpy=__import__('numpy').__version__, numba=__import__('numba').__version__,
                  params=dict(kind='aligned', ndiv=_R.NDIV, rmax=_R.RMAX, hphi=_R.HPHI, levels=len(out), mode=a.mode,
                              near_dist=NEAR_DIST),
                  totals=tot, min_dist=(rmin['min_dist'] if rmin else None),
                  min_box=(dict(j=rmin['j'], t=rmin['t'], **rmin['min_box']) if rmin else None),
                  accepted_with_dist_le=distle, log_mismatches=mism, levels=out,
                  wall_seconds=time.time() - tstart,
                  cpu_seconds=sum(r['seconds'] for r in out))
    with open(a.out, 'w') as f:
        json.dump(result, f, indent=1)
    print('totals: %s' % json.dumps(tot))
    print('smallest bit distance r3lo - shi over accepted boxes: %s at %s' % (result['min_dist'],
                                                                             json.dumps(result['min_box'])))
    print('accepted boxes with bit distance <= x: %s' % json.dumps(distle))
    print('levels whose cells, boxes or invalid boxes differ from the run log, or with differing hull rows, or with '
          'a near-hazard row whose recomputation from all its cells differs: %d' % len(mism))
    print('HAZARD COUNT (accepted boxes with shi == nextafter(r3lo, -inf)): %d; literal lin3 lower end <= 0: %d'
          % (tot['hazard_eq'], tot['hazard_lin3']))
    return 0 if not mism else 1


if __name__ == '__main__':
    sys.exit(main())
