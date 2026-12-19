"""Driver of the additive overlap correction (DESIGN_OVERLAP.md Theorem O9, Section 7.2) on top of an audited vp_run
work directory.  The audited code and its results are only read.

Bound (Theorem O9): (1/2)E°[A(o)] >= sum_j w_j sum_{k selected at t_j} [L_k(t_j) + Delta_k],
  Delta_k = dn((1/2) dn(Corr-_k D-(C_k))) >= 0,  Corr-_k = min over the correction boxes that meet the hull of C_k of
  the table entry Corr-(Z; t_j) (0 if a box is missing, invalid or outside the r3 range of the variant),
  D-(C_k) <= int_{C_k} rho (ovl_dlow.d_lower_cell).
The selected sub-cells are those whose bit is set in the audited shard mask (L_k > 0); ovl_sum.py adds the Delta_k of
this run to the audited exact sum.

Correction grid per audited shard (level j, band b): r3 groups of GROUP consecutive columns of the band (the column
edges of vp_cells.column_edges, so r3* is an edge), each widened by 4 doubles on both sides; s ranges
[k hs - OVERLAP, (k+1) hs + OVERLAP] and phi bins of vp_tables.phi_bin_edges(nphi) widened by OVERLAP = 2^-30 (box_grid),
so that consecutive ranges overlap.  A sub-cell takes, in each coordinate, the smallest run of consecutive ranges whose
union contains its outward-rounded hull (closed ranges, exact double comparisons, s_lo clamped at 0, phi clamped to
[0, PI_HI]), and Corr-_k is the minimum of the table over the product of the three runs; a hull that is not covered
gets 0.  Only boxes that some selected sub-cell needs are computed (ovl_verified.corr_boxes).  Groups outside
[r3min, r3max] get no table and no enumeration: Delta = 0 there.

Files of a correction work directory OW:
  OW/manifest.json             parameters, audited work directory, audited manifest sha256, code hashes, shard list
  OW/shards/<id>.npz           Delta (one double per selected sub-cell, in the audited mask order), the table (boxes,
                               values, info), a spot-check sample (every SAMPLE-th selected sub-cell: hull, D-, box
                               index ranges, argmin box), metadata
  OW/done/<id>.json            sha256 of the npz, audited npz sha256, counts, sums, times
  OW/logs/<id>.log             log
  stdout line: OVL <id> j= t= band= nsel= npos= nbox= boxinv= uncov= dzero= dsum=<repr> sha256= audited_sha256=

usage (from gap2/overlap/code, every run under nice -n 15, at most 2 threads on the Mac):
  python3 ovl_run.py plan  --audited W --work OW [--variant A|B|C|D|S] [--levels t1,t2] [--bands b1,b2]
  python3 ovl_run.py shard ID --work OW
  python3 ovl_run.py run   --work OW --workers N [--max M]
  python3 ovl_run.py status --work OW
"""
import argparse
import hashlib
import json
import math
import os
import socket
import subprocess
import sys
import time

import ovl_env  # noqa: F401
import numpy as np
from numba import njit

import ovl_verified as OV  # noqa: E402
import ovl_dlow as ODL  # noqa: E402
import vp_cells as VC  # noqa: E402
import vp_tables as VT  # noqa: E402
from vp_interval import dn  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
FORMAT = 1
SAMPLE = 997
OVERLAP = 2.0 ** -30       # overlap of consecutive s ranges and phi bins of the correction grid
COL_CAP = 60000
OWN_FILES = ['ovl_env.py', 'ovl_verified.py', 'ovl_dlow.py', 'ovl_run.py']
VP_FILES = ['vp_interval.py', 'vp_poisson.py', 'vp_geom_lens.py', 'vp_geom_tri.py', 'vp_main.py', 'vp_tables.py',
            'vp_cells.py']
# variants (DESIGN_OVERLAP.md Section 6.2): group = columns per r3 group (2 -> h = 0.02), hs = s step, nphi bins,
# nth pieces per turn, ucut, r3 range
VARIANTS = {
    'A': dict(group=2, hs=0.02, nphi=32, nth=32, nsub=8, msec=64, nsplit=4, ucut=0.2, ustep=0.01, r3min=0.6,
              r3max=1.6),
    'B': dict(group=2, hs=0.02, nphi=32, nth=48, nsub=8, msec=64, nsplit=4, ucut=0.3, ustep=0.01, r3min=0.0,
              r3max=2.3),
    'C': dict(group=1, hs=0.01, nphi=64, nth=48, nsub=8, msec=64, nsplit=4, ucut=0.2, ustep=0.01, r3min=0.6,
              r3max=1.6),
    'D': dict(group=1, hs=0.01, nphi=64, nth=48, nsub=8, msec=64, nsplit=4, ucut=0.3, ustep=0.01, r3min=0.0,
              r3max=2.3),
    # S: slice prototype of the task (variant B grid, pieces of pi/24, u < 0.3)
    'S': dict(group=2, hs=0.02, nphi=32, nth=48, nsub=8, msec=64, nsplit=4, ucut=0.3, ustep=0.01, r3min=0.0,
              r3max=2.3),
}


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for blk in iter(lambda: f.read(1 << 20), b''):
            h.update(blk)
    return h.hexdigest()


def code_hashes():
    d = {f: sha256_file(os.path.join(HERE, f)) for f in OWN_FILES}
    for f in VP_FILES:
        d['vp/' + f] = sha256_file(os.path.join(ovl_env.VP_DIR, f))
    d['cert/verified.py'] = sha256_file(os.path.join(ovl_env.CERT_DIR, 'verified.py'))
    return d


def uptime():
    try:
        return subprocess.run(['uptime'], capture_output=True, text=True).stdout.strip()
    except OSError:
        return '?'


def chicago_now():
    return time.strftime('%Y-%m-%d %H:%M:%S', time.gmtime(time.time() - 6 * 3600)) + ' CST'


# ================================================================================================ kernels
@njit(cache=True)
def hulls_column(PS, n, HB, OKH):
    hb = np.empty((5, 6))
    for c in range(n):
        ok = VC.subcell_hulls(PS[c], hb)
        OKH[c] = 1 if ok else 0
        for k in range(5):
            for j in range(6):
                HB[c, k, j] = hb[k, j] if ok else 0.0


@njit(cache=True)
def _cover(R, lo, hi):
    """smallest run k0..k1 of the closed intervals R (n, 2) (increasing, consecutive ones overlapping) whose union
    contains [lo, hi]: k0 = the last interval starting at or below lo, k1 = the first one from k0 on that ends at or
    above hi; (-1, -1) if there is none or a consecutive pair does not overlap"""
    n = R.shape[0]
    k0 = -1
    for k in range(n):
        if R[k, 0] <= lo:
            k0 = k
    if k0 < 0 or R[k0, 1] < lo:
        return -1, -1
    k1 = -1
    for k in range(k0, n):
        if R[k, 1] >= hi:
            k1 = k
            break
    if k1 < 0:
        return -1, -1
    for k in range(k0, k1):
        if not (R[k, 1] >= R[k + 1, 0]):
            return -1, -1
    return k0, k1


@njit(cache=True)
def sub_ranges(hb, col_group, GR, SR, PR, out):
    """index ranges (g0, g1, j0, j1, b0, b1) of correction boxes whose union contains the hull hb (6,) of a sub-cell
    of a column in group col_group: GR (ng, 2) group r3 ranges, SR (ns, 2) s ranges, PR (np, 2) phi ranges, each a
    run of closed intervals in which consecutive ones overlap; in each coordinate the smallest covering run
    (_cover).  Returns False if the hull is not covered (then Corr- = 0)."""
    g0, g1 = _cover(GR, hb[0], hb[1])
    if g0 < 0 or g0 < col_group - 1 or g1 > col_group + 1:
        return False
    slo = hb[2] if hb[2] > 0.0 else 0.0
    if not (slo <= hb[3]):
        return False
    j0, j1 = _cover(SR, slo, hb[3])
    if j0 < 0:
        return False
    phl = hb[4] if hb[4] > 0.0 else 0.0
    phh = hb[5]
    np_ = PR.shape[0]
    if phh > PR[np_ - 1, 1]:
        phh = PR[np_ - 1, 1]          # every configuration has phi <= pi <= PI_HI (vp_run.gather_z clamps the same)
    if not (phl <= phh):
        return False
    b0, b1 = _cover(PR, phl, phh)
    if b0 < 0:
        return False
    out[0] = g0
    out[1] = g1
    out[2] = j0
    out[3] = j1
    out[4] = b0
    out[5] = b1
    return True


@njit(cache=True)
def column_pass(P, n, msel, g, g_in, GR, SR, PR, RNG, OK, DLV, HBS, start):
    """hulls, D- and box ranges of the selected sub-cells of one column: P (n, NP) the cells with at least one
    selected sub-cell, msel (n, 4) their mask rows; writes rows start, start + 1, ... of RNG (., 6), OK, DLV in the
    order (cell, sub-cell), the hull of every SAMPLE-th row into HBS[row // SAMPLE], and returns the next free row"""
    hb = np.empty((5, 6))
    DL = np.empty(4)
    out = np.empty(6, np.int64)
    q = start
    for c in range(n):
        okh = VC.subcell_hulls(P[c], hb)
        if g_in[g] == 1 and okh:
            ODL.d_lower_cell(P[c], DL)
        else:
            for k in range(4):
                DL[k] = 0.0
        for k in range(4):
            if not msel[c, k]:
                continue
            if q % SAMPLE == 0:
                for j in range(6):
                    HBS[q // SAMPLE, j] = hb[1 + k, j] if okh else 0.0
            DLV[q] = DL[k]
            ok = okh and g_in[g] == 1 and DL[k] > 0.0
            if ok:
                ok = sub_ranges(hb[1 + k], g, GR, SR, PR, out)
                if ok and not (g_in[out[0]] == 1 and g_in[out[1]] == 1):
                    ok = False
            OK[q] = ok
            for j in range(6):
                RNG[q, j] = out[j] if ok else -1
            q += 1
    return q


@njit(cache=True)
def mark_need(OK, RNG, need):
    for k in range(OK.shape[0]):
        if OK[k]:
            for g in range(RNG[k, 0], RNG[k, 1] + 1):
                for j in range(RNG[k, 2], RNG[k, 3] + 1):
                    for p in range(RNG[k, 4], RNG[k, 5] + 1):
                        need[g, j, p] = True


@njit(cache=True)
def corr_min(OK, RNG, TAB, CORR, ARG3):
    """Corr-_k = min of TAB over the index ranges of each covered sub-cell (0 if not covered); ARG3 the (g, j, p) of
    the minimum (-1 if none)"""
    for k in range(OK.shape[0]):
        CORR[k] = 0.0
        ARG3[k, 0] = -1
        ARG3[k, 1] = -1
        ARG3[k, 2] = -1
        if not OK[k]:
            continue
        m = np.inf
        for g in range(RNG[k, 0], RNG[k, 1] + 1):
            for j in range(RNG[k, 2], RNG[k, 3] + 1):
                for p in range(RNG[k, 4], RNG[k, 5] + 1):
                    v = TAB[g, j, p]
                    if v < m:
                        m = v
                        ARG3[k, 0] = g
                        ARG3[k, 1] = j
                        ARG3[k, 2] = p
        if m > 0.0 and m < np.inf:
            CORR[k] = m
        else:
            ARG3[k, 0] = -1


@njit(cache=True)
def dn_sum(x):
    s = 0.0
    for i in range(x.shape[0]):
        s = dn(s + x[i])
    return s


@njit(cache=True)
def delta_values(OK, CORR, DLv, Delta):
    """Delta_k = dn((1/2) dn(Corr-_k D-_k)) for the covered sub-cells with Corr-_k > 0 (else 0)"""
    for k in range(OK.shape[0]):
        Delta[k] = 0.0
        if OK[k] and CORR[k] > 0.0 and DLv[k] > 0.0:
            v = dn(0.5 * dn(CORR[k] * DLv[k]))
            if v > 0.0 and np.isfinite(v):
                Delta[k] = v


# ================================================================================================ plan
def load_json(p):
    with open(p) as f:
        return json.load(f)


def box_grid(hs, ns, nphi):
    """s ranges [max(0, k hs - OVERLAP), (k + 1) hs + OVERLAP] (k = 0 .. ns-1) and phi ranges
    [max(0, e_b - OVERLAP), min(PI_HI, e_(b+1) + OVERLAP)] of vp_tables.phi_bin_edges(nphi); consecutive ranges overlap,
    so that a hull whose outward rounding reaches an edge by a few doubles is covered by one range (_cover)"""
    e = np.array([k * hs for k in range(ns + 1)])
    SR = np.empty((ns, 2))
    for k in range(ns):
        SR[k, 0] = max(0.0, e[k] - OVERLAP)
        SR[k, 1] = e[k + 1] + OVERLAP
    pe = VT.phi_bin_edges(nphi)
    PR = np.empty((nphi, 2))
    for b in range(nphi):
        PR[b, 0] = max(0.0, pe[b] - OVERLAP)
        PR[b, 1] = min(float(pe[-1]), pe[b + 1] + OVERLAP)
    return SR, PR


def make_plan(audited, work, variant, levels_sel, bands_sel):
    for d in ('shards', 'done', 'logs'):
        os.makedirs(os.path.join(work, d), exist_ok=True)
    mpath = os.path.join(work, 'manifest.json')
    if os.path.exists(mpath):
        raise SystemExit('manifest exists: %s' % mpath)
    aman_path = os.path.join(audited, 'manifest.json')
    aman = load_json(aman_path)
    prm = dict(VARIANTS[variant])
    prm['variant'] = variant
    prm['format'] = FORMAT
    prm['sample'] = SAMPLE
    shards = []
    for sh in aman['shards']:
        t = float(sh['t'])
        if levels_sel is not None and not any(t == x for x in levels_sel):
            continue
        if bands_sel is not None and sh['band'] not in bands_sel:
            continue
        shards.append(dict(id=sh['id'], j=sh['j'], t=sh['t'], band=sh['band'], col_lo=sh['col_lo'],
                           col_hi=sh['col_hi'], n_cells=sh['n_cells'], col_cells=sh['col_cells'],
                           col_r3lo=sh['col_r3lo'], col_r3hi=sh['col_r3hi']))
    man = dict(created=chicago_now(), audited_work=os.path.relpath(os.path.abspath(audited), os.path.abspath(work)),
               audited_manifest_sha256=sha256_file(aman_path), audited_params=aman['params'], params=prm,
               code=code_hashes(), shards=shards)
    with open(mpath + '.tmp', 'w') as f:
        json.dump(man, f, indent=1)
    os.replace(mpath + '.tmp', mpath)
    print('manifest %s: variant %s, %d shards, %d cells' % (mpath, variant, len(shards),
                                                             sum(s['n_cells'] for s in shards)))


def check_code(man):
    cur = code_hashes()
    bad = [k for k in cur if man['code'].get(k) != cur[k]]
    if bad:
        raise SystemExit('code changed since the manifest was written: %s' % ', '.join(bad))


def shard_paths(work, sid):
    return (os.path.join(work, 'shards', sid + '.npz'), os.path.join(work, 'done', sid + '.json'),
            os.path.join(work, 'logs', sid + '.log'))


def done_valid(work, sid):
    npz, done, _ = shard_paths(work, sid)
    if not (os.path.exists(npz) and os.path.exists(done)):
        return False
    try:
        return load_json(done).get('sha256') == sha256_file(npz)
    except (OSError, ValueError):
        return False


# ================================================================================================ one shard
def run_shard(work, sid, verbose=True):
    man = load_json(os.path.join(work, 'manifest.json'))
    check_code(man)
    sh = [s for s in man['shards'] if s['id'] == sid]
    if len(sh) != 1:
        raise SystemExit('shard %s not in the manifest' % sid)
    sh = sh[0]
    prm = man['params']
    aprm = man['audited_params']
    awork = os.path.normpath(os.path.join(work, man['audited_work']))
    if sha256_file(os.path.join(awork, 'manifest.json')) != man['audited_manifest_sha256']:
        raise SystemExit('audited manifest changed')
    a_npz = os.path.join(awork, 'shards', sid + '.npz')
    a_done = os.path.join(awork, 'done', sid + '.json')
    a_hash = sha256_file(a_npz)
    if load_json(a_done).get('sha256') != a_hash:
        raise SystemExit('audited shard %s: npz hash differs from its done record' % sid)
    A = np.load(a_npz, allow_pickle=False)
    ameta = json.loads(str(A['meta']))
    if ameta['id'] != sid or ameta['t'] != sh['t'] or ameta['band'] != sh['band']:
        raise SystemExit('audited shard metadata differ')
    n_sub = ameta['counts']['n_sub']
    mask = np.unpackbits(A['mask'])[:n_sub].astype(bool)
    if int(mask.sum()) != A['Lpos'].size:
        raise SystemExit('audited mask popcount differs from the number of stored values')
    npz_path, done_path, log_path = shard_paths(work, sid)
    t = float(sh['t'])
    tw0 = time.time()
    up0 = uptime()
    logf = open(log_path, 'w')

    def log(s):
        logf.write(s + '\n')
        logf.flush()

    log('overlap shard %s, level j %d, t %s, band %d, columns %d..%d, variant %s, start %s, host %s, '
        'NUMBA_NUM_THREADS %s' % (sid, sh['j'], sh['t'], sh['band'], sh['col_lo'], sh['col_hi'] - 1,
                                  prm['variant'], chicago_now(), socket.gethostname(),
                                  os.environ.get('NUMBA_NUM_THREADS', '?')))
    log('uptime before: %s' % up0)
    ndiv = float(aprm['ndiv'])
    rmax = float(aprm['rmax'])
    hphi = float(aprm['hphi'])
    E = np.empty((400, 2))
    FS = np.zeros(400, np.int64)
    ne = VC.column_edges(t, ndiv, rmax, E, FS)
    cols = list(range(sh['col_lo'], sh['col_hi']))
    for q, i in enumerate(cols):
        if E[i, 0] != sh['col_r3lo'][q] or E[i + 1, 1] != sh['col_r3hi'][q]:
            raise RuntimeError('column edges differ from the audited manifest')
    # r3 groups
    grp = int(prm['group'])
    groups = [cols[k:k + grp] for k in range(0, len(cols), grp)]
    GR = np.empty((len(groups), 2))
    col_group = {}
    for g, cs in enumerate(groups):
        lo = float(E[cs[0], 0])
        hi = float(E[cs[-1] + 1, 1])
        for _ in range(4):
            lo = float(np.nextafter(lo, -np.inf))
            hi = float(np.nextafter(hi, np.inf))
        GR[g, 0] = lo
        GR[g, 1] = hi
        for i in cs:
            col_group[i] = g
    g_in = np.array([1 if (GR[g, 0] >= prm['r3min'] - 1e-9 and GR[g, 1] <= prm['r3max'] + 1e-9) else 0
                     for g in range(len(groups))], np.int64)
    hs = float(prm['hs'])
    ns = int(math.ceil(rmax / hs)) + 2
    SR, PR = box_grid(hs, ns, int(prm['nphi']))
    npb = PR.shape[0]
    # pass 1: hulls, D-, box ranges of the selected sub-cells (numba, arrays only)
    nsel = int(mask.sum())
    if nsel != A['Lpos'].size:
        raise RuntimeError('selected sub-cells %d differ from the audited values %d' % (nsel, A['Lpos'].size))
    RNG = np.full((nsel, 6), -1, np.int32)
    OK = np.zeros(nsel, np.bool_)
    DLv = np.zeros(nsel)
    HBs = np.zeros(((nsel + SAMPLE - 1) // SAMPLE, 6))
    PS = np.empty((COL_CAP, VC.NP))
    pos = 0
    q0 = 0
    tm = np.zeros(1)
    n_skipcol = 0
    for q, i in enumerate(cols):
        a0 = time.time()
        if g_in[col_group[i]] == 0:
            # column outside the r3 range of the variant: Delta = 0 for its selected sub-cells (no enumeration)
            n = int(sh['col_cells'][q])
            q0 += int(mask[pos:pos + 4 * n].sum())
            pos += 4 * n
            n_skipcol += 1
            continue
        n = VC.column_cells(t, E, FS, i, ndiv, hphi, PS)
        if n != sh['col_cells'][q]:
            raise RuntimeError('column %d: %d cells, manifest %d' % (i, n, sh['col_cells'][q]))
        m = mask[pos:pos + 4 * n].reshape(n, 4)
        pos += 4 * n
        sel_c = np.nonzero(m.any(axis=1))[0]
        if sel_c.size == 0:
            continue
        P = np.ascontiguousarray(PS[sel_c])
        msel = np.ascontiguousarray(m[sel_c])
        q0 = column_pass(P, sel_c.size, msel, col_group[i], g_in, GR, SR, PR, RNG, OK, DLv, HBs, q0)
        tm[0] += time.time() - a0
    if pos != n_sub or q0 != nsel:
        raise RuntimeError('cells of the band (%d sub-cells, %d selected) differ from the audited mask (%d, %d)' % (
            pos, q0, n_sub, nsel))
    # pass 2: the boxes needed
    need = np.zeros((len(groups), ns, npb), np.bool_)
    mark_need(OK, RNG, need)
    idx = np.argwhere(need)
    BOX = np.empty((idx.shape[0], 6))
    for b, (g, j, p) in enumerate(idx):
        BOX[b] = (GR[g, 0], GR[g, 1], SR[j, 0], SR[j, 1], PR[p, 0], PR[p, 1])
    a3 = time.time()
    ANG, CS = OV.sector_table(int(prm['msec']))
    ug = OV.default_ugrid_ovl(float(prm['ucut']), float(prm['ustep']))
    OUT = np.zeros((BOX.shape[0], OV.NI))
    if BOX.shape[0] > 0:
        OV.corr_boxes(t, BOX, ug, int(prm['nth']), int(prm['nsub']), int(prm['nsplit']), ANG, CS, OUT)
    t_tab = time.time() - a3
    val = OUT[:, OV.I_VAL].copy()
    bad = ~np.isfinite(val) | (val < 0.0) | (OUT[:, OV.I_FLAG] != 0.0)
    val[bad] = 0.0
    TAB = np.zeros((len(groups), ns, npb))
    for b, (g, j, p) in enumerate(idx):
        TAB[g, j, p] = val[b]
    # pass 3: Corr-_k and Delta_k
    Delta = np.zeros(nsel)
    CORR = np.zeros(nsel)
    ARG3 = np.full((nsel, 3), -1, np.int32)
    corr_min(OK, RNG, TAB, CORR, ARG3)
    flat_index = -np.ones(need.shape, np.int64)
    for b, (g, j, p) in enumerate(idx):
        flat_index[g, j, p] = b
    ARG = np.where(ARG3[:, 0] >= 0, flat_index[np.maximum(ARG3[:, 0], 0), np.maximum(ARG3[:, 1], 0),
                                              np.maximum(ARG3[:, 2], 0)], -1)
    delta_values(OK, CORR, DLv, Delta)
    dsum = float(dn_sum(Delta))
    samp = np.arange(0, nsel, SAMPLE)
    counts = dict(n_sel=int(nsel), n_pos=int((Delta > 0.0).sum()), n_box=int(BOX.shape[0]),
                  n_box_invalid=int(bad.sum()), n_uncovered=int((~OK).sum()), n_dzero=int((DLv <= 0.0).sum()),
                  n_col_outside=int(n_skipcol),
                  n_sample=int(samp.size))
    meta = dict(id=sid, j=sh['j'], t=sh['t'], band=sh['band'], params=prm, code=man['code'], counts=counts,
                dsum=repr(dsum), audited_sha256=a_hash, format=FORMAT)
    tmp = npz_path + '.tmp.npz'
    np.savez_compressed(tmp, meta=np.array(json.dumps(meta, sort_keys=True)), Delta=Delta, box=BOX, box_val=val,
                        box_info=OUT, group_r3=GR, s_ranges=SR, phi_ranges=PR, samp_idx=samp,
                        samp_hull=HBs, samp_d=DLv[samp], samp_rng=RNG[samp], samp_arg=ARG[samp],
                        samp_corr=CORR[samp], dsum=np.array([dsum]))
    os.replace(tmp, npz_path)
    hx = sha256_file(npz_path)
    tw = time.time() - tw0
    rec = dict(id=sid, j=sh['j'], t=sh['t'], band=sh['band'], sha256=hx, audited_sha256=a_hash, counts=counts,
               dsum=repr(dsum), wall_s=tw, t_cells_s=tm[0], t_tables_s=t_tab,
               host=socket.gethostname(), end=chicago_now(), uptime_before=up0, uptime_after=uptime(),
               numba_threads=os.environ.get('NUMBA_NUM_THREADS', '?'))
    with open(done_path + '.tmp', 'w') as f:
        json.dump(rec, f, indent=1)
    os.replace(done_path + '.tmp', done_path)
    line = ('OVL %s j=%d t=%s band=%d nsel=%d npos=%d nbox=%d boxinv=%d uncov=%d dzero=%d dsum=%r sha256=%s '
            'audited_sha256=%s' % (sid, sh['j'], sh['t'], sh['band'], nsel, counts['n_pos'], counts['n_box'],
                                   counts['n_box_invalid'], counts['n_uncovered'], counts['n_dzero'], dsum, hx,
                                   a_hash))
    log('times: hulls, D- and ranges %.1f s, tables %.1f s (%d boxes), wall %.1f s' % (
        tm[0], t_tab, BOX.shape[0], tw))
    log('uptime after: %s' % rec['uptime_after'])
    log(line)
    logf.close()
    if verbose:
        print(line, flush=True)
    return line


# ================================================================================================ runner
def _worker(arg):
    work, sid = arg
    try:
        return run_shard(work, sid, verbose=False)
    except Exception as e:  # noqa: BLE001
        return 'ERROR %s %r' % (sid, e)


def warmup():
    """compile every kernel of a shard once in this process, so that the workers load them from the cache"""
    t = 0.01
    E = np.empty((400, 2))
    FS = np.zeros(400, np.int64)
    VC.column_edges(t, 100.0, 2.3, E, FS)
    PS = np.empty((COL_CAP, VC.NP))
    n = VC.column_cells(t, E, FS, 105, 100.0, 0.01, PS)
    n = min(n, 3)
    P = np.ascontiguousarray(PS[:n])
    msel = np.ones((n, 4), np.bool_)
    GR = np.array([[E[104, 0], E[106, 1]]])
    SR, PR = box_grid(0.02, 119, 32)
    g_in = np.ones(1, np.int64)
    RNG = np.full((4 * n, 6), -1, np.int32)
    OK = np.zeros(4 * n, np.bool_)
    DLv = np.zeros(4 * n)
    HBs = np.zeros((1, 6))
    column_pass(P, n, msel, 0, g_in, GR, SR, PR, RNG, OK, DLv, HBs, 0)
    need = np.zeros((1, 119, 32), np.bool_)
    mark_need(OK, RNG, need)
    ANG, CS = OV.sector_table(64)
    OUT = np.zeros((1, OV.NI))
    OV.corr_boxes(t, np.array([[1.04, 1.06, 0.1, 0.12, 0.5, 0.6]]), np.array([0.0, 0.01]), 32, 8, 4, ANG, CS, OUT)
    TAB = np.zeros((1, 119, 32))
    CORR = np.zeros(4 * n)
    ARG3 = np.full((4 * n, 3), -1, np.int32)
    corr_min(OK, RNG, TAB, CORR, ARG3)
    Delta = np.zeros(4 * n)
    delta_values(OK, CORR, DLv, Delta)
    dn_sum(Delta)


def run_all(work, workers, maxn):
    import multiprocessing as mp
    man = load_json(os.path.join(work, 'manifest.json'))
    todo = [s for s in man['shards'] if not done_valid(work, s['id'])]
    todo.sort(key=lambda s: -s['n_cells'])
    if maxn is not None:
        todo = todo[:maxn]
    print('%d shards to run with %d workers' % (len(todo), workers), flush=True)
    os.environ['NUMBA_NUM_THREADS'] = '1'
    t0 = time.time()
    warmup()
    print('warmup (compilation into the numba cache) %.1f s' % (time.time() - t0), flush=True)
    ctx = mp.get_context('spawn')
    with ctx.Pool(workers) as pool:
        for line in pool.imap_unordered(_worker, [(work, s['id']) for s in todo]):
            print(line, flush=True)


def status(work):
    man = load_json(os.path.join(work, 'manifest.json'))
    n = len(man['shards'])
    d = sum(1 for s in man['shards'] if done_valid(work, s['id']))
    print('%d of %d shards done' % (d, n))


def parse_levels(s):
    return None if s is None else [float(x) for x in s.split(',')]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', choices=['plan', 'shard', 'run', 'status'])
    ap.add_argument('id', nargs='?')
    ap.add_argument('--audited')
    ap.add_argument('--work', required=True)
    ap.add_argument('--variant', default='A')
    ap.add_argument('--levels')
    ap.add_argument('--bands')
    ap.add_argument('--workers', type=int, default=1)
    ap.add_argument('--max', type=int)
    a = ap.parse_args()
    if a.mode == 'plan':
        bands = None if a.bands is None else [int(x) for x in a.bands.split(',')]
        make_plan(a.audited, a.work, a.variant, parse_levels(a.levels), bands)
    elif a.mode == 'shard':
        run_shard(a.work, a.id)
    elif a.mode == 'run':
        run_all(a.work, a.workers, a.max)
    else:
        status(a.work)


if __name__ == '__main__':
    main()
