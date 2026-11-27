"""
Reviewer's mutation tests.  Each mutant is a copy of orig_copy with one change in verified_deg.py (in the folder
mut/<name>).  For each mutant the script runs a battery of tests and records which tests detect the change.

Usage: python3 rev_mutate.py <first> <last>      (indices into the list MUT; 'list' prints the list)
The mutant 'none' (no change) gives the reference digest and must pass every test.
"""
import sys, os, shutil, subprocess, re, time, json
HERE = os.path.dirname(os.path.abspath(__file__))
ORIG = os.path.join(HERE, 'orig_copy')
PY = '/opt/anaconda3/bin/python3'

# (name, old text, new text, occurrence index (0-based) among the matches of old text, description)
MUT = [
 ('none', None, None, 0, 'no change'),
 ('all_flipped', 'BIG = 1e300                      # stands', 'up, dn = dn, up\nBIG = 1e300                      # stands', 0,
  'every rounding step of verified_deg.py reversed (up and dn exchanged in this file)'),
 ('atan_lo_final_up', '    r = dn(z * b)\n    if not (r > 0.0):', '    r = up(z * b)\n    if not (r > 0.0):', 0, 'atan_lo: last product rounded upward'),
 ('atan_lo_halving_up', '        z = dn(z / d)                                # lower bound', '        z = up(z / d)                                # lower bound', 0, 'atan_lo: halved argument rounded upward'),
 ('atan_lo_one_term_less', '    b = up(1.0 / 15.0)                                  # upper bound of b7\n    b = dn(dn(1.0 / 13.0) - up(whi * b))                # lower bound of b6',
  '    b = dn(1.0 / 13.0)', 0, 'atan_lo: series cut after the positive term z^13/13 (an upper bound of the series)'),
 ('atan_hi_final_dn', '    r = up(z * b)\n    for _ in range(k):\n        r = r * 2.0\n    return r if r < HALF_PI_HI', '    r = dn(z * b)\n    for _ in range(k):\n        r = r * 2.0\n    return r if r < HALF_PI_HI', 0, 'atan_hi: last product rounded downward'),
 ('acos_lo_args_swapped', '    num = dn(1.0 - v)\n    den = up(1.0 + v)\n    q = dn(num / den)', '    num = up(1.0 - v)\n    den = dn(1.0 + v)\n    q = up(num / den)', 0, 'acos_lo: quotient rounded upward'),
 ('acos_hi_sqrt_dn', '    z = up(math.sqrt(q))\n    r = 2.0 * atan_hi(z)', '    z = dn(math.sqrt(q))\n    r = 2.0 * atan_hi(z)', 0, 'acos_hi: square root rounded downward'),
 ('gamma_no_tail', '        shi = up(shi + up(2.0 * thi))                    # the term n and all later terms', '        shi = shi', 0, 'gamma_seq_both: remainder of the erf series omitted'),
 ('gamma_erfc_bounds_swapped', '        clo = dn(1.0 - fhi)', '        clo = dn(1.0 - flo)', 0, 'gamma_seq_both: lower bound of erfc from the lower bound of erf'),
 ('gamma_large_z_erfc_zero', '        clo = 0.0\n        chi = ehi', '        clo = 0.0\n        chi = 0.0', 0, 'gamma_seq_both: upper bound 0 for erfc when z > 36'),
 ('g_no_argument_slope', '        first_lo = dn(ta[M] - up(w1 * DMAX[M]))', '        first_lo = ta[M]', 0, 'g_bounds: no correction for the rounded argument z (lower bound)'),
 ('g_no_U_slope', '        ghi[M] = up(up(d_hi * phi) + slope)', '        ghi[M] = up(d_hi * phi)', 0, 'g_bounds: upper bound without the term 12 (Uhi - Ulo)'),
 ('g_complete_wrong_end', '        plo = pow_m72_lo(Uhi)\n        phi = pow_m72_hi(Ulo)', '        plo = pow_m72_lo(Ulo)\n        phi = pow_m72_hi(Uhi)', 0, 'g_bounds, c = 0: powers taken at the wrong ends of [Ulo, Uhi]'),
 ('pw_no_half', '    v = 0.5 * dn(a * a)\n    return v if v > 0.0 else 0.0', '    v = dn(a * a)\n    return v if v > 0.0 else 0.0', 0, 'phi_lo: factor 1/2! of a squared atom omitted'),
 ('even_terms_upper', '            pos = dn(pos + phi_lo(alo, k1, k2, k3, glo))', '            pos = up(pos + phi_hi(ahi, k1, k2, k3, ghi))', 0, 'cell_event: even terms from upper bounds'),
 ('odd_terms_lower', '            neg = up(neg + phi_hi(ahi, k1, k2, k3, ghi))', '            neg = dn(neg + phi_lo(alo, k1, k2, k3, glo))', 0, 'cell_event: odd terms from lower bounds'),
 ('final_diff_up', '    v = dn(pos - neg)\n    return v if v > 0.0 else 0.0', '    v = up(pos - neg)\n    return v if v > 0.0 else 0.0', 0, 'cell_event: last difference rounded upward (one step)'),
 ('upper_disk_in_B0_kept', '            if d >= 4:\n                return 0.0\n            pres[d] = 0', '            pres[d] = 0', 0, 'cell_event: an upper disk inside B(o,1) is treated as absent instead of giving 0'),
 ('exposed_angle_swapped', '        m_lo = dn(TWO_PI_LO - cov_hi)', '        m_lo = dn(TWO_PI_LO - cov_lo)', 0, 'union_of: lower bound of the exposed angle from the lower bound of the covered angle'),
 ('chord_bounds_swapped', '                fmlo = fd[i, k, m, 0]; fmhi = fd[i, k, m, 1]; fplo = fd[i, k, m, 2]; fphi = fd[i, k, m, 3]',
  '                fmlo = fd[i, k, m, 1]; fmhi = fd[i, k, m, 0]; fplo = fd[i, k, m, 3]; fphi = fd[i, k, m, 2]', 0, 'union_of: lower and upper bounds of f at the chord ends exchanged'),
 ('chord_lo_nonstrict', '                if fmlo > 0.0 and fplo > 0.0:\n                    pass\n                elif fmlo <= 0.0 and fplo <= 0.0:', '                if fmlo >= 0.0 and fplo >= 0.0:\n                    pass\n                elif fmlo < 0.0 and fplo < 0.0:', 0, 'union_of: lower chord length with the non-strict inequality'),
 ('half_angle_wrong_end', '    pd[i, k, 1] = acos_lo(chi)\n    pd[i, k, 2] = acos_hi(clo)', '    pd[i, k, 1] = acos_lo(clo)\n    pd[i, k, 2] = acos_hi(chi)', 0, 'pair_data: half-angles of circle i from the wrong ends of the cosine interval'),
 ('containment_without_distance', '    if rk >= up(ri + dhi):\n        cont[i, k] = 1\n        return True', '    if rk >= up(ri + dlo * 0.5):\n        cont[i, k] = 1\n        return True', 0, 'pair_data: containment test with half the distance'),
 ('chord_half_length_up', '    elllo = dn(math.sqrt(l2lo)) if l2lo > 0.0 else 0.0', '    elllo = up(math.sqrt(l2hi)) if l2hi > 0.0 else 0.0', 0, 'pair_data: lower bound of the half chord replaced by the upper bound'),
 ('rho_sup_minus', '            cb[0, j] = up(sg[0, j + 1, 1] + dl[j])', '            cb[0, j] = up(sg[0, j + 1, 1] - dl[j])', 0, 'cell_bounds: upper bound of |xi_j| with -delta'),
 ('lower_radius_no_margin', '            rl[j] = up(ss + dj)', '            rl[j] = ss', 0, 'level_radii: lower radius without +delta'),
 ('upper_radius_plus_margin', '        ru[j] = dn(dn(dn(1.0 + dn(cb[2, j] / kappa)) - two_z) - dj)', '        ru[j] = dn(dn(dn(1.0 + dn(cb[2, j] / kappa)) - two_z) + dj)', 0, 'level_radii: upper radius with +delta'),
 ('lower_count_from_upper_bounds', '            if cb[1, j] <= rl[j]:\n                nl += 1\n            for i in range(3):\n                if i != j and cb[3 + i, j] <= rl[j]:',
  '            if cb[0, j] <= rl[j]:\n                nl += 1\n            for i in range(3):\n                if i != j and cb[6 + i, j] <= rl[j]:', 0, 'level_radii: count limit kl from upper bounds of the distances'),
 ('upper_count_from_lower_bounds', '        if cb[0, j] <= ru[j]:\n            nu += 1\n        for i in range(3):\n            if i != j and cb[6 + i, j] <= ru[j]:',
  '        if cb[1, j] <= ru[j]:\n            nu += 1\n        for i in range(3):\n            if i != j and cb[3 + i, j] <= ru[j]:', 0, 'level_radii: count limit ku from lower bounds of the distances'),
 ('gradient_no_sqrt2_term', '    sq2 = 2.0 * SQRT2_HALF_HI\n', '    sq2 = 0.0\n', 0, 'beta_gradient_bound: G without the term sqrt(2)(...)'),
 ('level_lower_edge', '            st = level_radii(kappa, z1, 0.0, delta, cb, rl, ru, kl, ku)', '            st = level_radii(kappa, z0, 0.0, delta, cb, rl, ru, kl, ku)', 0, 'pair_cell_value, c = 0: radii at the lower edge of the level cell'),
 ('shift_from_upper_edge', '                tsh = up(-c / dn(kappa * Dlo))', '                tsh = up(-c / dn(kappa * Dup))', 0, 'pair_cell_value, c < 0: shift from the upper edge of the size bin'),
 ('bins_overlap', '                    v = cell_event(sx, sy, sg, rl, ru, kl, ku, 1, Dlo, Dup, work)', '                    v = cell_event(sx, sy, sg, rl, ru, kl, ku, 1, Dlo, BIG, work)', 0, 'pair_cell_value, c < 0: every bin extends to infinity (overlapping bins)'),
 ('level_width_up', '        wz = dn(z1 - z0)', '        wz = up(z1 - z0)', 0, 'pair_cell_value: width of the level cell rounded upward (one step)'),
 ('sym_always_4', '            sym = 4.0 if ib > ia else 2.0', '            sym = 4.0', 0, 'M_lower: factor 4 also for ib = ia'),
 ('second_square_all', '        for ib in range(ia, nc):', '        for ib in range(0, nc):', 0, 'M_lower: second square over all squares (pairs counted twice)'),
 ('weights_near_corner', '            if up(up(xf * xf) + up(y1 * y1)) <= 1.0:\n                w = h * h ', '            if dn(dn(xn * xn) + dn(y0 * y0)) <= 1.0:\n                w = h * h ', 0, 'disk_cells: full weight when the nearest corner lies in the disk'),
 ('subsquare_near_corner', '                        v1 = y0 + (b + 1) * hs', '                        v1 = y0 + b * hs', 0, 'disk_cells: subsquares tested at their lower edge'),
 ('prefactor_double', '    return dn(dn(0.5 * dn(PI_LO * kappa)) * s)', '    return dn(dn(PI_LO * kappa) * s)', 0, 'M_lower: factor pi kappa instead of pi kappa / 2'),
 ('prefactor_pi_hi', '    return dn(dn(0.5 * dn(PI_LO * kappa)) * s)', '    return up(up(0.5 * up(PI_HI * kappa)) * s)', 0, 'M_lower: last factor rounded upward (few steps)'),
 ('inner_piece_outward', '                cnt_i = inner_piece(up(phhi - alo), dn(phlo + alo), ps, pe, cnt_i)', '                cnt_i = inner_piece(dn(phlo - ahi_arr[b]), up(phhi + ahi_arr[b]), ps, pe, cnt_i)', 0, 'placeholder'),
]
MUT = [m for m in MUT if m[0] != 'inner_piece_outward']


def run(cmd, cwd, timeout=900):
    env = dict(os.environ)
    env['NUMBA_NUM_THREADS'] = '2'
    env.pop('NUMBA_CACHE_DIR', None)
    p = subprocess.run(['nice', '-n', '15'] + cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout + p.stderr


def battery(name, d):
    res = {}
    # author's regression digest (deletes the compile cache of the mutant folder first, then compiles)
    rc, out = run([PY, 'regress_deg.py'], d)
    m = re.search(r'digest (\w+)', out)
    res['regress_digest'] = m.group(1) if m else 'ERROR rc=%d %s' % (rc, out[-300:])
    rc, out = run([PY, os.path.join(HERE, 'rev_elem.py'), d, '8000', '771'], HERE)
    m = re.search(r'TOTAL VIOLATIONS (\d+)', out)
    res['rev_elem'] = int(m.group(1)) if m else 'ERROR ' + out[-300:]
    res['rev_elem_groups'] = [l.split('arguments')[0].strip() for l in out.splitlines() if 'violations' in l and not re.search(r'violations 0\b', l)]
    rc, out = run([PY, os.path.join(HERE, 'rev_union.py'), d, '400', '5150'], HERE)
    m = re.search(r'TOTAL VIOLATIONS (\d+)', out)
    res['rev_union'] = int(m.group(1)) if m else 'ERROR ' + out[-300:]
    for tag in 'AB':
        rc, out = run([PY, os.path.join(HERE, 'rev_cells.py'), 'cmp', d, tag], HERE)
        m = re.search(r'TOTAL VIOLATIONS (\d+)', out)
        res['rev_cells_' + tag] = int(m.group(1)) if m else 'ERROR ' + out[-300:]
        rc, out = run([PY, os.path.join(HERE, 'rev_incl.py'), d, tag, '3000', '99'], HERE)
        m = re.search(r'below the level: (\d+)', out)
        res['rev_incl_' + tag] = int(m.group(1)) if m else 'ERROR ' + out[-300:]
    en = []
    for args in (['0.5', '0', '3', '0.02', '0.3', '0'], ['0.54', '-0.08', '2', '0.02', '0.3', '0.04']):
        rc, out = run([PY, os.path.join(HERE, 'rev_enum.py'), d] + args, HERE)
        m1 = re.search(r'M_lower - enumerated sum, relative: (\S+)', out)
        m2 = re.search(r'M_lower minus this sum, relative: (\S+)', out)
        m3 = re.search(r'identical lists and weights: (\w+)', out)
        if not (m1 and m2 and m3):
            en.append('ERROR ' + out[-300:])
        else:
            en.append((float(m1.group(1)), float(m2.group(1)), m3.group(1)))
    res['rev_enum'] = en
    # author's tests
    rc, out = run([PY, 'test_elementary.py', '3000', '11'], d)
    res['author_test_elementary'] = 'PASS' if 'RESULT: PASS' in out else ('FAIL' if 'RESULT: FAIL' in out else 'ERROR ' + out[-200:])
    rc, out = run([PY, 'test_cells_mp.py', '60', '5'], d)
    res['author_test_cells_mp'] = 'PASS' if 'RESULT: PASS' in out else ('FAIL' if 'RESULT: FAIL' in out else 'ERROR ' + out[-200:])
    rc, out = run([PY, 'test_cell_domination.py', '150', '20', '9'], d)
    res['author_test_cell_domination'] = 'PASS' if 'RESULT: PASS' in out else ('FAIL' if 'RESULT: FAIL' in out else 'ERROR ' + out[-200:])
    return res


if __name__ == '__main__':
    if sys.argv[1] == 'list':
        for i, m in enumerate(MUT):
            print(i, m[0], '-', m[4])
        sys.exit(0)
    src = open(os.path.join(ORIG, 'verified_deg.py')).read()
    for i in range(int(sys.argv[1]), min(int(sys.argv[2]) + 1, len(MUT))):
        name, old, new, occ, desc = MUT[i]
        d = os.path.join(HERE, 'mut', name)
        if os.path.exists(d):
            shutil.rmtree(d)
        shutil.copytree(ORIG, d, ignore=shutil.ignore_patterns('__pycache__', 'logs'))
        os.makedirs(os.path.join(d, 'logs'))
        if old is not None:
            cnt = src.count(old)
            if cnt != 1:
                print('MUTANT %s: the text occurs %d times, skipped' % (name, cnt), flush=True)
                continue
            open(os.path.join(d, 'verified_deg.py'), 'w').write(src.replace(old, new))
        t0 = time.time()
        res = battery(name, d)
        res['name'] = name; res['desc'] = desc; res['seconds'] = round(time.time() - t0)
        with open(os.path.join(HERE, 'mutation_results.jsonl'), 'a') as f:
            f.write(json.dumps(res) + '\n')
        print(json.dumps(res), flush=True)
        shutil.rmtree(os.path.join(d, '__pycache__'), ignore_errors=True)
        shutil.rmtree(os.path.join(d, 'cert_copy', '__pycache__'), ignore_errors=True)
