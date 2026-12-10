#!/usr/bin/env python3
"""Shards of the checked lower bounds (BLUEPRINT.md Sections 2.2, 2.3 and 5.6; owned by WP-N10).

Usage, from the folder lean/ (every compile goes through scripts/check.sh):

  python3 -I scripts/gen_shards.py eval NAME [--budget SECONDS]
      evaluate the checker's own bounds of the pieces of instance NAME (row blocks of the J grid,
      single levels of the T grid) with `TSPCheck.J.rowsValFix64` and `TSPCheck.T.rangeValFix64`,
      native code through `--load-dynlib`, one short `scripts/check.sh --run` call per group of
      pieces; results are appended to WORK/NAME.eval.log, pieces already there are skipped, and no
      new call starts after SECONDS (default 1080).
  python3 -I scripts/gen_shards.py status NAME
      pieces done and missing, measured and estimated times, the bound B reached so far.
  python3 -I scripts/gen_shards.py write NAME
      group the evaluated pieces into shards and write one module per shard, each with one theorem
      `TSPCheck.J.rowsFix64 g i₀ i₁ ⟨m⟩ = true := by native_decide` or
      `TSPCheck.T.rangeFix64 g l₀ l₁ ⟨m⟩ = true := by native_decide` that imports only TSPCheck;
      write the generated Lean blocks (imports, cuts, bounds, the combination by
      `TSPConstant.eventually_lower_of_checks`, the `#guard_msgs` lines of the shard axioms) to
      WORK/NAME.blocks.json and a summary to WORK/NAME.summary.md.
  python3 -I scripts/gen_shards.py stub NAME
      write WORK/NAME_Stub.lean: the shard statements proved by `sorry`, the data block and the
      final theorem, to check in scratch (scripts/check.sh) that the combination elaborates
      before the shards are built.
  python3 -I scripts/gen_shards.py install NAME
      put the blocks of WORK/NAME.blocks.json between the markers `-- BEGIN gen_shards NAME <part>`
      and `-- END gen_shards NAME <part>` of the files that the instance names.

WORK is scratch/WP-N10 unless --work DIR is given.

Bounds. J (Proposition 5.3) is an upper bound: `rowsVal` adds the row bounds exactly (`addUp` of
`Fix 64` is exact), so the bound of a shard is the exact sum of the numerators of its row blocks
and the shard passes with equality. T (Proposition 6.7) is a lower bound: `rangeVal` multiplies the
exact sum of the level sums by `4πκ` rounded down once, so the sum of the numerators of single
levels, each rounded down separately, is at most the value of the range (floor(x) + floor(y) ≤
floor(x + y) for x, y ≥ 0), and the shard passes. Both bounds are therefore rounded outward. The
constant of the instance is checked in exact rationals before anything is written:
t ≤ 15/8 κ₀ + c₀ - (∑ J bounds + 10^-20)/2 + ∑ T bounds.
"""
import argparse
import json
import os
import re
import subprocess
import sys
import time
from fractions import Fraction as F

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TWO64 = 2 ** 64
KAPPA0 = F(607985949695017, 2 ** 50)
C0 = F(-5764607523034235, 2 ** 56)
HEADER = """/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
"""

# Instances. `lib` is the library of the shards (TSPShardsSmall: flat files
# TSPShardsSmall/Lower/<name>S<k>.lean; TSPShards: TSPShards/Lower/<name>/S<k>.lean). J: grid
# (M, K), pieces of `piece` rows, shards of `shard_rows` rows. T: grid (w1, ratio, zetaEnd,
# zetaSplit, hExpFine, hExpCoarse, d), levels `levels[0] ≤ l < levels[1]`, one piece per level,
# shards grouped greedily to at most `shard_ms` of measured evaluation time. `per_call`: pieces
# per scripts/check.sh call. `files`: the files whose marked parts `install` replaces.
INSTANCES = {
    'ci064': {
        'lib': 'TSPShardsSmall',
        'target': (64, 100),
        'theorem': 'TSPMain.expectedTourLength_ge_064',
        'about': 'the CI instance of milestone M1 (J 768 × 512 and grid T-a, BLUEPRINT.md '
                 'Section 7.2)',
        'J': {'grid': (768, 512), 'name': 'J768', 'piece': 96, 'shard_rows': 384,
              'per_call': 8},
        'T': {'grid': ('1/50', '21/20', '11/2', '10223/10000', 5, 4, '1/50'), 'name': 'Ta',
              'label': 'T-a', 'levels': (0, 58), 'shard_ms': 52000, 'per_call': 12},
        'files': {'imports': 'TSPMainSmall/Lower.lean', 'data': 'TSPMainSmall/Lower.lean',
                  'audit': 'TSPAudit/MainSmall.lean'},
        'audit_theorems': ['TSPMain.expectedTourLength_ge_064', 'TSPMain.lower_064'],
    },
    'm0652': {
        'lib': 'TSPShards',
        'target': (652, 1000),
        'theorem': 'TSPMain.expectedTourLength_ge_0652',
        'about': 'the instance 0.652 of milestone M1 (J 3,072 × 2,048 and grid T-b, '
                 'FEASIBILITY.md Section 1)',
        'J': {'grid': (3072, 2048), 'name': 'J3072', 'piece': 192, 'shard_rows': 768,
              'per_call': 1},
        'T': {'grid': ('1/200', '101/100', '11/2', '11/2', 6, 6, '1/50'), 'name': 'Tb',
              'label': 'T-b', 'levels': (0, 252), 'shard_ms': 230000, 'per_call': 2},
        'files': {'imports': 'TSPMain/Lower.lean', 'data': 'TSPMain/Lower.lean',
                  'audit': 'TSPMain/Audit.lean'},
        'audit_theorems': ['TSPMain.expectedTourLength_ge_0652', 'TSPMain.lower_0652'],
    },
}

EVAL_LEAN = HEADER + """import TSPCheck.Lower.J
import TSPCheck.Lower.T

/-!
# Evaluation of shard bounds

Written by `scripts/gen_shards.py` (WP-N10); run as `scripts/check.sh <dynlibs> --run FILE ARGS`.
`J M K i₀ i₁ ...` prints the bound `TSPCheck.J.rowsValFix64 ⟨M, K⟩ i₀ i₁` of Proposition 5.3 for
each pair of rows, `T w1 ratio zetaEnd zetaSplit hExpFine hExpCoarse d l₀ l₁ ...` the bound
`TSPCheck.T.rangeValFix64 g l₀ l₁` of Proposition 6.7 for each pair of levels, as numerators over
`2^64` with the flag and the time in milliseconds.
-/

open TSPCheck

/-- `a` or `a/b` as a rational number. -/
def parseRat (s : String) : Option Rat :=
  match s.splitOn "/" with
  | [a] => a.toInt?.map fun n => (n : Rat)
  | [a, b] => do
      let n ← a.toInt?
      let d ← b.toNat?
      if d = 0 then none else some (mkRat n d)
  | _ => none

/-- Pairs of natural numbers. -/
def parsePairs : List String → Option (List (Nat × Nat))
  | [] => some []
  | a :: b :: r => do
      let x ← a.toNat?
      let y ← b.toNat?
      let t ← parsePairs r
      pure ((x, y) :: t)
  | _ => none

def main (args : List String) : IO UInt32 := do
  match args with
  | "J" :: sM :: sK :: rest =>
      match sM.toNat?, sK.toNat?, parsePairs rest with
      | some M, some K, some ps =>
          for (i₀, i₁) in ps do
            let t₀ ← IO.monoMsNow
            let v := J.rowsValFix64 ⟨M, K⟩ i₀ i₁
            IO.print s!"J {M},{K} {i₀} {i₁} {v.1.m} {v.2}"
            let t₁ ← IO.monoMsNow
            IO.println s!" {t₁ - t₀}"
          return 0
      | _, _, _ => IO.eprintln "bad J arguments"; return 1
  | "T" :: w1 :: ratio :: zE :: zS :: hF :: hC :: d :: rest =>
      match parseRat w1, parseRat ratio, parseRat zE, parseRat zS, hF.toNat?, hC.toNat?,
        parseRat d, parsePairs rest with
      | some a, some b, some e, some s, some f, some c, some dd, some ps =>
          let g : TGrid := ⟨a, b, e, s, f, c, dd⟩
          for (l₀, l₁) in ps do
            let t₀ ← IO.monoMsNow
            let v := T.rangeValFix64 g l₀ l₁
            IO.print s!"T {w1},{ratio},{zE},{zS},{hF},{hC},{d} {l₀} {l₁} {v.1.m} {v.2}"
            let t₁ ← IO.monoMsNow
            IO.println s!" {t₁ - t₀}"
          return 0
      | _, _, _, _, _, _, _, _ => IO.eprintln "bad T arguments"; return 1
  | _ => IO.eprintln "usage: J M K i0 i1 ... | T w1 ratio zetaEnd zetaSplit hF hC d l0 l1 ..."
         return 1
"""

LINE_RE = re.compile(r'^(J|T) (\S+) (\d+) (\d+) (-?\d+) (true|false) (\d+)$')


def grid_key(term, grid):
    return ','.join(str(x) for x in grid)


def grid_lean(term, grid):
    if term == 'J':
        return '⟨%d, %d⟩' % grid
    w1, ratio, ze, zs, hf, hc, d = grid
    return '⟨%s, %s, %s, %s, %d, %d, %s⟩' % (w1, ratio, ze, zs, hf, hc, d)


def pieces(spec, term):
    t = spec[term]
    if term == 'J':
        M = t['grid'][0]
        assert M % t['piece'] == 0 and t['shard_rows'] % t['piece'] == 0
        return [(i, i + t['piece']) for i in range(0, M, t['piece'])]
    lo, hi = t['levels']
    return [(l, l + 1) for l in range(lo, hi)]


def work_dir(args):
    return os.path.join(ROOT, args.work)


def log_path(args, name):
    return os.path.join(work_dir(args), name + '.eval.log')


def read_log(args, name, spec):
    """{term: {(a, b): (m, ok, ms)}} for the grids of the instance."""
    keys = {term: grid_key(term, spec[term]['grid']) for term in ('J', 'T')}
    res = {'J': {}, 'T': {}}
    p = log_path(args, name)
    if not os.path.exists(p):
        return res
    for line in open(p, encoding='utf-8'):
        m = LINE_RE.match(line.strip())
        if not m or m.group(2) != keys[m.group(1)]:
            continue
        res[m.group(1)][(int(m.group(3)), int(m.group(4)))] = (
            int(m.group(5)), m.group(6) == 'true', int(m.group(7)))
    return res


def module_order(mods):
    """The TSPCheck modules that `mods` import, in dependency order."""
    order, seen = [], set()

    def imports(mod):
        path = os.path.join(ROOT, *mod.split('.')) + '.lean'
        out, in_block = [], False
        for line in open(path, encoding='utf-8'):
            s = line.strip()
            if in_block:
                in_block = '-/' not in s
                continue
            if s.startswith('/-') and not s.startswith('/-!') and not s.startswith('/--'):
                in_block = '-/' not in s[2:]
                continue
            if not s or s.startswith('--'):
                continue
            mm = re.match(r'^import\s+(\S+)$', s)
            if not mm:
                break
            out.append(mm.group(1))
        return out

    def visit(mod):
        if mod in seen:
            return
        seen.add(mod)
        for d in imports(mod):
            if d.startswith('TSPCheck.'):
                visit(d)
        order.append(mod)

    for m in mods:
        visit(m)
    return order


def dynlibs():
    libdir = os.path.join('.lake', 'build', 'lib', 'lean')
    out = []
    for mod in module_order(['TSPCheck.Lower.J', 'TSPCheck.Lower.T']):
        p = os.path.join(libdir, 'TSPConstant_' + mod.replace('.', '_') + '.dylib')
        if not os.path.exists(os.path.join(ROOT, p)):
            sys.exit('missing %s: build the module first (scripts/build.sh %s:dynlib)' % (p, mod))
        out.append('--load-dynlib=' + p)
    return out


def cmd_eval(args):
    spec = INSTANCES[args.name]
    os.makedirs(work_dir(args), exist_ok=True)
    evalf = os.path.join(args.work, 'Eval.lean')
    with open(os.path.join(ROOT, evalf), 'w', encoding='utf-8') as f:
        f.write(EVAL_LEAN)
    libs = dynlibs()
    start = time.time()
    done = read_log(args, args.name, spec)
    calls = 0
    for term in args.terms.split(','):
        t = spec[term]
        todo = [p for p in pieces(spec, term) if p not in done[term]]
        per = t['per_call']
        known = [v[2] for v in done[term].values()]
        est = (sum(known) / len(known) / 1000.0) if known else 30.0
        for i in range(0, len(todo), per):
            group = todo[i:i + per]
            if time.time() - start + est * len(group) > args.budget:
                print('budget reached; %d %s pieces left' % (len(todo) - i, term))
                return 0
            if term == 'J':
                targs = ['J', str(t['grid'][0]), str(t['grid'][1])]
            else:
                targs = ['T'] + [str(x) for x in t['grid']]
            for a, b in group:
                targs += [str(a), str(b)]
            cmd = ['./scripts/check.sh'] + libs + ['--run', evalf] + targs
            r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
            lines = [l for l in r.stdout.splitlines() if LINE_RE.match(l.strip())]
            with open(log_path(args, args.name), 'a', encoding='utf-8') as f:
                for l in lines:
                    f.write(l.strip() + '\n')
            calls += 1
            if r.returncode != 0 or len(lines) != len(group):
                print('call failed (exit %d):\n%s\n%s' % (r.returncode, r.stdout, r.stderr))
                return 1
            for l in lines:
                known.append(int(l.split()[-1]))
            est = sum(known) / len(known) / 1000.0
    print('all pieces evaluated (%d calls, %.0f s)' % (calls, time.time() - start))
    return 0


def shards_of(spec, term, done):
    """[(a, b, m, ms)] for the shards of one term; exits if a piece is missing or failed."""
    t = spec[term]
    ps = pieces(spec, term)
    missing = [p for p in ps if p not in done[term]]
    if missing:
        sys.exit('%s: %d pieces not evaluated, first %s' % (term, len(missing), missing[0]))
    bad = [p for p in ps if not done[term][p][1]]
    if bad:
        sys.exit('%s: flag false at %s' % (term, bad))
    out = []
    if term == 'J':
        size = t['shard_rows']
        for a in range(0, t['grid'][0], size):
            sel = [p for p in ps if a <= p[0] < a + size]
            out.append((a, a + size, sum(done['J'][p][0] for p in sel),
                        sum(done['J'][p][2] for p in sel)))
        return out
    cur, ms = [], 0
    for p in ps:
        v = done['T'][p]
        if cur and ms + v[2] > t['shard_ms']:
            out.append((cur[0][0], cur[-1][1], sum(done['T'][q][0] for q in cur), ms))
            cur, ms = [], 0
        cur.append(p)
        ms += v[2]
    out.append((cur[0][0], cur[-1][1], sum(done['T'][q][0] for q in cur), ms))
    return out


def bound_B(sj, st):
    jb = F(sum(s[2] for s in sj), TWO64)
    tb = F(sum(s[2] for s in st), TWO64)
    return F(15, 8) * KAPPA0 + C0 - (jb + F(1, 10 ** 20)) / 2 + tb, jb, tb


def cmd_status(args):
    spec = INSTANCES[args.name]
    done = read_log(args, args.name, spec)
    for term in ('J', 'T'):
        ps = pieces(spec, term)
        have = [p for p in ps if p in done[term]]
        ms = [done[term][p][2] for p in have]
        left = len(ps) - len(have)
        avg = sum(ms) / len(ms) if ms else 0
        print('%s %s: %d of %d pieces, %.0f s measured, about %.0f s left; flags false: %d' % (
            term, spec[term]['name'], len(have), len(ps), sum(ms) / 1000.0, left * avg / 1000.0,
            sum(1 for p in have if not done[term][p][1])))
    return 0


def fmt_num(fr, digits=12):
    return '%.*f' % (digits, fr.numerator / fr.denominator)


def shard_names(spec, term, k, n):
    t = spec[term]
    lib = spec['lib']
    w = len(str(n - 1))
    s = '%0*d' % (w, k)
    if lib == 'TSPShardsSmall':
        mod = 'TSPShardsSmall.Lower.%sS%s' % (t['name'], s)
    else:
        mod = 'TSPShards.Lower.%s.S%s' % (t['name'], s)
    thm = '%s.Lower.%s.s%s' % (lib, t['name'], s)
    return mod, thm


def name_key(n):
    """Lean's `Name.cmp` (by prefix first), the order of `#print axioms`."""
    return (len(n.split('.')), n.split('.'))


def wrap_info(text, width=100):
    words, lines, cur = [], [], ''
    for w in text.split(' '):
        if w == '-' and words:
            words[-1] += ' -'  # no line starts with '-', which Markdown would read as a list
        else:
            words.append(w)
    for w in words:
        if cur and len(cur) + 1 + len(w) > width:
            lines.append(cur)
            cur = w
        else:
            cur = (cur + ' ' + w) if cur else w
    lines.append(cur)
    return '\n'.join(lines)


def shard_module(spec, term, k, n, sh, tot_ms):
    t = spec[term]
    mod, thm = shard_names(spec, term, k, n)
    a, b, m, ms = sh
    g = grid_lean(term, t['grid'])
    if term == 'J':
        imp = 'TSPCheck.Lower.J'
        title = 'the J check on the grid %d × %d' % t['grid']
        what = ('rows `%d ≤ i < %d` of the J grid `%d × %d` (Proposition 5.3, `prop:Jcells`): '
                'their part of the cell sum is at most `%d / 2^64`' % (a, b, t['grid'][0],
                                                                      t['grid'][1], m))
        stmt = 'TSPCheck.J.rowsFix64 %s %d %d ⟨%d⟩ = true' % (g, a, b, m)
        how = ('The bound is the exact sum of the bounds `TSPCheck.J.rowsValFix64` of its row '
               'blocks')
    else:
        imp = 'TSPCheck.Lower.T'
        title = 'the T check on the grid %s' % t['label']
        what = ('levels `%d ≤ l < %d` of the grid %s (Proposition 6.7, `prop:Tcells`): their '
                'cells have the sum at least `%d / 2^64`' % (a, b, t['label'], m))
        stmt = 'TSPCheck.T.rangeFix64\n    %s %d %d\n    ⟨%d⟩ = true' % (g, a, b, m)
        how = ('The bound is the sum of the bounds `TSPCheck.T.rangeValFix64` of its single '
               'levels, each rounded down, so it is at most the value of the range')
    doc = ('# Shard %d of %d of %s\n\n'
           'Generated by `scripts/gen_shards.py` (WP-N10) for %s; do not edit. One '
           '`native_decide` of the monomorphic check over the %s, about %s. %s; their evaluation '
           'took %.1f s on one thread of the Mac (%.1f s for all %d shards of the term).' % (
               k, n, title, spec['about'], what, fmt_num(F(m, TWO64), 15), how,
               ms / 1000.0, tot_ms / 1000.0, n))
    body = '\n'.join(wrap_doc(doc))
    return mod, thm, (HEADER + 'import %s\n\n/-!\n%s\n-/\n\n' % (imp, body) +
                      '/-- Shard %d of %s: %s. -/\n' % (k, title, short_what(term, a, b)) +
                      'theorem %s :\n    %s := by\n  native_decide\n' % (thm, stmt))


def docstring(text, indent=''):
    """A Lean docstring `/-- text -/` wrapped at 100 characters."""
    lines = wrap_info('/-- ' + text + ' -/', 100 - len(indent)).split('\n')
    return '\n'.join(indent + l for l in lines)


def short_what(term, a, b):
    return ('rows %d to %d' % (a, b - 1)) if term == 'J' else ('levels %d to %d' % (a, b - 1))


def wrap_doc(text, width=100):
    out = []
    for para in text.split('\n'):
        if not para:
            out.append('')
            continue
        out.extend(wrap_info(para, width).split('\n'))
    return out


def lean_list(xs, indent='    ', width=100):
    items = [str(x) for x in xs]
    lines, cur = [], indent + '['
    for i, it in enumerate(items):
        piece = it + (', ' if i + 1 < len(items) else ']')
        if len(cur) + len(piece.rstrip()) > width:
            lines.append(cur.rstrip())
            cur = indent + ' '
        cur += piece
    lines.append(cur)
    return '\n'.join(lines)


def cmd_write(args):
    spec = INSTANCES[args.name]
    name = args.name
    done = read_log(args, name, spec)
    sh = {term: shards_of(spec, term, done) for term in ('J', 'T')}
    B, jb, tb = bound_B(sh['J'], sh['T'])
    tval = F(*spec['target'])
    if B < tval:
        sys.exit('B = %s is below the target %s' % (fmt_num(B), fmt_num(tval)))
    mods, thms, axioms = {}, {}, []
    for term in ('J', 'T'):
        n = len(sh[term])
        tot = sum(s[3] for s in sh[term])
        mods[term], thms[term] = [], []
        for k, s in enumerate(sh[term]):
            mod, thm, src = shard_module(spec, term, k, n, s, tot)
            path = os.path.join(ROOT, *mod.split('.')) + '.lean'
            os.makedirs(os.path.dirname(path), exist_ok=True)
            if not (os.path.exists(path) and open(path, encoding='utf-8').read() == src):
                with open(path, 'w', encoding='utf-8') as f:
                    f.write(src)
            mods[term].append(mod)
            thms[term].append(thm)
            axioms.append(thm + '._native.native_decide.ax_1_1')
    jt, tt = spec['J'], spec['T']
    KJ, KT = len(sh['J']), len(sh['T'])
    cutJ = [s[0] for s in sh['J']] + [sh['J'][-1][1]]
    cutT = [s[0] for s in sh['T']] + [sh['T'][-1][1]]
    bJ = [s[2] for s in sh['J']]
    bT = [s[2] for s in sh['T']]
    p = name
    gJ, gT = grid_lean('J', jt['grid']), grid_lean('T', tt['grid'])
    imports = '\n'.join('import ' + m for m in mods['J'] + mods['T'])

    def cases(term):
        return '\n'.join('  · exact %s' % th for th in thms[term])

    tn, td = spec['target']
    data = f"""namespace TSPConstant.WP_N10

open TSPCheck DirArithModel

{docstring('Row cuts of the J shards of `%s` (Proposition 5.3 on the grid `%d × %d`).' % (
        p, jt['grid'][0], jt['grid'][1]))}
def {p}CutJ (k : ℕ) : ℕ :=
  List.getD
{lean_list(cutJ)} k {cutJ[-1]}

{docstring('Bounds of the J shards of `%s`, numerators over `2^64`.' % p)}
def {p}BJ (k : ℕ) : Fix 64 :=
  ⟨List.getD
{lean_list(bJ)} k 0⟩

{docstring('Level cuts of the T shards of `%s` (Proposition 6.7 on the grid %s).' % (
        p, tt['label']))}
def {p}CutT (k : ℕ) : ℕ :=
  List.getD
{lean_list(cutT)} k {cutT[-1]}

{docstring('Bounds of the T shards of `%s`, numerators over `2^64`.' % p)}
def {p}BT (k : ℕ) : Fix 64 :=
  ⟨List.getD
{lean_list(bT)} k 0⟩

{docstring('The row cuts of `%s` are monotone.' % p)}
theorem {p}CutJ_mono : Monotone {p}CutJ :=
  monotone_getD _ _ (by decide) (by decide)

{docstring('The level cuts of `%s` are monotone.' % p)}
theorem {p}CutT_mono : Monotone {p}CutT :=
  monotone_getD _ _ (by decide) (by decide)

{docstring('The %d J shards of `%s` pass.' % (KJ, p))}
theorem {p}_hJ : ∀ k < {KJ}, TSPCheck.J.rows kappa0Fix64 c0Fix64 {gJ}
    ({p}CutJ k) ({p}CutJ (k + 1)) ({p}BJ k) = true := by
  intro k hk
  interval_cases k
{cases('J')}

{docstring('The %d T shards of `%s` pass.' % (KT, p))}
theorem {p}_hT : ∀ k < {KT}, TSPCheck.T.range kappa0Fix64 c0Fix64
    {gT} ({p}CutT k) ({p}CutT (k + 1))
    ({p}BT k) = true := by
  intro k hk
  interval_cases k
{cases('T')}

{docstring('The constant of `%s` (Theorem 4.1 with Propositions 5.3 and 6.7): `%d / %d ≤ 15/8 κ₀ + '
           'c₀ - (J + 10^-20)/2 + T` with the sums of the shard bounds, which give `B = %s`.' % (
               p, tn, td, fmt_num(B, 10)))}
theorem {p}_value : ({tn} : ℝ) / {td} ≤ 15 / 8 * kappa0 + c0 -
    (∑ k ∈ Finset.range {KJ}, val ({p}BJ k) + 1 / 10 ^ 20) / 2 +
      ∑ k ∈ Finset.range {KT}, val ({p}BT k) := by
  rw [sum_val_getD {p}BJ _ (fun _ => rfl) {KJ} rfl,
    sum_val_getD {p}BT _ (fun _ => rfl) {KT} rfl]
  norm_num [kappa0, c0]

{docstring('Eventual form of `%s`: `%d / %d - ε ≤ E L_n / √n` for all large `n`, from the shards '
           'by `eventually_lower_of_checks`.' % (p, tn, td))}
theorem {p}_eventually : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
    ({tn} : ℝ) / {td} - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n :=
  eventually_lower_of_checks val_kappa0Fix64 val_c0Fix64 {gJ}
    {gT} {KJ} {KT} {p}CutJ {p}CutT {p}BJ {p}BT
    (by norm_num) rfl rfl {p}CutJ_mono {p}CutT_mono {p}_hJ {p}_hT {p}_value

end TSPConstant.WP_N10"""
    std = ['propext', 'Classical.choice', 'Quot.sound']
    ax = sorted(std + axioms, key=name_key)
    audit = []
    for th in spec['audit_theorems']:
        msg = "info: '%s' depends on axioms: [%s]" % (th, ', '.join(ax))
        audit.append('%s\n#guard_msgs (whitespace := lax) in\n#print axioms %s' % (
            wrap_info('/-- ' + msg + ' -/', 100), th))
    blocks = {'imports': imports, 'data': data, 'audit': '\n\n'.join(audit),
              'proof': 'TSPConstant.WP_N10.%s_eventually' % p}
    with open(os.path.join(work_dir(args), name + '.blocks.json'), 'w', encoding='utf-8') as f:
        json.dump(blocks, f, ensure_ascii=False, indent=1)
    rows = ['| Term | Shard | Module | Range | Bound (numerator over 2^64) | Evaluation (s) |',
            '|---|---|---|---|---|---|']
    for term in ('J', 'T'):
        for k, s in enumerate(sh[term]):
            rows.append('| %s | %d | `%s` | %d-%d | %d | %.1f |' % (
                term, k, mods[term][k], s[0], s[1] - 1, s[2], s[3] / 1000.0))
    summ = ['# Shards of `%s`' % name, '',
            'J ≤ %s + 10^-20, T ≥ %s, B = %s, target %s, margin %.3e.' % (
                fmt_num(jb, 13), fmt_num(tb, 13), fmt_num(B, 10), fmt_num(tval, 4),
                float(B - tval)),
            'J: %d shards, %.1f s of evaluation; T: %d shards, %.1f s.' % (
                KJ, sum(s[3] for s in sh['J']) / 1000.0, KT, sum(s[3] for s in sh['T']) / 1000.0),
            ''] + rows
    with open(os.path.join(work_dir(args), name + '.summary.md'), 'w', encoding='utf-8') as f:
        f.write('\n'.join(summ) + '\n')
    print('\n'.join(summ))
    return 0


def cmd_stub(args):
    spec = INSTANCES[args.name]
    blocks = json.load(open(os.path.join(work_dir(args), args.name + '.blocks.json'),
                            encoding='utf-8'))
    stubs = []
    for mod in blocks['imports'].split('\n'):
        path = os.path.join(ROOT, *mod.split()[1].split('.')) + '.lean'
        src = open(path, encoding='utf-8').read()
        i = src.index('theorem ')
        stubs.append(src[i:].replace(':= by\n  native_decide', ':= by\n  sorry'))
    tn, td = spec['target']
    out = ('import TSPConstant.Cert.Lower\n\n/-! Stub test of the combination of `%s`, written by '
           '`scripts/gen_shards.py stub` (WP-N10): the shard statements with `sorry`. -/\n\n%s\n%s'
           '\n\nexample : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,\n    (%d : ℝ) / %d - ε ≤ '
           'BHHBounds.expectedTourLength n / Real.sqrt n :=\n  %s\n' % (
               args.name, '\n'.join(stubs), blocks['data'], tn, td, blocks['proof']))
    path = os.path.join(work_dir(args), args.name + '_Stub.lean')
    with open(path, 'w', encoding='utf-8') as f:
        f.write(out)
    print('wrote', os.path.relpath(path, ROOT))
    return 0


def replace_marked(path, name, part, text):
    src = open(path, encoding='utf-8').read()
    b, e = '-- BEGIN gen_shards %s %s' % (name, part), '-- END gen_shards %s %s' % (name, part)
    i, j = src.find(b), src.find(e)
    if i < 0 or j < i:
        sys.exit('%s: markers of %s %s not found' % (path, name, part))
    i += len(b)
    j = src.rfind('\n', 0, j) + 1
    src = src[:i] + '\n' + text + '\n' + src[j:]
    with open(path, 'w', encoding='utf-8') as f:
        f.write(src)


def cmd_install(args):
    spec = INSTANCES[args.name]
    blocks = json.load(open(os.path.join(work_dir(args), args.name + '.blocks.json'),
                            encoding='utf-8'))
    for part, rel in spec['files'].items():
        replace_marked(os.path.join(ROOT, rel), args.name, part, blocks[part])
    rel = spec['files']['data']
    replace_marked(os.path.join(ROOT, rel), args.name, 'proof', '  exact ' + blocks['proof'])
    print('installed %s into %s' % (args.name, ', '.join(sorted(set(spec['files'].values())))))
    return 0



# ---------------------------------------------------------------------------------------------
# Instances of the `Float` checkers (WP-N10c). Every term of such an instance is checked by a
# monomorphic `Float` function of TSPCheck; a shard asserts `check g a b (Float.ofBits w) = true`.
# The pieces of a term are evaluated by WORK/Eval2.lean (native code, `P` pieces at a time in
# parallel tasks) and logged one line each in WORK/NAME.<term>.eval.log; `write` groups pieces
# into shards of at most `shard_ms` of measured time and gives each shard the sum of its pieces,
# moved outward by the relative `SLACK` and rounded outward to a double (down for the lower
# bounds, up for the upper bound J), because a range sums its pieces in another order.
# ---------------------------------------------------------------------------------------------

SLACK = F(1, 10 ** 9)
TWO1075 = 2 ** 1075

# kind: evaluation code of Eval2.lean, shard import, check, soundness theorem, Lean name of the
# grid structure, number of grid fields, paper label, sign (upper: the J bound).
KINDS = {
    'JF': {'code': 'J', 'imp': 'TSPCheck.Lower.JFast', 'check': 'TSPCheck.J.rowsFast',
           'sound': 'J_def_le_of_rowsFast', 'upper': True, 'role': 'J',
           'prop': 'Proposition 5.3 (`prop:Jcells`)', 'unit': 'rows'},
    'TF': {'code': 'T', 'imp': 'TSPCheck.Lower.TFast', 'check': 'TSPCheck.T.rangeFast',
           'sound': 'TCells_of_rangesFast', 'upper': False, 'role': 'T',
           'prop': 'Proposition 6.7 (`prop:Tcells`)', 'unit': 'levels'},
    'T2F': {'code': 'T2', 'imp': 'TSPCheck.Arith.FloatDir.Lower',
            'check': 'TSPCheck.T2.rangeFloat', 'sound': 'T2Cells_of_rangesFloat',
            'upper': False, 'role': 'T2', 'prop': 'Proposition 8.12 (`prop:cells2`)',
            'unit': 'levels'},
    'T3F': {'code': 'T3', 'imp': 'TSPCheck.Arith.FloatDir.Lower',
            'check': 'TSPCheck.T3.rangeFloat', 'sound': 'T3Cells_of_rangesFloat',
            'upper': False, 'role': 'T3', 'prop': 'Proposition 8.18 (`prop:cells3`)',
            'unit': 'levels'},
    'AF': {'code': 'A', 'imp': 'TSPCheck.Lower.GapFast.Float',
           'check': 'TSPCheck.GapFast.blockLevelsFloat', 'sound': 'GapData_of_fastBlocksFloat',
           'upper': False, 'role': 'A', 'prop': 'Proposition 8.24 (`prop:gapcells`) with (8.15)',
           'unit': 'cells'},
    'MF': {'code': 'M', 'imp': 'TSPCheck.Lower.Mbar.Fast', 'check': 'TSPCheck.Mbar.rangeFast',
           'sound': 'WP_N8b.MCells_of_rangesFast', 'upper': False, 'role': 'M',
           'prop': 'Proposition 8.32 (`prop:Mcells`)', 'unit': 'first squares'},
    'WF': {'code': 'W', 'imp': 'TSPCheck.Lower.WFast', 'check': 'TSPCheck.WFast.rangeFloat',
           'sound': 'W_def_ge_of_rangesFast', 'upper': False, 'role': 'W',
           'prop': 'Proposition 8.47 (`prop:cells4`)', 'unit': 'first squares'},
}

ROLES = ['J', 'T', 'T2', 'T3', 'A', 'M', 'W']

V2_INSTANCES = {
    'ci0653': {
        'lib': 'TSPShardsSmall',
        'work': os.path.join('scratch', 'WP-N10c'),
        'target': (653, 1000),
        'ns': 'TSPConstant.WP_N10c',
        'about': 'the CI instance of the seven terms of Theorem 8.49 on small grids (WP-N10c)',
        'terms': [
            {'kind': 'JF', 'name': 'JF3072', 'grid': (3072, 2048), 'label': 'J 3,072 × 2,048',
             'pieces': ('rows', 3072, 384), 'shard_ms': 60000},
            {'kind': 'TF', 'name': 'TFa', 'grid': ('1/50', '21/20', '11/2', '10223/10000', 5, 4,
                                                   '1/50'),
             'label': 'T-a', 'pieces': ('levels', 0, 58), 'shard_ms': 60000},
            {'kind': 'T2F', 'name': 'T2h4', 'grid': (4, '1/20', '23/40', '1/50', 192),
             'label': 'T2 h = 2^-4', 'pieces': ('levels', 0, 14), 'shard_ms': 60000},
            {'kind': 'T3F', 'name': 'T3h4', 'grid': (4, '1/20', '1/2', '1/200', '1/25', 12),
             'label': 'T3 h = 2^-4', 'pieces': ('levels', 0, 12), 'shard_ms': 60000},
            {'kind': 'AF', 'name': 'Ah6', 'grid': (4, 40, 44, 48, 6, 20, 30, '7:128'),
             'label': 'gap h = 2^-6, slices 0 to 19', 'pieces': ('slices', 0, 20),
             'shard_ms': 60000},
            {'kind': 'MF', 'name': 'Mh3', 'grid': (3, 3, '1/50', 15, '1/25', 400),
             'label': 'M h = 2^-3, 15 levels, θ = 0.04', 'pieces': ('items', 0, 112, 8),
             'shard_ms': 60000},
            {'kind': 'WF', 'name': 'Wn10', 'grid': (10, 2, 2, '3/25', '103/100', 2),
             'label': 'W n = 10', 'pieces': ('blocks', [(0, 100)]), 'shard_ms': 60000},
        ],
        'files': {'imports': 'TSPMainSmall/Lower.lean', 'data': 'TSPMainSmall/Lower.lean',
                  'audit': 'TSPAudit/MainSmall.lean'},
        'audit_theorems': ['TSPConstant.WP_N10c.ci0653_eventually',
                           'TSPConstant.WP_N10c.ci0653_lower'],
    },
    'm0663': {
        'lib': 'TSPShards',
        'work': os.path.join('scratch', 'WP-N10c'),
        'target': (663, 1000),
        'ns': 'TSPConstant.WP_N10c',
        'about': 'the instance 0.663 of milestone M4 (WP-N10c)',
        'terms': [
            {'kind': 'JF', 'name': 'JF49152', 'grid': (49152, 32768),
             'label': 'J 49,152 × 32,768', 'pieces': ('rows', 49152, 512), 'shard_ms': 300000},
            {'kind': 'TF', 'name': 'TFc', 'grid': ('3/1000', '251/250', '11/2', '10053/10000', 7,
                                                   6, '1/100'),
             'label': 'T-c', 'pieces': ('levels', 0, 540), 'shard_ms': 300000},
            {'kind': 'T2F', 'name': 'T2h7', 'grid': (7, '1/400', '23/40', '1/50', 192),
             'label': 'T2 h = 2^-7', 'pieces': ('levels', 0, 232), 'shard_ms': 200000},
            {'kind': 'T3F', 'name': 'T3h5', 'grid': (5, '1/800', '1/2', '1/200', '1/25', 48),
             'label': 'T3 h = 2^-5', 'pieces': ('levels', 0, 402), 'shard_ms': 300000},
            {'kind': 'AF', 'name': 'Ah7', 'grid': (4, 40, 44, 48, 7, 20, 30, '10:32;9:48;8:119'),
             'label': 'gap h = 2^-7, slices 0 to 32', 'pieces': ('slices', 0, 33),
             'shard_ms': 300000},
            {'kind': 'MF', 'name': 'Mh3t', 'grid': (3, 3, '1/50', 15, '1/50', 400),
             'label': 'M h = 2^-3, 15 levels, θ = 0.02', 'pieces': ('items', 0, 112, 4),
             'shard_ms': 300000},
            {'kind': 'WF', 'name': 'Wn40', 'grid': (40, 2, 2, '2/25', '203/200', '5/2'),
             'label': 'W n = 40, q = s = 2', 'pieces': ('blocks', [(0, 400), (400, 800),
                                                                   (800, 1200), (1200, 1600)]),
             'shard_ms': 300000},
        ],
        'extra': [
            {'kind': 'MF', 'name': 'Mh4', 'grid': (4, 3, '1/100', 30, '1/100', 400),
             'label': 'M h = 2^-4, 30 levels, θ = 0.01', 'pieces': ('items', 0, 428, 1),
             'shard_ms': 300000},
            {'kind': 'JF', 'name': 'JF24576', 'grid': (24576, 16384),
             'label': 'J 24,576 × 16,384', 'pieces': ('rows', 24576, 512), 'shard_ms': 300000},
            {'kind': 'AF', 'name': 'Ah6', 'grid': (4, 40, 44, 48, 6, 20, 30, '7:128'),
             'label': 'gap h = 2^-6', 'pieces': ('slices', 0, 48), 'shard_ms': 300000},
        ],
        'files': {'imports': 'TSPMain/Lower.lean', 'data': 'TSPMain/Lower.lean',
                  'audit': 'TSPMain/Audit.lean'},
        'audit_theorems': ['TSPMain.expectedTourLength_ge_0655', 'TSPMain.lower_0655',
                           'TSPMain.expectedTourLength_ge_0660', 'TSPMain.lower_0660',
                           'TSPMain.expectedTourLength_ge_06615', 'TSPMain.lower_06615',
                           'TSPMain.expectedTourLength_ge_0663', 'TSPMain.lower_0663'],
    },
}

EVAL2_LEAN = HEADER + """import TSPCheck.Lower.JFast
import TSPCheck.Lower.TFast
import TSPCheck.Arith.FloatDir.Lower
import TSPCheck.Lower.GapFast.Float
import TSPCheck.Lower.Mbar.Fast
import TSPCheck.Lower.WFast

/-!
# Evaluation of the bounds of `Float` shards

Written by `scripts/gen_shards.py` (WP-N10c); run as
`scripts/check.sh <dynlibs> --run FILE TERM GRID P DEADLINE a₀ b₀ a₁ b₁ ...`. `GRID` lists the
fields of the term's grid separated by commas (the levels of a gap grid as `n:m` separated by
`;`). The pieces `[aᵢ, bᵢ)` are evaluated `P` at a time in parallel tasks; no new group starts
after `DEADLINE` milliseconds. One output line per piece: term, grid, `a`, `b`, the bit pattern of
the bound, the flag, the time in milliseconds and the double.
-/

open TSPCheck

/-- `a` or `a/b` as a rational number. -/
def parseRat (s : String) : Option Rat :=
  match s.splitOn "/" with
  | [a] => a.toInt?.map fun n => (n : Rat)
  | [a, b] => do
      let n ← a.toInt?
      let d ← b.toNat?
      if d = 0 then none else some (mkRat n d)
  | _ => none

/-- Pairs of natural numbers. -/
def parsePairs : List String → Option (List (Nat × Nat))
  | [] => some []
  | a :: b :: r => do
      let x ← a.toNat?
      let y ← b.toNat?
      let t ← parsePairs r
      pure ((x, y) :: t)
  | _ => none

/-- Levels of a gap grid, `n:m` pairs separated by `;`. -/
def parseLevels (s : String) : Option (List (Nat × Nat)) :=
  (s.splitOn ";").mapM fun p =>
    match p.splitOn ":" with
    | [a, b] => do pure (← a.toNat?, ← b.toNat?)
    | _ => none

/-- The value function of a term on a grid. -/
def mkF (term : String) (gs : List String) : Option (Nat → Nat → Float × Bool) :=
  match term, gs with
  | "J", [m, k] => do
      let g : JGrid := ⟨← m.toNat?, ← k.toNat?⟩
      pure fun a b => J.rowsValFast g a b
  | "T", [w1, r, ze, zs, hf, hc, d] => do
      let g : TGrid := ⟨← parseRat w1, ← parseRat r, ← parseRat ze, ← parseRat zs, ← hf.toNat?,
        ← hc.toNat?, ← parseRat d⟩
      pure fun a b => T.rangeValFast g a b
  | "T2", [h, w, ze, d, n] => do
      let g : T2Grid := ⟨← h.toNat?, ← parseRat w, ← parseRat ze, ← parseRat d, ← n.toNat?⟩
      pure fun a b => T2.rangeValFloat g a b
  | "T3", [h, w, ze, dt, d, n] => do
      let g : T3Grid := ⟨← h.toNat?, ← parseRat w, ← parseRat ze, ← parseRat dt, ← parseRat d,
        ← n.toNat?⟩
      pure fun a b => T3.rangeValFloat g a b
  | "A", [ce, na, nb, ns, h, e, t, lv] => do
      let g : GapGrid := ⟨← ce.toNat?, ← na.toNat?, ← nb.toNat?, ← ns.toNat?, ← h.toNat?,
        ← e.toNat?, ← t.toNat?, ← parseLevels lv⟩
      pure fun a b => GapFast.blockValFloat g a b 0 (Gap.nlev g)
  | "M", [h, s, w, nl, th, nb] => do
      let g : MbarGrid := ⟨← h.toNat?, ← s.toNat?, ← parseRat w, ← nl.toNat?, ← parseRat th,
        ← nb.toNat?⟩
      pure fun a b => Mbar.rangeValFast g a b
  | "W", [n, q, s, r0, r, re] => do
      let g : WGrid := ⟨← n.toNat?, ← q.toNat?, ← s.toNat?, ← parseRat r0, ← parseRat r,
        ← parseRat re⟩
      pure fun a b => WFast.rangeVal g a b
  | _, _ => none

/-- Evaluate one piece and time it. -/
def runPiece (f : Nat → Nat → Float × Bool) (a b : Nat) :
    IO (Nat × Nat × Float × Bool × Nat) := do
  let t₀ ← IO.monoMsNow
  let v ← IO.lazyPure fun _ => f a b
  let bits := v.1.toBits.toNat
  let t₁ ← IO.monoMsNow
  pure (a, b, v.1, v.2 && bits ≥ 0, t₁ - t₀)

def main (args : List String) : IO UInt32 := do
  match args with
  | term :: grid :: par :: dl :: rest =>
      match mkF term (grid.splitOn ","), par.toNat?, dl.toNat?, parsePairs rest with
      | some f, some p, some deadline, some ps =>
          let start ← IO.monoMsNow
          let mut todo := ps
          while !todo.isEmpty do
            if (← IO.monoMsNow) - start > deadline then
              return 0
            let batch := todo.take (max p 1)
            todo := todo.drop (max p 1)
            let tasks ← batch.mapM fun (a, b) => IO.asTask (runPiece f a b)
            for t in tasks do
              match ← IO.wait t with
              | .ok (a, b, x, ok, ms) =>
                  IO.println s!"{term} {grid} {a} {b} {x.toBits.toNat} {ok} {ms} {x}"
                  (← IO.getStdout).flush
              | .error e => IO.eprintln s!"error {e}"; return 1
          return 0
      | _, _, _, _ => IO.eprintln "bad arguments"; return 1
  | _ => IO.eprintln "usage: TERM GRID P DEADLINE a0 b0 a1 b1 ..."; return 1
"""

LINE2_RE = re.compile(r'^(\S+) (\S+) (\d+) (\d+) (\d+) (true|false) (\d+) (\S+)$')


def grid_arg(t):
    return ','.join(str(x) for x in t['grid'])


def grid_lean2(t):
    k, g = t['kind'], t['grid']
    if k == 'AF':
        lv = ', '.join('(%s, %s)' % tuple(p.split(':')) for p in g[7].split(';'))
        return '⟨%s, [%s]⟩' % (', '.join(str(x) for x in g[:7]), lv)
    if k == 'MQC':
        # the bin window `bMin` follows the grid in the check and in the soundness theorem
        return '⟨%s⟩ %d' % (', '.join(str(x) for x in g), t['bmin'])
    return '⟨%s⟩' % ', '.join(str(x) for x in g)


def pieces2(t):
    p = t['pieces']
    if p[0] == 'rows':
        return [(i, min(i + p[2], p[1])) for i in range(0, p[1], p[2])]
    if p[0] == 'levels':
        return [(l, l + 1) for l in range(p[1], p[2])]
    if p[0] == 'slices':
        g = t['grid']
        n = g[1] * g[2]
        return [(k * n, (k + 1) * n) for k in range(p[1], p[2])]
    if p[0] == 'items':
        step = p[3]
        return [(i, min(i + step, p[2])) for i in range(p[1], p[2], step)]
    return list(p[1])


def log2_path(args, spec, t):
    return os.path.join(ROOT, spec['work'], args.name + '.' + t['name'] + '.eval.log')


def read_log2(args, spec, t):
    """{(a, b): (bits, ok, ms)} of one term."""
    res = {}
    p = log2_path(args, spec, t)
    if not os.path.exists(p):
        return res
    code, garg = KINDS[t['kind']]['code'], grid_arg(t)
    for line in open(p, encoding='utf-8'):
        m = LINE2_RE.match(line.strip())
        if not m or m.group(1) != code or m.group(2) != garg:
            continue
        res[(int(m.group(3)), int(m.group(4)))] = (int(m.group(5)), m.group(6) == 'true',
                                                   int(m.group(7)))
    return res


def dynlibs2():
    libdir = os.path.join('.lake', 'build', 'lib', 'lean')
    out = []
    mods = ['TSPCheck.Lower.JFast', 'TSPCheck.Lower.TFast', 'TSPCheck.Arith.FloatDir.Lower',
            'TSPCheck.Lower.GapFast.Float', 'TSPCheck.Lower.Mbar.Fast', 'TSPCheck.Lower.WFast']
    for mod in module_order(mods):
        p = os.path.join(libdir, 'TSPConstant_' + mod.replace('.', '_') + '.dylib')
        if not os.path.exists(os.path.join(ROOT, p)):
            sys.exit('missing %s: build the module first (scripts/build.sh %s:dynlib)' % (p, mod))
        out.append('--load-dynlib=' + p)
    return out


def sel_terms(args, spec):
    if not args.terms or args.terms == 'J,T':
        return spec['terms']
    want = args.terms.split(',')
    return [t for t in spec['terms'] + spec.get('extra', []) if t['name'] in want]


def cmd_eval2(args):
    spec = V2_INSTANCES[args.name]
    os.makedirs(os.path.join(ROOT, spec['work']), exist_ok=True)
    evalf = os.path.join(spec['work'], 'Eval2.lean')
    with open(os.path.join(ROOT, evalf), 'w', encoding='utf-8') as f:
        f.write(EVAL2_LEAN)
    libs = dynlibs2()
    start = time.time()
    calls = 0
    for t in sel_terms(args, spec):
        done = read_log2(args, spec, t)
        todo = [p for p in pieces2(t) if p not in done]
        known = [v[2] for v in done.values()]
        while todo:
            est = (sum(known) / len(known) / 1000.0) if known else args.est
            left = args.budget - (time.time() - start)
            if left < est * 1.2 + 30:
                print('budget reached; %s: %d pieces left' % (t['name'], len(todo)))
                return 0
            call = min(args.call, left - 30)
            n = max(args.par, int(call / max(est, 0.01)) * args.par)
            group, todo = todo[:n], todo[n:]
            dl = int(max(0.0, call - est) * 1000)
            targs = [KINDS[t['kind']]['code'], grid_arg(t), str(args.par), str(dl)]
            for a, b in group:
                targs += [str(a), str(b)]
            cmd = ['./scripts/check.sh'] + libs + ['--run', evalf] + targs
            r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
            lines = [l.strip() for l in r.stdout.splitlines() if LINE2_RE.match(l.strip())]
            with open(log2_path(args, spec, t), 'a', encoding='utf-8') as f:
                for l in lines:
                    f.write(l + '\n')
            calls += 1
            if r.returncode != 0:
                print('call failed (exit %d):\n%s\n%s' % (r.returncode, r.stdout, r.stderr))
                return 1
            got = {(int(l.split()[2]), int(l.split()[3])) for l in lines}
            todo = [p for p in group if p not in got] + todo
            for l in lines:
                known.append(int(l.split()[6]))
            if not lines:
                print('no piece finished in one call; raise --call')
                return 1
    print('all pieces evaluated (%d calls, %.0f s)' % (calls, time.time() - start))
    return 0


def bits_frac(w):
    """The exact value of a nonnegative finite double given by its bit pattern."""
    e, m = w >> 52, w & ((1 << 52) - 1)
    assert w < (2047 << 52)
    return F(2 * m, TWO1075) if e == 0 else F(((1 << 52) + m) << e, TWO1075)


def sbits_frac(w):
    """The exact value of a finite double of either sign given by its bit pattern."""
    return -bits_frac(w - (1 << 63)) if w >= (1 << 63) else bits_frac(w)


def frac_bits(x, up):
    """The bit pattern of the double nearest to x >= 0, rounded down (or up if `up`)."""
    import math
    import struct
    v = x.numerator / x.denominator
    d = F(v)
    if up and d < x:
        v = math.nextafter(v, math.inf)
    if not up and d > x:
        v = math.nextafter(v, 0.0)
    w = struct.unpack('<Q', struct.pack('<d', v))[0]
    assert (bits_frac(w) >= x) if up else (bits_frac(w) <= x)
    return w


def shards2(t, done):
    """[(a, b, bits, ms)] of one term, or exit if a piece is missing or failed."""
    ps = pieces2(t)
    missing = [p for p in ps if p not in done]
    if missing:
        sys.exit('%s: %d pieces not evaluated, first %s' % (t['name'], len(missing), missing[0]))
    up = KINDS[t['kind']]['upper']
    if not up:
        # pieces with a bound of at most 0 at both ends are left out (the true value of every
        # piece of a lower term is nonnegative, so the shards still give a lower bound)
        while ps and sbits_frac(done[ps[0]][0]) <= 0 and done[ps[0]][1]:
            ps = ps[1:]
        while ps and sbits_frac(done[ps[-1]][0]) <= 0 and done[ps[-1]][1]:
            ps = ps[:-1]
    bad = [p for p in ps if not done[p][1]]
    if bad:
        sys.exit('%s: flag false at %s' % (t['name'], bad))
    groups, cur, ms = [], [], 0
    for p in ps:
        v = done[p]
        if cur and ms + v[2] > t['shard_ms']:
            groups.append(cur)
            cur, ms = [], 0
        cur.append(p)
        ms += v[2]
    if cur:
        groups.append(cur)
    if not up:
        # a group whose bounds sum to at most 0 joins its neighbour (lower terms only)
        merged = True
        while merged and len(groups) > 1:
            merged = False
            for i, g in enumerate(groups):
                if sum(sbits_frac(done[p][0]) for p in g) <= 0:
                    j = i - 1 if i > 0 else i + 1
                    lo, hi = min(i, j), max(i, j)
                    groups[lo:hi + 1] = [groups[lo] + groups[hi]]
                    merged = True
                    break
    out = []
    for g in groups:
        s = sum(sbits_frac(done[p][0]) for p in g)
        if up:
            w = frac_bits(s * (1 + SLACK), True)
        else:
            w = frac_bits(s * (1 - SLACK), False) if s > 0 else 0
        out.append((g[0][0], g[-1][1], w, sum(done[p][2] for p in g)))
    return out


def shard_names2(spec, t, k, n):
    w = len(str(n - 1))
    s = '%0*d' % (w, k)
    if spec['lib'] == 'TSPShardsSmall':
        mod = 'TSPShardsSmall.Lower.%sS%s' % (t['name'], s)
    else:
        mod = 'TSPShards.Lower.%s.S%s' % (t['name'], s)
    return mod, '%s.Lower.%s.s%s' % (spec['lib'], t['name'], s)


def check_expr(t, a, b, w, indent='    '):
    kd = KINDS[t['kind']]
    g = grid_lean2(t)
    if t['kind'] == 'AF':
        return '%s %s\n%s  %d %d 0 (TSPCheck.Gap.nlev %s)\n%s  (Float.ofBits %d) = true' % (
            kd['check'], g, indent, a, b, g, indent, w)
    return '%s %s\n%s  %d %d (Float.ofBits %d) = true' % (kd['check'], g, indent, a, b, w)


def shard_module2(spec, t, k, n, sh, tot_ms):
    kd = KINDS[t['kind']]
    mod, thm = shard_names2(spec, t, k, n)
    a, b, w, ms = sh
    val = bits_frac(w)
    rel = 'at most' if kd['upper'] else 'at least'
    doc = ('# Shard %d of %d of the %s check on %s\n\n'
           'Generated by `scripts/gen_shards.py` (WP-N10c) for %s; do not edit. One '
           '`native_decide` of the monomorphic `Float` check `%s` over the %s `%d ≤ i < %d` '
           '(%s): their part of the cell sum is %s the double with the bit pattern `%d`, about '
           '%s. The bound is the sum of the evaluated bounds of the pieces of the range, moved '
           'outward by the relative 10^-9 and rounded outward to a double; their evaluation '
           'took %.1f s on one thread of the Mac (%.1f s for all %d shards of the term).' % (
               k, n, kd['role'], t['label'], spec['about'], kd['check'], kd['unit'], a, b,
               kd['prop'], rel, w, fmt_num(val, 15), ms / 1000.0, tot_ms / 1000.0, n))
    body = '\n'.join(wrap_doc(doc))
    src = (HEADER + 'import %s\n\n/-!\n%s\n-/\n\n' % (kd['imp'], body) +
           '/-- Shard %d of the %s check on %s: %s %d to %d. -/\n' % (
               k, kd['role'], t['label'], kd['unit'], a, b - 1) +
           'theorem %s :\n    %s := by\n  native_decide\n' % (thm, check_expr(t, a, b, w)))
    return mod, thm, src


DEC = 25


def dec_round(x, up):
    """`x * 10^DEC` rounded down (or up if `up`) to a natural number."""
    y = x * 10 ** DEC
    q = y.numerator // y.denominator
    return q + 1 if up and q * y.denominator < y.numerator else q


def wrap_call(text, indent, width=100):
    """Split a call `f a b c` into lines of at most `width` characters at spaces outside
    brackets."""
    toks, cur, depth = [], '', 0
    for ch in text:
        if ch in '⟨([':
            depth += 1
        elif ch in '⟩)]':
            depth -= 1
        if ch == ' ' and depth == 0:
            toks.append(cur)
            cur = ''
        else:
            cur += ch
    toks.append(cur)
    lines, line = [], indent + toks[0]
    for tk in toks[1:]:
        if len(line) + 1 + len(tk) > width:
            lines.append(line)
            line = indent + '  ' + tk
        else:
            line += ' ' + tk
    lines.append(line)
    return '\n'.join(lines)


def lean_list_u64(xs):
    return lean_list(xs)


def with_suffix(text, suffix, width=100):
    """Append `suffix` to the last line of `text`, or put it on its own line if too long."""
    last = text.split('\n')[-1]
    if len(last) + len(suffix) <= width:
        return text + suffix
    return text + '\n   ' + suffix


def term_block(p, t, sh, thms):
    """Lean text of one term: cuts, bounds, monotonicity, the shards, the sum, the bound."""
    kd = KINDS[t['kind']]
    r = kd['role']
    K = len(sh)
    cuts = [s[0] for s in sh] + [sh[-1][1]]
    ws = [s[2] for s in sh]
    N = sum(bits_frac(w) for w in ws) * TWO1075
    assert N.denominator == 1
    N = N.numerator
    A = dec_round(F(N, TWO1075), kd['upper'])
    if kd['upper']:
        sum_stmt = ('∑ k ∈ Finset.range %d, WP_N11.fval (%sB%s k) ≤ (%d : ℝ) / 10 ^ %d'
                    % (K, p, r, A, DEC))
        sum_lemma = 'sum_fval_le'
    else:
        sum_stmt = ('(%d : ℝ) / 10 ^ %d ≤ ∑ k ∈ Finset.range %d, WP_N11.fval (%sB%s k)'
                    % (A, DEC, K, p, r))
        sum_lemma = 'sum_fval_ge'
    g = grid_lean2(t)
    cases = '\n'.join('  · exact %s' % th for th in thms)
    if t['kind'] == 'AF':
        chk = ('%s %s (%sCut%s k) (%sCut%s (k + 1)) 0 (TSPCheck.Gap.nlev %s) (%sB%s k) = true'
               % (kd['check'], g, p, r, p, r, g, p, r))
    else:
        chk = '%s %s (%sCut%s k) (%sCut%s (k + 1)) (%sB%s k) = true' % (
            kd['check'], g, p, r, p, r, p, r)
    chk = wrap_call(chk, '    ')
    s = f"""{docstring('Cuts of the %s shards of `%s` (%s on %s).' % (r, p, kd['prop'], t['label']))}
def {p}Cut{r} (k : ℕ) : ℕ :=
  List.getD
{with_suffix(lean_list(cuts), ' k %d' % cuts[-1])}

{docstring('Bounds of the %s shards of `%s`, as bit patterns of doubles.' % (r, p))}
def {p}B{r} (k : ℕ) : Float :=
  Float.ofBits (List.getD
{with_suffix(lean_list(ws), ' k 0)')}

{docstring('The cuts of the %s shards of `%s` are monotone.' % (r, p))}
theorem {p}Cut{r}_mono : Monotone {p}Cut{r} :=
  WP_N10.monotone_getD _ _ (by decide +kernel) (by decide +kernel)

{docstring(('The %s shard of `%s` passes.' % (r, p)) if K == 1 else
           ('The %d %s shards of `%s` pass.' % (K, r, p)))}
theorem {p}_h{r} : ∀ k < {K},
{chk} := by
  intro k hk
  interval_cases k
{cases}

{docstring('The sum of the %s bounds of `%s` is %s `%s / 10^%d` (exact in natural numbers).'
           % (r, p, 'at most' if kd['upper'] else 'at least', A, DEC))}
theorem {p}_sum{r} :
    {sum_stmt} :=
  {sum_lemma} _ _ (fun _ => rfl) {K} rfl (by decide +kernel) _ _
    (by decide +kernel)
"""
    call = wrap_call('%s %s %s %sCut%s %sB%s%s %sCut%s_mono %s_h%s' % (
        kd['sound'], g, K, p, r, p, r, ' (by norm_num) rfl rfl' if r == 'J' else '', p, r, p, r),
        '    ')
    if r == 'J':
        s += f"""
{docstring('The J bound of `%s` (%s with Lemma 5.2).' % (p, kd['prop']))}
theorem {p}_J : J_def kappa0 c0 ≤ ({A} : ℝ) / 10 ^ {DEC} + 1 / 10 ^ 20 := by
  have h :=
{call}
  linarith [{p}_sumJ]
"""
    elif r == 'W':
        s += f"""
{docstring('The W bound of `%s` (%s).' % (p, kd['prop']))}
theorem {p}_W : ({A} : ℝ) / 10 ^ {DEC} ≤ W_def kappa0 c0 :=
  le_trans {p}_sumW (
{call})
"""
    else:
        struct = {'T': 'TCells', 'T2': 'T2Cells', 'T3': 'T3Cells', 'A': 'GapData',
                  'M': 'MCells'}[r]
        s += f"""
{docstring('The %s bound of `%s` (%s).' % (r, p, kd['prop']))}
theorem {p}_{r} : ∃ C : {struct} kappa0 c0, ({A} : ℝ) / 10 ^ {DEC} ≤ C.value := by
  obtain ⟨C, hC⟩ :=
{call}
  exact ⟨C, le_trans {p}_sum{r} hC⟩
"""
    return s, A


def cmd_write2(args):
    spec = V2_INSTANCES[args.name]
    p = args.name
    terms = spec['terms']
    roles = [KINDS[t['kind']]['role'] for t in terms]
    assert roles == ROLES[:len(roles)] and len(roles) in (2, 4, 5, 7), roles
    sh = {t['name']: shards2(t, read_log2(args, spec, t)) for t in terms}
    vals = {}
    for t in terms:
        kd = KINDS[t['kind']]
        v = sum(bits_frac(s[2]) for s in sh[t['name']])
        vals[kd['role']] = F(dec_round(v, kd['upper']), 10 ** DEC)
    B = F(15, 8) * KAPPA0 + C0 - (vals['J'] + F(1, 10 ** 20)) / 2 + sum(
        vals[r] for r in roles if r != 'J')
    tval = F(*spec['target'])
    if B < tval:
        sys.exit('B = %s is below the target %s' % (fmt_num(B), fmt_num(tval)))
    mods, axioms, blocks_txt, Ns = [], [], [], {}
    rows = ['| Term | Shard | Module | Range | Bound | Evaluation (s) |', '|---|---|---|---|---|---|']
    for t in terms:
        n = len(sh[t['name']])
        tot = sum(s[3] for s in sh[t['name']])
        thms = []
        for k, s in enumerate(sh[t['name']]):
            mod, thm, src = shard_module2(spec, t, k, n, s, tot)
            path = os.path.join(ROOT, *mod.split('.')) + '.lean'
            os.makedirs(os.path.dirname(path), exist_ok=True)
            if not (os.path.exists(path) and open(path, encoding='utf-8').read() == src):
                with open(path, 'w', encoding='utf-8') as f:
                    f.write(src)
            mods.append(mod)
            thms.append(thm)
            axioms.append(thm + '._native.native_decide.ax_1_1')
            rows.append('| %s | %d | `%s` | %d-%d | %s | %.1f |' % (
                KINDS[t['kind']]['role'], k, mod, s[0], s[1] - 1, fmt_num(bits_frac(s[2]), 15),
                s[3] / 1000.0))
        txt, N = term_block(p, t, sh[t['name']], thms)
        blocks_txt.append(txt)
        Ns[KINDS[t['kind']]['role']] = N
    tn, td = spec['target']
    form = {2: 'M1', 4: 'M2', 5: 'M3', 7: 'B5'}[len(roles)]
    hyps = ' '.join('%s_%s' % (p, r) for r in roles)
    terms_txt = ' +\n        '.join('(%d : ℝ) / 10 ^ %d' % (Ns[r], DEC) for r in roles if r != 'J')
    data = ('namespace %s\n\nopen TSPCheck\n\n' % spec['ns'] + '\n'.join(blocks_txt) + f"""
{docstring('The constant of `%s` (Theorem 8.49 with the bounds of the shards): `%d / %d ≤ 15/8 κ₀ + '
           'c₀ - (J + 10^-20)/2 + ...`, which gives `B = %s`.' % (p, tn, td, fmt_num(B, 10)))}
theorem {p}_value : ({tn} : ℝ) / {td} ≤ 15 / 8 * kappa0 + c0 -
    (({Ns['J']} : ℝ) / 10 ^ {DEC} + 1 / 10 ^ 20) / 2 +
      ({terms_txt}) := by
  norm_num [kappa0, c0]

{docstring('Eventual form of `%s`: `%d / %d - ε ≤ E L_n / √n` for all large `n`, from the shards '
           'by `eventually_lower_%s_of_bounds`.' % (p, tn, td, form))}
theorem {p}_eventually : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
    ({tn} : ℝ) / {td} - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n :=
{wrap_call('eventually_lower_%s_of_bounds %s (by linarith [%s_value])' % (form, hyps, p), '  ')}

{docstring('L form of `%s`: `%d / %d ≤ β` for every BHH constant `β`, from the eventual form.'
           % (p, tn, td))}
theorem {p}_lower (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : ({tn} : ℝ) / {td} ≤ β :=
  BHHBounds.le_of_eventually_expectedTourLength hβ {p}_eventually

end {spec['ns']}""")
    std = ['propext', 'Classical.choice', 'Quot.sound']
    ax = sorted(std + axioms, key=name_key)
    audit = []
    for th in spec['audit_theorems']:
        msg = "info: '%s' depends on axioms: [%s]" % (th, ', '.join(ax))
        audit.append('%s\n#guard_msgs (whitespace := lax) in\n#print axioms %s' % (
            wrap_info('/-- ' + msg + ' -/', 100), th))
    blocks = {'imports': '\n'.join('import ' + m for m in mods), 'data': data,
              'audit': '\n\n'.join(audit), 'proof': '%s.%s_eventually' % (spec['ns'], p)}
    with open(os.path.join(ROOT, spec['work'], p + '.blocks.json'), 'w', encoding='utf-8') as f:
        json.dump(blocks, f, ensure_ascii=False, indent=1)
    tot = {t['name']: sum(s[3] for s in sh[t['name']]) / 1000.0 for t in terms}
    summ = ['# Shards of `%s`' % p, '',
            'B = %s, target %s, margin %.3e.' % (fmt_num(B, 10), fmt_num(tval, 4),
                                                 float(B - tval)),
            ''] + ['%s (%s): %s, %d shards, %.1f s of evaluation, largest shard %.1f s.' % (
                KINDS[t['kind']]['role'], t['label'], fmt_num(vals[KINDS[t['kind']]['role']], 13),
                len(sh[t['name']]), tot[t['name']],
                max(s[3] for s in sh[t['name']]) / 1000.0) for t in terms] + [''] + rows
    with open(os.path.join(ROOT, spec['work'], p + '.summary.md'), 'w', encoding='utf-8') as f:
        f.write('\n'.join(summ) + '\n')
    print('\n'.join(summ[:3 + len(terms) + 1]))
    return 0


def cmd_status2(args):
    spec = V2_INSTANCES[args.name]
    vals = {}
    for t in spec['terms'] + spec.get('extra', []):
        if t in spec.get('extra', []):
            print('(alternative, not in the instance)')
        done = read_log2(args, spec, t)
        ps = pieces2(t)
        have = [q for q in ps if q in done]
        ms = [done[q][2] for q in have]
        avg = sum(ms) / len(ms) if ms else 0
        v = sum(sbits_frac(done[q][0]) for q in have)
        vals[KINDS[t['kind']]['role']] = v
        print('%-4s %-8s %4d of %4d pieces, %8.0f s measured, about %8.0f s left, value so far '
              '%.10f, flags false %d' % (KINDS[t['kind']]['role'], t['name'], len(have), len(ps),
                                         sum(ms) / 1000.0, (len(ps) - len(have)) * avg / 1000.0,
                                         float(v), sum(1 for q in have if not done[q][1])))
    if 'J' in vals and vals['J'] > 0:
        B = F(15, 8) * KAPPA0 + C0 - (vals['J'] + F(1, 10 ** 20)) / 2 + sum(
            v for r, v in vals.items() if r != 'J')
        print('B so far %.10f (target %s)' % (float(B), fmt_num(F(*spec['target']), 4)))
    return 0


def cmd_stub2(args):
    spec = V2_INSTANCES[args.name]
    blocks = json.load(open(os.path.join(ROOT, spec['work'], args.name + '.blocks.json'),
                            encoding='utf-8'))
    stubs = []
    for mod in blocks['imports'].split('\n'):
        path = os.path.join(ROOT, *mod.split()[1].split('.')) + '.lean'
        src = open(path, encoding='utf-8').read()
        i = src.index('theorem ')
        stubs.append(src[i:].replace(':= by\n  native_decide', ':= by\n  sorry'))
    tn, td = spec['target']
    out = ('import TSPConstant.Cert.Lower\n\n/-! Stub test of the combination of `%s`, written by '
           '`scripts/gen_shards.py stub` (WP-N10c): the shard statements with `sorry`. -/\n\n%s\n'
           '%s\n\nexample : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,\n    (%d : ℝ) / %d - ε ≤ '
           'BHHBounds.expectedTourLength n / Real.sqrt n :=\n  %s\n' % (
               args.name, '\n'.join(stubs), blocks['data'], tn, td, blocks['proof']))
    path = os.path.join(ROOT, spec['work'], args.name + '_Stub.lean')
    with open(path, 'w', encoding='utf-8') as f:
        f.write(out)
    print('wrote', os.path.relpath(path, ROOT))
    return 0


def cmd_install2(args):
    spec = V2_INSTANCES[args.name]
    blocks = json.load(open(os.path.join(ROOT, spec['work'], args.name + '.blocks.json'),
                            encoding='utf-8'))
    for part, rel in spec['files'].items():
        replace_marked(os.path.join(ROOT, rel), args.name, part, blocks[part])
    if spec.get('proof_marker', True):
        rel = spec['files']['data']
        try:
            replace_marked(os.path.join(ROOT, rel), args.name, 'proof', '  exact ' +
                           blocks['proof'])
        except SystemExit:
            pass
    print('installed %s into %s' % (args.name, ', '.join(sorted(set(spec['files'].values())))))
    return 0


# ---------------------------------------------------------------------------------------------
# Instances with shard bounds from the paper's programs (WP-N10d). The bound of a shard range is
# either
#   * the sum of the values that `cluster/bounds/bounds.py` (copies of the paper's routines) prints
#     for the pieces of the range (lines `BOUND TERM GRID a b bits value count seconds` in the files
#     of the folder `bounds`), times (1 - s) minus an absolute floor `a` for a lower term and times
#     (1 + s) plus `a` for the upper bound J (source `bounds`; `s` and `a` per term from the
#     regression of WP-N10d, lean_work/wp/WP-N10d.md; a larger `s` for the shards that meet a band
#     of pieces, `band`), or
#   * the value of the Lean check itself on the range, evaluated in native code (lines
#     `TERM GRID a b bits flag ms double` of the `eval` command in WORK/NAME.<term>.eval.log or in
#     the files of the folder `evals`), moved outward by the relative 10^-9 as WP-N10c does.
# An evaluation line of exactly a cut range takes precedence over the bound files, so a shard that
# fails with a bound of the paper's program is repaired by `eval NAME --terms T --ranges a:b` and
# `write NAME`. The slots T2 and T3 use the checks of WP-N12a (`T2Ring.rangeFloat`, levels) and
# WP-N12b (`T3B.blockFloat`, rows of squares) with source `eval` (or `empty`: the empty family,
# bound 0). The rounding is outward in every case (frac_bits). The cut of a term is a list of
# ranges (`cut`: the file CUTS/<name>.cut, lines `k a b seconds`, or a list); for a lower term the
# ranges whose bound is not positive are left out at the ends and joined to the previous range
# inside. The combination proves each term's check family in chunks of CHUNK shards, so that a term
# with about 1,000 shards elaborates (the single `interval_cases` of WP-N10c's blocks stops at
# about 200 shards). Commands: eval, status, write [--fake], stub, comb, install.
# ---------------------------------------------------------------------------------------------

KINDS.update({
    'MQC': {'code': 'MQC', 'imp': 'TSPCheck.Lower.MbarQuick',
            'check': 'TSPCheck.Mbar.rangeQuickCut', 'sound': 'WP_N8c.MCells_of_rangesQuickCut',
            'upper': False, 'role': 'M', 'prop': 'Proposition 8.32 (`prop:Mcells`)',
            'unit': 'first squares', 'cert': 'TSPConstant.Cert.MbarQuickSound'},
    'T2R': {'code': 'T2R', 'imp': 'TSPCheck.Lower.T2Ring', 'check': 'TSPCheck.T2Ring.rangeFloat',
            'sound': 'T2Cells_of_rangesRingFloat', 'upper': False, 'role': 'T2',
            'prop': 'Proposition 8.12 (`prop:cells2`)', 'unit': 'levels',
            'cert': 'TSPConstant.Cert.T2RingSound'},
    'T3B': {'code': 'T3B', 'imp': 'TSPCheck.Lower.T3B', 'check': 'TSPCheck.T3B.blockFloat',
            'sound': 'T3Cells_of_blocksFloatB', 'upper': False, 'role': 'T3',
            'prop': 'Proposition 8.18 (`prop:cells3`)', 'unit': 'rows of squares',
            'cert': 'TSPConstant.Cert.T3BSound'},
})

# the code of a term in the lines of cluster/bounds/bounds.py and of the `eval` command
BOUND_CODE = {'JF': 'J', 'TF': 'T', 'AF': 'A', 'MQC': 'M', 'WF': 'W', 'T2R': 'T2', 'T3B': 'T3'}
LEAN_SLACK = F(1, 10 ** 9)
CHUNK = 64
# the paper's values (paper/bhh_values.tex), used as fake bounds for a stub test
PAPER = {'J': F('0.5876787417'), 'T': F('0.0176846692'), 'T2': F('0.0059144067'),
         'T3': F('0.0014543150'), 'A': F('0.0005335768'), 'M': F('0.0011358506'),
         'W': F('0.0002438361')}
EVAL3_MODS = ['TSPCheck.Lower.JFast', 'TSPCheck.Lower.TFast', 'TSPCheck.Lower.GapFast.Float',
              'TSPCheck.Lower.MbarQuick', 'TSPCheck.Lower.WFast', 'TSPCheck.Lower.T2Ring',
              'TSPCheck.Lower.T3B']

V3_INSTANCES = {
    'ci0650p': {
        'lib': 'TSPShardsSmall',
        'work': os.path.join('scratch', 'WP-N10d'),
        'bounds': os.path.join('scratch', 'WP-N10d', 'ci_bounds'),
        'target': (650, 1000),
        'ns': 'TSPConstant.WP_N10d',
        'about': 'the CI instance of WP-N10d (bounds from the paper\'s programs, small grids)',
        'terms': [
            {'kind': 'JF', 'name': 'PB0650.J', 'grid': (3072, 2048), 'label': 'J 3,072 × 2,048',
             'source': 'bounds', 'slack': F(1, 10 ** 8), 'floor': F(1, 10 ** 30),
             'cut': [(0, 1536), (1536, 3072)]},
            {'kind': 'TF', 'name': 'PB0650.T', 'grid': ('1/50', '21/20', '11/2', '10223/10000', 5,
                                                       4, '1/50'),
             'label': 'T-a', 'source': 'bounds', 'slack': F(1, 10 ** 6), 'floor': F(1, 10 ** 12),
             'cut': [(0, 30), (30, 57)]},
            {'kind': 'T2R', 'name': 'PB0650.T2', 'grid': (4, '1/20', '23/40', '1/50', 192),
             'label': 'T2 h = 2^-4 (WP-N12a)', 'source': 'eval', 'cut': [(2, 8), (8, 13)]},
            {'kind': 'T3B', 'name': 'PB0650.T3', 'grid': (4, '1/20', '1/2', '1/200', '1/25', 12),
             'label': 'T3 h = 2^-4 (WP-N12b)', 'source': 'eval', 'cut': [(32, 104), (104, 176)]},
            {'kind': 'AF', 'name': 'PB0650.A', 'grid': (4, 40, 44, 48, 6, 20, 30, '7:128'),
             'label': 'gap h = 2^-6, slices 0 to 19', 'source': 'bounds',
             'slack': F(1, 10 ** 5), 'floor': F(1, 10 ** 15),
             'cut': [(0, 1760 * 10), (1760 * 10, 1760 * 20)], 'unit_scale': 1760},
            {'kind': 'MQC', 'name': 'PB0650.M', 'grid': (3, 3, '1/50', 15, '1/25', 400), 'bmin': 1,
             'label': 'M h = 2^-3, 15 levels, θ = 0.04', 'source': 'bounds',
             'slack': F(1, 10 ** 4), 'floor': F(1, 10 ** 20), 'band': (0, 16, F(1, 100)),
             'cut': [(0, 40), (40, 112)]},
            {'kind': 'WF', 'name': 'PB0650.W', 'grid': (10, 2, 2, '3/25', '103/100', 2),
             'label': 'W n = 10', 'source': 'bounds', 'slack': F(1, 10 ** 5),
             'floor': F(1, 10 ** 20), 'cut': [(0, 100)]},
        ],
        'files': {'data': os.path.join('scratch', 'WP-N10d', 'ci0650p_Comb.lean')},
        'audit_theorems': ['TSPConstant.WP_N10d.ci0650p_eventually',
                           'TSPConstant.WP_N10d.ci0650p_lower'],
    },
    'm06656': {
        'lib': 'TSPShards',
        'work': os.path.join('scratch', 'WP-N10d'),
        'bounds': os.path.join('..', 'lean_work', 'wp', 'WP-N10d_files', 'bounds'),
        'evals': os.path.join('..', 'lean_work', 'wp', 'WP-N10d_files', 'evals'),
        'cuts': os.path.join('..', 'lean_work', 'wp', 'WP-N10d_files', 'cuts'),
        'target': (6656, 10000),
        'ns': 'TSPConstant.WP_N10d',
        'about': 'the instance 0.6656 of Theorem 8.49 at the paper\'s grids (WP-N10d)',
        'terms': [
            {'kind': 'JF', 'name': 'JF393216', 'grid': (393216, 262144),
             'label': 'J 393,216 × 262,144', 'source': 'bounds', 'slack': F(1, 10 ** 8),
             'floor': F(1, 10 ** 30), 'cut': 'file'},
            {'kind': 'TF', 'name': 'TFf', 'grid': ('3/4000', '1001/1000', '11/2', '100049/100000',
                                                   9, 8, '1/800'),
             'label': 'T-f', 'source': 'bounds', 'slack': F(1, 10 ** 6), 'floor': F(1, 10 ** 12),
             'cut': 'file'},
            {'kind': 'T2R', 'name': 'T2Rh10', 'grid': (10, '1/1600', '23/40', '1/50', 192),
             'label': 'T2 h = 2^-10 (WP-N12a)', 'source': 'eval', 'cut': 'file'},
            {'kind': 'T3B', 'name': 'T3Bh9', 'grid': (9, '1/800', '1/2', '1/200', '1/25', 48),
             'label': 'T3 h = 2^-9 (WP-N12b)', 'source': 'eval', 'cut': 'file'},
            {'kind': 'AF', 'name': 'Ah8', 'grid': (4, 40, 44, 48, 8, 20, 30, '10:32;9:48;8:119'),
             'label': 'gap h = 2^-8', 'source': 'bounds', 'slack': F(1, 10 ** 5),
             'floor': F(1, 10 ** 15), 'cut': 'file', 'unit_scale': 1760},
            {'kind': 'MQC', 'name': 'MQh6', 'grid': (6, 3, '1/200', 60, '1/200', 50), 'bmin': 8,
             'label': 'M h = 2^-6, 60 levels, θ = 0.005, bins 8 to 50', 'source': 'bounds',
             'slack': F(1, 10 ** 4), 'floor': F(1, 10 ** 20), 'band': (0, 1024, F(1, 100)),
             'cut': 'file',
             # Repair of 10 Dec 2026: the shards of these ranges failed in the final job
             # bhh-lean-lower-06656 (the Lean check is below the paper's program there); they keep
             # their ranges and numbers with the bound 0 (WP-N10d.md, "Repair of 10 December").
             'zero': [(1026, 1029), (1029, 1032), (1032, 1035), (1035, 1038), (1038, 1041),
                      (1153, 1156), (1156, 1159), (1159, 1162), (1162, 1165), (1165, 1168),
                      (1284, 1287), (1287, 1290), (1290, 1293), (1414, 1417), (1417, 1420),
                      (1541, 1544)]},
            {'kind': 'WF', 'name': 'Wn200', 'grid': (200, 2, 2, '2/25', '203/200', '5/2'),
             'label': 'W n = 200, q = s = 2', 'source': 'bounds', 'slack': F(1, 10 ** 5),
             'floor': F(1, 10 ** 20), 'cut': 'file'},
        ],
        'den': '10 ^ 4',
        'files': {'imports': 'TSPMain/Lower.lean', 'data': 'TSPMain/Lower.lean',
                  'audit': 'TSPMain/Audit.lean'},
        'audit_theorems': ['TSPMain.expectedTourLength_ge_06656', 'TSPMain.bhh_lower_bound'],
    },
}

ROLES3 = ['J', 'T', 'T2', 'T3', 'A', 'M', 'W']
BOUND_RE = re.compile(r'^BOUND (\S+) (\S+) (\d+) (\d+) (\d+) (\S+) (\d+) (\S+)( sub=\S+)?$')

EVAL3_LEAN = HEADER + """import TSPCheck.Lower.JFast
import TSPCheck.Lower.TFast
import TSPCheck.Lower.GapFast.Float
import TSPCheck.Lower.MbarQuick
import TSPCheck.Lower.WFast
import TSPCheck.Lower.T2Ring
import TSPCheck.Lower.T3B

/-!
# Evaluation of shard ranges with the checks of WP-N10d's instances

Written by `scripts/gen_shards.py` (WP-N10d); run as
`scripts/check.sh <dynlibs> --run FILE TERM GRID P DEADLINE a₀ b₀ a₁ b₁ ...`. Terms and values:
`J` (`J.rowsValFast`), `T` (`T.rangeValFast`), `A` (`GapFast.blockValFloat` over all levels),
`M` (`Mbar.rangeValQuickCut`; the last grid field is `nBins;bMin`), `W` (`WFast.rangeVal`), `T2`
(`T2Ring.rangeValFloat`, levels) and `T3` (`T3B.blockValFloat`, rows of squares). `GRID` lists the
fields of the grid separated by commas (the levels of a gap grid as `n:m` separated by `;`). The
ranges `[aᵢ, bᵢ)` are evaluated `P` at a time in parallel tasks; no new group starts after
`DEADLINE` milliseconds. One output line per range: term, grid, `a`, `b`, the bit pattern of the
value, the flag, the time in milliseconds and the double.
-/

open TSPCheck

/-- `a` or `a/b` as a rational number. -/
def parseRat (s : String) : Option Rat :=
  match s.splitOn "/" with
  | [a] => a.toInt?.map fun n => (n : Rat)
  | [a, b] => do
      let n ← a.toInt?
      let d ← b.toNat?
      if d = 0 then none else some (mkRat n d)
  | _ => none

/-- Pairs of natural numbers. -/
def parsePairs : List String → Option (List (Nat × Nat))
  | [] => some []
  | a :: b :: r => do
      let x ← a.toNat?
      let y ← b.toNat?
      let t ← parsePairs r
      pure ((x, y) :: t)
  | _ => none

/-- Levels of a gap grid, `n:m` pairs separated by `;`. -/
def parseLevels (s : String) : Option (List (Nat × Nat)) :=
  (s.splitOn ";").mapM fun p =>
    match p.splitOn ":" with
    | [a, b] => do pure (← a.toNat?, ← b.toNat?)
    | _ => none

/-- The value function of a term on a grid. -/
def mkF (term : String) (gs : List String) : Option (Nat → Nat → Float × Bool) :=
  match term, gs with
  | "J", [m, k] => do
      let g : JGrid := ⟨← m.toNat?, ← k.toNat?⟩
      pure fun a b => J.rowsValFast g a b
  | "T", [w1, r, ze, zs, hf, hc, d] => do
      let g : TGrid := ⟨← parseRat w1, ← parseRat r, ← parseRat ze, ← parseRat zs, ← hf.toNat?,
        ← hc.toNat?, ← parseRat d⟩
      pure fun a b => T.rangeValFast g a b
  | "A", [ce, na, nb, ns, h, e, t, lv] => do
      let g : GapGrid := ⟨← ce.toNat?, ← na.toNat?, ← nb.toNat?, ← ns.toNat?, ← h.toNat?,
        ← e.toNat?, ← t.toNat?, ← parseLevels lv⟩
      pure fun a b => GapFast.blockValFloat g a b 0 (Gap.nlev g)
  | "M", [h, s, w, nl, th, nbm] =>
      match nbm.splitOn ";" with
      | [nb, bm] => do
          let g : MbarGrid := ⟨← h.toNat?, ← s.toNat?, ← parseRat w, ← nl.toNat?, ← parseRat th,
            ← nb.toNat?⟩
          let bMin ← bm.toNat?
          pure fun a b => Mbar.rangeValQuickCut g bMin a b
      | _ => none
  | "W", [n, q, s, r0, r, re] => do
      let g : WGrid := ⟨← n.toNat?, ← q.toNat?, ← s.toNat?, ← parseRat r0, ← parseRat r,
        ← parseRat re⟩
      pure fun a b => WFast.rangeVal g a b
  | "T2", [h, w, ze, d, n] => do
      let g : T2Grid := ⟨← h.toNat?, ← parseRat w, ← parseRat ze, ← parseRat d, ← n.toNat?⟩
      pure fun a b => T2Ring.rangeValFloat g a b
  | "T3", [h, w, ze, dt, d, n] => do
      let g : T3Grid := ⟨← h.toNat?, ← parseRat w, ← parseRat ze, ← parseRat dt, ← parseRat d,
        ← n.toNat?⟩
      pure fun a b => T3B.blockValFloat g a b
  | _, _ => none

/-- Evaluate one range and time it. -/
def runPiece (f : Nat → Nat → Float × Bool) (a b : Nat) :
    IO (Nat × Nat × Float × Bool × Nat) := do
  let t₀ ← IO.monoMsNow
  let v ← IO.lazyPure fun _ => f a b
  let bits := v.1.toBits.toNat
  let t₁ ← IO.monoMsNow
  pure (a, b, v.1, v.2 && bits ≥ 0, t₁ - t₀)

def main (args : List String) : IO UInt32 := do
  match args with
  | term :: grid :: par :: dl :: rest =>
      match mkF term (grid.splitOn ","), par.toNat?, dl.toNat?, parsePairs rest with
      | some f, some p, some deadline, some ps =>
          -- Up to `p` ranges run at once, each on a thread of its own (`.dedicated`, outside
          -- Lean's task pool, which ran only 9 of 12 on a 12-core cluster job). A new range starts
          -- as soon as one finishes, and each line is printed when its range finishes, so the
          -- lines come in finishing order. No range starts after the deadline.
          let start ← IO.monoMsNow
          let mut todo := ps
          let mut running : Array (Task (Except IO.Error (Nat × Nat × Float × Bool × Nat))) := #[]
          while !todo.isEmpty || !running.isEmpty do
            if (← IO.monoMsNow) - start > deadline then
              todo := []
            while running.size < max p 1 && !todo.isEmpty do
              match todo with
              | (a, b) :: more =>
                  running := running.push (← IO.asTask (prio := .dedicated) (runPiece f a b))
                  todo := more
              | [] => pure ()
            let mut keep := #[]
            for t in running do
              if ← IO.hasFinished t then
                match t.get with
                | .ok (a, b, x, ok, ms) =>
                    IO.println s!"{term} {grid} {a} {b} {x.toBits.toNat} {ok} {ms} {x}"
                    (← IO.getStdout).flush
                | .error e => IO.eprintln s!"error {e}"; return 1
              else
                keep := keep.push t
            running := keep
            if !running.isEmpty then
              IO.sleep 500
          return 0
      | _, _, _, _ => IO.eprintln "bad arguments"; return 1
  | _ => IO.eprintln "usage: TERM GRID P DEADLINE a0 b0 a1 b1 ..."; return 1
"""


def bound_grid(t):
    """The grid as cluster/bounds/bounds.py and the `eval` command print it (M with `;bMin`)."""
    g = grid_arg(t)
    return g + (';%d' % t['bmin'] if t['kind'] == 'MQC' else '')


def read_bounds(spec, t):
    """{(a, b): exact value} of the pieces of term t in the bound files (Lean units: a gap slice
    `k` of bounds.py is the range of fastCells `[s k, s (k + 1))` with s = `unit_scale`)."""
    folder = os.path.join(ROOT, spec['bounds'])
    code, grid = BOUND_CODE[t['kind']], bound_grid(t)
    sc = t.get('unit_scale', 1)
    res = {}
    if not os.path.isdir(folder):
        return res
    for fn in sorted(os.listdir(folder)):
        p = os.path.join(folder, fn)
        if not os.path.isfile(p):
            continue
        for line in open(p, encoding='utf-8', errors='replace'):
            m = BOUND_RE.match(line.strip())
            if not m or m.group(1) != code or m.group(2) != grid or m.group(9):
                continue
            key = (int(m.group(3)) * sc, int(m.group(4)) * sc)
            v = sbits_frac(int(m.group(5)))
            if key in res and res[key] != v:
                sys.exit('%s: two different values of the piece %s in the bound files' % (
                    t['name'], key))
            res[key] = v
    return res


def eval3_path(spec, name, t):
    return os.path.join(ROOT, spec['work'], name + '.' + t['name'] + '.eval.log')


def read_evals3(spec, name, t):
    """{(a, b): (exact value, flag, ms)} of term t from the Lean evaluation lines in
    WORK/NAME.<term>.eval.log and in the files of the folder `evals` (Lean units). If a range has
    two different values (two machines), the one that is safer for the bound is kept."""
    code, grid = BOUND_CODE[t['kind']], bound_grid(t)
    up = KINDS[t['kind']]['upper']
    files = [eval3_path(spec, name, t)]
    if spec.get('evals') and os.path.isdir(os.path.join(ROOT, spec['evals'])):
        folder = os.path.join(ROOT, spec['evals'])
        files += [os.path.join(folder, f) for f in sorted(os.listdir(folder))]
    res = {}
    for p in files:
        if not os.path.isfile(p):
            continue
        for line in open(p, encoding='utf-8', errors='replace'):
            m = LINE2_RE.match(line.strip())
            if not m or m.group(1) != code or m.group(2) != grid:
                continue
            key = (int(m.group(3)), int(m.group(4)))
            new = (sbits_frac(int(m.group(5))), m.group(6) == 'true', int(m.group(7)))
            if key in res:
                old = res[key]
                worse = (new[0] > old[0]) if up else (new[0] < old[0])
                new = (new[0] if worse else old[0], new[1] and old[1], max(new[2], old[2]))
            res[key] = new
    return res


def cut3(spec, t):
    """The shard ranges of term t: a list in the spec or the file CUTS/<name>.cut."""
    if t['cut'] == 'file':
        p = os.path.join(ROOT, spec['cuts'], t['name'] + '.cut')
        if not os.path.exists(p):
            sys.exit('%s: no cut file %s' % (t['name'], p))
        out = []
        for line in open(p, encoding='utf-8'):
            f = line.split()
            if f and not f[0].startswith('#'):
                out.append((int(f[1]), int(f[2])))
        return out
    return list(t['cut'])


def cut_seconds3(spec, t):
    """{(a, b): estimated seconds} from the cut file (empty for a cut given as a list)."""
    if t['cut'] != 'file':
        return {}
    out = {}
    for line in open(os.path.join(ROOT, spec['cuts'], t['name'] + '.cut'), encoding='utf-8'):
        f = line.split()
        if len(f) >= 4 and not f[0].startswith('#'):
            out[(int(f[1]), int(f[2]))] = float(f[3])
    return out


def slack3(t, a, b):
    s = t['slack']
    if 'band' in t and a < t['band'][1] and b > t['band'][0]:
        s = max(s, t['band'][2])
    return s


def shards3(spec, name, t, fake=None):
    """[(a, b, bits, P, src)] of a term: the cut ranges with their bounds, from the Lean evaluation
    of the range (src `lean`) or from the bound files (src `py`); with `fake`, the value `fake`
    spread evenly over the ranges, for a stub test."""
    cuts = cut3(spec, t)
    up = KINDS[t['kind']]['upper']
    assert all(cuts[i][1] == cuts[i + 1][0] for i in range(len(cuts) - 1)), 'cut not consecutive'
    if fake is not None:
        tot = sum(b - a for a, b in cuts)
        src = 'lean' if t['source'] == 'eval' else 'py'
        vals = [(a, b, fake * (b - a) / tot, src) for a, b in cuts]
    else:
        ev = read_evals3(spec, name, t)
        pcs = read_bounds(spec, t) if t['source'] == 'bounds' else {}
        starts = {}
        for (a, b), v in pcs.items():
            starts.setdefault(a, []).append((b, v))
        vals, missing, bad = [], [], []
        for a, b in cuts:
            if (a, b) in ev:
                v, ok, _ = ev[(a, b)]
                if not ok:
                    bad.append((a, b))
                vals.append((a, b, v, 'lean'))
                continue
            if t['source'] != 'bounds':
                missing.append((a, b))
                continue
            x, s = a, F(0)
            while x < b:
                nxt = [q for q in starts.get(x, []) if q[0] <= b]
                if not nxt:
                    missing.append((x, b))
                    break
                q = max(nxt)
                s += q[1]
                x = q[0]
            vals.append((a, b, s, 'py'))
        if bad:
            sys.exit('%s: flag false in the evaluation of %d ranges, first %s' % (
                t['name'], len(bad), bad[0]))
        if missing:
            sys.exit('%s: %d shard ranges without a complete set of pieces or an evaluation, '
                     'first %s' % (t['name'], len(missing), missing[0]))
        if up:
            assert cuts[0][0] == 0 and cuts[-1][1] == t['grid'][0], 'the J cut must cover all rows'

    def bound(a, b, p, src):
        if src == 'lean':
            if up:
                return p * (1 + LEAN_SLACK)
            return p * (1 - LEAN_SLACK) if p > 0 else p
        s = slack3(t, a, b)
        return p * (1 + s) + t['floor'] if up else p * (1 - s) - t['floor']

    if not up:
        # ranges whose bound is not positive: left out at the ends, joined to the previous range
        # (or the next one at the start) inside, until every bound is positive
        while vals and bound(*vals[0]) <= 0:
            vals = vals[1:]
        while vals and bound(*vals[-1]) <= 0:
            vals = vals[:-1]
        i = 1
        while i < len(vals):
            if bound(*vals[i]) <= 0:
                a0, _, p0, s0 = vals[i - 1]
                _, b1, p1, s1 = vals[i]
                vals[i - 1:i + 1] = [(a0, b1, p0 + p1, 'lean' if s0 == s1 == 'lean' else 'py')]
            else:
                i += 1
    zero = set(t.get('zero', ()))
    if zero:
        # ranges with the bound 0 (lower terms only): each must be a range of the final cut
        assert not up and zero <= {(a, b) for a, b, _, _ in vals}, 'zero ranges not in the cut'
    return [(a, b, 0, p, 'zero') if (a, b) in zero else
            (a, b, frac_bits(bound(a, b, p, src), up), p, src) for a, b, p, src in vals]


def shard_module3(spec, t, k, n, sh):
    kd = KINDS[t['kind']]
    mod, thm = shard_names2(spec, t, k, n)
    a, b, w, p, src = sh
    rel = 'at most' if kd['upper'] else 'at least'
    if src == 'lean':
        how = ('the value of the same check on this range, evaluated in native code (`scripts/'
               'gen_shards.py eval`), moved %s by the relative 10^-9 and rounded %s to a double' % (
                   'up' if kd['upper'] else 'down', 'upward' if kd['upper'] else 'downward'))
    elif src == 'zero':
        how = ('0: the bound from the paper\'s program failed on this range in the final job '
               'bhh-lean-lower-06656 (6 to 10 December 2026), so the range keeps the bound 0 '
               '(`lean_work/wp/WP-N10d.md`, "Repair of 10 December 2026")')
    else:
        s = slack3(t, a, b)
        how = ('the value of the paper\'s program on the same cells (`cluster/bounds/bounds.py`), '
               '%s, rounded %s to a double' % (
                   ('times 1 + %s plus %s' if kd['upper'] else 'times 1 - %s minus %s') % (
                       fmt_e(s), fmt_e(t['floor'])), 'upward' if kd['upper'] else 'downward'))
    doc = ('# Shard %d of %d of the %s check on %s\n\n'
           'Generated by `scripts/gen_shards.py` (WP-N10d) for %s; do not edit. One '
           '`native_decide` of the monomorphic `Float` check `%s` over the %s `%d ≤ i < %d` '
           '(%s): their part of the cell sum is %s the double with the bit pattern `%d`, about '
           '%s. The bound is %s.' % (
               k, n, kd['role'], t['label'], spec['about'], kd['check'], kd['unit'], a, b,
               kd['prop'], rel, w, fmt_num(bits_frac(w), 15), how))
    body = '\n'.join(wrap_doc(doc))
    src_text = (HEADER + 'import %s\n\n/-!\n%s\n-/\n\n' % (kd['imp'], body) +
                docstring('Shard %d of the %s check on %s: %s %d to %d.' % (
                    k, kd['role'], t['label'], kd['unit'], a, b - 1)) + '\n' +
                'theorem %s :\n    %s := by\n  native_decide\n' % (thm, check_expr(t, a, b, w)))
    return mod, thm, src_text


def fmt_e(x):
    """`1/10^k` as `10^-k`, other fractions as decimals."""
    if x.numerator == 1 and 10 ** (len(str(x.denominator)) - 1) == x.denominator:
        return '10^-%d' % (len(str(x.denominator)) - 1)
    return fmt_num(x, 12)


def empty_block(p, t):
    """The slot of a term without shards: the empty family, bound 0 (WP-N11's theorems, which
    `TSPConstant.Cert.Lower` imports)."""
    kd = KINDS[t['kind']]
    r = kd['role']
    struct = {'T2': 'T2Cells', 'T3': 'T3Cells'}[r]
    old = {'T2': 'T2Cells_of_rangesFloat', 'T3': 'T3Cells_of_rangesFloat'}[r]
    g = {'T2': '⟨4, 1/20, 23/40, 1/50, 192⟩', 'T3': '⟨4, 1/20, 1/2, 1/200, 1/25, 12⟩'}[r]
    return f"""
{docstring('The %s slot of `%s`: no shard (the empty family of cells, bound 0); it takes the '
           'shards of `%s` (%s) when their bounds exist.' % (r, p, kd['check'], t['label']))}
theorem {p}_{r} : ∃ C : {struct} kappa0 c0, (0 : ℝ) / 10 ^ {DEC} ≤ C.value := by
  obtain ⟨C, hC⟩ := {old} {g} 0 (fun _ => 0) (fun _ => (0 : Float))
    monotone_const (fun k hk => absurd hk (Nat.not_lt_zero k))
  exact ⟨C, by simpa using hC⟩
""", 0


def fit(head, body, width=100):
    """`head body` on one line if it fits in `width` characters, else `body` on the next line,
    indented by four spaces."""
    if len(head) + 1 + len(body) <= width:
        return head + ' ' + body
    return head + '\n    ' + body


def term_block3(p, t, sh, thms):
    """Lean text of one term: the lists of cuts and bounds, monotonicity, the checks of the shards
    in chunks of CHUNK, the sum and the bound. Long lists get a larger recursion depth and
    heartbeat budget (at most 4,000,000, check A2)."""
    kd = KINDS[t['kind']]
    r = kd['role']
    K = len(sh)
    cuts = [s[0] for s in sh] + [sh[-1][1]]
    ws = [s[2] for s in sh]
    N = sum(bits_frac(w) for w in ws) * TWO1075
    assert N.denominator == 1
    N = N.numerator
    A = dec_round(F(N, TWO1075), kd['upper'])
    big = K > CHUNK
    opt = 'set_option maxRecDepth 100000 in\n' if big else ''
    optH = ('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 4000000 in\n'
            if big else '')
    g = grid_lean2(t)
    if kd['upper']:
        sum_stmt = ('∑ k ∈ Finset.range %d, WP_N11.fval (%sB%s k) ≤ (%d : ℝ) / 10 ^ %d'
                    % (K, p, r, A, DEC))
        sum_lemma = 'sum_fval_le'
    else:
        sum_stmt = ('(%d : ℝ) / 10 ^ %d ≤ ∑ k ∈ Finset.range %d, WP_N11.fval (%sB%s k)'
                    % (A, DEC, K, p, r))
        sum_lemma = 'sum_fval_ge'

    def chk(idx):
        i1 = '(%s + 1)' % idx
        if t['kind'] == 'AF':
            return ('%s %s (%sCut%s %s) (%sCut%s %s) 0 (TSPCheck.Gap.nlev %s) (%sB%s %s) = true'
                    % (kd['check'], g, p, r, idx, p, r, i1, g, p, r, idx))
        return '%s %s (%sCut%s %s) (%sCut%s %s) (%sB%s %s) = true' % (
            kd['check'], g, p, r, idx, p, r, i1, p, r, idx)

    s = f"""{opt}{docstring('Cuts of the %s shards of `%s` (%s on %s).' % (r, p, kd['prop'], t['label']))}
def {p}Cuts{r} : List ℕ :=
{lean_list(cuts)}

{docstring('The cut function of the %s shards of `%s`.' % (r, p))}
def {p}Cut{r} (k : ℕ) : ℕ :=
  List.getD {p}Cuts{r} k {cuts[-1]}

{opt}{docstring('Bounds of the %s shards of `%s`, as bit patterns of doubles.' % (r, p))}
def {p}Bits{r} : List UInt64 :=
{lean_list(ws)}

{docstring('The bounds of the %s shards of `%s` as doubles.' % (r, p))}
def {p}B{r} (k : ℕ) : Float :=
  Float.ofBits (List.getD {p}Bits{r} k 0)

{optH}{docstring('The cuts of the %s shards of `%s` are monotone.' % (r, p))}
theorem {p}Cut{r}_mono : Monotone {p}Cut{r} :=
  WP_N10.monotone_getD _ _ (List.isChain_iff_pairwise.mp (by decide +kernel)) (by decide +kernel)

{docstring('The check of shard `k` of the %s shards of `%s`.' % (r, p))}
def {p}P{r} (k : ℕ) : Prop :=
{wrap_call(chk('k'), '  ')}
"""
    if not big:
        cases = '\n'.join('  · exact %s' % th for th in thms)
        s += f"""
{docstring(('The %s shard of `%s` passes.' % (r, p)) if K == 1 else
           ('The %d %s shards of `%s` pass.' % (K, r, p)))}
theorem {p}_h{r} : ∀ k < {K}, {p}P{r} k := by
  intro k hk
  interval_cases k
{cases}
"""
    else:
        starts = list(range(0, K, CHUNK))
        for c, m in enumerate(starts):
            n = min(CHUNK, K - m)
            cases = '\n'.join('  · exact %s' % th for th in thms[m:m + n])
            arg = 'k' if m == 0 else '(%d + k)' % m
            s += f"""
{opt}{docstring('The %s shards %d to %d of `%s` pass.' % (r, m, m + n - 1, p))}
theorem {p}_h{r}_{c} : ∀ k < {n}, {p}P{r} {arg} := by
  intro k hk
  interval_cases k
{cases}
"""
        haves = []
        acc = min(CHUNK, K)
        for c in range(1, len(starts)):
            n = min(CHUNK, K - starts[c])
            prev = '%s_h%s_0' % (p, r) if c == 1 else 'h%d' % (c - 1)
            haves.append(wrap_call('have h%d := %s_ltAdd (P := %sP%s) (m := %d) (n := %d) %s %s_h%s_%d'
                                   % (c, p, p, r, acc, n, prev, p, r, c), '  '))
            acc += n
        assert acc == K
        s += f"""
{docstring('The %d %s shards of `%s` pass (the %d chunks joined).' % (K, r, p, len(starts)))}
theorem {p}_h{r} : ∀ k < {K}, {p}P{r} k := by
{chr(10).join(haves)}
  exact h{len(starts) - 1}
"""
    s += f"""
{optH}{docstring('The sum of the %s bounds of `%s` is %s `%s / 10^%d` (exact in natural numbers).'
           % (r, p, 'at most' if kd['upper'] else 'at least', A, DEC))}
theorem {p}_sum{r} :
    {sum_stmt} :=
  {sum_lemma} _ _ (fun _ => rfl) {K} rfl (by decide +kernel) _ _
    (by decide +kernel)
"""
    call = wrap_call('%s %s %s %sCut%s %sB%s%s %sCut%s_mono %s_h%s' % (
        kd['sound'], g, K, p, r, p, r, ' (by norm_num) rfl rfl' if r == 'J' else '', p, r, p, r),
        '    ')
    if r == 'J':
        s += f"""
{docstring('The J bound of `%s` (%s with Lemma 5.2).' % (p, kd['prop']))}
{fit('theorem %s_J :' % p, 'J_def kappa0 c0 ≤ (%d : ℝ) / 10 ^ %d + 1 / 10 ^ 20 := by' % (A, DEC))}
  have h :=
{call}
  linarith [{p}_sumJ]
"""
    elif r == 'W':
        s += f"""
{docstring('The W bound of `%s` (%s).' % (p, kd['prop']))}
{fit('theorem %s_W :' % p, '(%d : ℝ) / 10 ^ %d ≤ W_def kappa0 c0 :=' % (A, DEC))}
  le_trans {p}_sumW (
{call})
"""
    else:
        struct = {'T': 'TCells', 'T2': 'T2Cells', 'T3': 'T3Cells', 'A': 'GapData',
                  'M': 'MCells'}[r]
        s += f"""
{docstring('The %s bound of `%s` (%s).' % (r, p, kd['prop']))}
{fit('theorem %s_%s :' % (p, r), '∃ C : %s kappa0 c0, (%d : ℝ) / 10 ^ %d ≤ C.value := by' % (struct, A, DEC))}
  obtain ⟨C, hC⟩ :=
{call}
  exact ⟨C, le_trans {p}_sum{r} hC⟩
"""
    return s, A


def lt_add_block(p):
    return f"""
{docstring('Two families of checks joined: `∀ k < m` and `∀ k < n` shifted by `m` give `∀ k < m + n` '
           '(the chunks of the shard checks of `%s`).' % p)}
theorem {p}_ltAdd {{P : ℕ → Prop}} {{m n : ℕ}} (h1 : ∀ k < m, P k) (h2 : ∀ k < n, P (m + k)) :
    ∀ k < m + n, P k := by
  intro k hk
  rcases Nat.lt_or_ge k m with h | h
  · exact h1 k h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact h2 j (by omega)
"""


def cmd_status3(args):
    spec = V3_INSTANCES[args.name]
    for t in spec['terms']:
        src = t['source']
        line = '%-3s %-10s %-7s' % (KINDS[t['kind']]['role'], t['name'], src)
        if src == 'empty':
            print(line)
            continue
        try:
            cuts = cut3(spec, t)
        except SystemExit as e:
            print(line + ' ' + str(e))
            continue
        ev = read_evals3(spec, args.name, t)
        have = [c for c in cuts if c in ev]
        line += ' %5d shard ranges, %5d evaluated in Lean (%.0f s)' % (
            len(cuts), len(have), sum(ev[c][2] for c in have) / 1000.0)
        if src == 'bounds':
            pcs = read_bounds(spec, t)
            v = sum(pcs.values(), F(0))
            line += ', %6d pieces of the paper\'s program, value %.12e' % (len(pcs), float(v))
        print(line)
    return 0


def sel_terms3(args, spec):
    if args.terms and args.terms != 'J,T':
        want = args.terms.split(',')
        return [t for t in spec['terms'] if t['name'] in want or
                KINDS[t['kind']]['role'] in want]
    return [t for t in spec['terms'] if t['source'] == 'eval']


def cmd_eval3(args):
    """Evaluate the cut ranges of the selected terms (default: the terms with source `eval`) with
    the checks themselves in native code; `--ranges a:b,...` restricts to these cut ranges."""
    spec = V3_INSTANCES[args.name]
    evalf = os.path.join(spec['work'], 'Eval3.lean')
    with open(os.path.join(ROOT, evalf), 'w', encoding='utf-8') as f:
        f.write(EVAL3_LEAN)
    libdir = os.path.join('.lake', 'build', 'lib', 'lean')
    libs = []
    for mod in module_order(EVAL3_MODS):
        pth = os.path.join(libdir, 'TSPConstant_' + mod.replace('.', '_') + '.dylib')
        if not os.path.exists(os.path.join(ROOT, pth)):
            sys.exit('missing %s: build the module first (scripts/build.sh %s:dynlib)' % (pth, mod))
        libs.append('--load-dynlib=' + pth)
    want = None
    if args.ranges:
        want = {tuple(int(x) for x in q.split(':')) for q in args.ranges.split(',')}
    start = time.time()
    calls = 0
    for t in sel_terms3(args, spec):
        if t['source'] == 'empty':
            continue
        done = read_evals3(spec, args.name, t)
        todo = [c for c in cut3(spec, t) if c not in done and (want is None or c in want)]
        known = [v[2] for v in done.values()]
        while todo:
            est = (sum(known) / len(known) / 1000.0) if known else args.est
            left = args.budget - (time.time() - start)
            if left < est * 1.2 + 30:
                print('budget reached; %s: %d ranges left' % (t['name'], len(todo)))
                return 0
            call = min(args.call, left - 30)
            n = max(args.par, int(call / max(est, 0.01)) * args.par)
            group, todo = todo[:n], todo[n:]
            dl = int(max(0.0, call - est) * 1000)
            targs = [BOUND_CODE[t['kind']], bound_grid(t), str(args.par), str(dl)]
            for a, b in group:
                targs += [str(a), str(b)]
            cmd = ['./scripts/check.sh'] + libs + ['--run', evalf] + targs
            r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
            lines = [l.strip() for l in r.stdout.splitlines() if LINE2_RE.match(l.strip())]
            with open(eval3_path(spec, args.name, t), 'a', encoding='utf-8') as f:
                for l in lines:
                    f.write(l + '\n')
            calls += 1
            if r.returncode != 0:
                print('call failed (exit %d):\n%s\n%s' % (r.returncode, r.stdout, r.stderr))
                return 1
            got = {(int(l.split()[2]), int(l.split()[3])) for l in lines}
            todo = [c for c in group if c not in got] + todo
            for l in lines:
                known.append(int(l.split()[6]))
            if not lines:
                print('no range finished in one call; raise --call')
                return 1
    print('all selected ranges evaluated (%d calls, %.0f s)' % (calls, time.time() - start))
    return 0


def cmd_write3(args):
    spec = V3_INSTANCES[args.name]
    p = args.name
    terms = spec['terms']
    roles = [KINDS[t['kind']]['role'] for t in terms]
    assert roles == ROLES3, roles
    fake = getattr(args, 'fake', False)
    sh, vals, blocks_txt, Ns, mods, axioms = {}, {}, [], {}, [], []
    rows = ['| Term | Shard | Module | Range | Bound | Value of the range | Source | Slack |',
            '|---|---|---|---|---|---|---|---|']
    cert, targets = [], []
    for t in terms:
        kd = KINDS[t['kind']]
        r = kd['role']
        if kd.get('cert') and kd['cert'] not in cert and t['source'] != 'empty':
            cert.append(kd['cert'])
        if t['source'] == 'empty':
            txt, N = empty_block(p, t)
            blocks_txt.append(txt)
            Ns[r] = N
            vals[r] = F(0)
            continue
        sh[t['name']] = shards3(spec, p, t, PAPER[r] if fake else None)
        secs = cut_seconds3(spec, t)
        n = len(sh[t['name']])
        thms = []
        for k, s in enumerate(sh[t['name']]):
            mod, thm, src = shard_module3(spec, t, k, n, s)
            if not fake:
                path = os.path.join(ROOT, *mod.split('.')) + '.lean'
                os.makedirs(os.path.dirname(path), exist_ok=True)
                if not (os.path.exists(path) and open(path, encoding='utf-8').read() == src):
                    with open(path, 'w', encoding='utf-8') as f:
                        f.write(src)
            mods.append(mod)
            thms.append(thm)
            axioms.append(thm + '._native.native_decide.ax_1_1')
            est = sum(v for (a, b), v in secs.items() if s[0] <= a and b <= s[1])
            targets.append((est, mod))
            rows.append('| %s | %d | `%s` | %d-%d | %s | %s | %s | %s |' % (
                r, k, mod, s[0], s[1] - 1, fmt_num(bits_frac(s[2]), 15), fmt_num(s[3], 15),
                {'lean': 'Lean', 'zero': 'none (bound 0)'}.get(s[4], 'paper'),
                {'lean': '10^-9', 'zero': '-'}.get(s[4]) or fmt_e(slack3(t, s[0], s[1]))))
        txt, N = term_block3(p, t, [(a, b, w, 0) for a, b, w, _, _ in sh[t['name']]], thms)
        blocks_txt.append(txt)
        Ns[r] = N
        vals[r] = F(N, 10 ** DEC)
    B = F(15, 8) * KAPPA0 + C0 - (vals['J'] + F(1, 10 ** 20)) / 2 + sum(
        vals[r] for r in ROLES3 if r != 'J')
    tval = F(*spec['target'])
    if B < tval and not fake:
        sys.exit('B = %s is below the target %s' % (fmt_num(B), fmt_num(tval)))
    tn, td = spec['target']
    dn = spec.get('den', str(td))
    hyps = ' '.join('%s_%s' % (p, r) for r in ROLES3)
    terms_txt = ' +\n        '.join('(%d : ℝ) / 10 ^ %d' % (Ns[r], DEC) for r in ROLES3 if r != 'J')
    data = ('namespace %s\n\nopen TSPCheck TSPConstant.WP_N10c\n' % spec['ns'] + lt_add_block(p) +
            '\n'.join(blocks_txt) + f"""
{docstring('The constant of `%s` (Theorem 8.49 with the bounds of the shards): `%d / %d ≤ 15/8 κ₀ + '
           'c₀ - (J + 10^-20)/2 + ...`, which gives `B = %s`.' % (p, tn, td, fmt_num(B, 10)))}
theorem {p}_value : ({tn} : ℝ) / {dn} ≤ 15 / 8 * kappa0 + c0 -
    (({Ns['J']} : ℝ) / 10 ^ {DEC} + 1 / 10 ^ 20) / 2 +
      ({terms_txt}) := by
  norm_num [kappa0, c0]

{docstring('Eventual form of `%s`: `%d / %d - ε ≤ E L_n / √n` for all large `n`, from the shards '
           'by `eventually_lower_B5_of_bounds`.' % (p, tn, td))}
theorem {p}_eventually : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
    ({tn} : ℝ) / {dn} - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n :=
{wrap_call('WP_N10c.eventually_lower_B5_of_bounds %s (by linarith [%s_value])' % (hyps, p), '  ')}

{docstring('L form of `%s`: `%d / %d ≤ β` for every BHH constant `β`, from the eventual form.'
           % (p, tn, td))}
theorem {p}_lower (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : ({tn} : ℝ) / {dn} ≤ β :=
  BHHBounds.le_of_eventually_expectedTourLength hβ {p}_eventually

end {spec['ns']}""")
    std = ['propext', 'Classical.choice', 'Quot.sound']
    ax = sorted(std + axioms, key=name_key)
    audit = []
    for th in spec['audit_theorems']:
        msg = "info: '%s' depends on axioms: [%s]" % (th, ', '.join(ax))
        audit.append('%s\n#guard_msgs (whitespace := lax) in\n#print axioms %s' % (
            wrap_info('/-- ' + msg + ' -/', 100), th))
    blocks = {'imports': '\n'.join('import ' + m for m in cert + mods), 'data': data,
              'audit': '\n\n'.join(audit), 'proof': '%s.%s_eventually' % (spec['ns'], p),
              'shards': '\n'.join('import ' + m for m in mods), 'cert': cert}
    stem = p + ('_fake' if fake else '')
    with open(os.path.join(ROOT, spec['work'], stem + '.blocks.json'), 'w', encoding='utf-8') as f:
        json.dump(blocks, f, ensure_ascii=False, indent=1)
    # a pilot list for a first cluster run: per term the shards at the quantiles 0, 1/4, 1/2, 3/4, 1,
    # and five shards of each region with a measured deficit of the Lean check (M: the band; T: the
    # levels 40 to 90)
    pilot = []
    for t in terms:
        if t['source'] == 'empty':
            continue
        n = len(sh[t['name']])
        names = [shard_names2(spec, t, k, n)[0] for k in range(n)]
        idx = {round(q * (n - 1) / 4) for q in range(5)}
        region = []
        if 'band' in t:
            region = [k for k, s in enumerate(sh[t['name']]) if s[0] < t['band'][1]]
        if t['kind'] == 'TF':
            region = [k for k, s in enumerate(sh[t['name']]) if s[0] < 90 and s[1] > 40]
        if region:
            idx |= {region[round(q * (len(region) - 1) / 4)] for q in range(5)}
        pilot += [names[k] for k in sorted(idx)]
    with open(os.path.join(ROOT, spec['work'], stem + '_pilot.txt'), 'w', encoding='utf-8') as f:
        f.write('\n'.join(pilot) + '\n')
    # the lake targets of the shards, longest estimated evaluation first (seconds on the Mac)
    with open(os.path.join(ROOT, spec['work'], stem + '_targets.txt'), 'w', encoding='utf-8') as f:
        for est, mod in sorted(targets, key=lambda x: (-x[0], x[1])):
            f.write('%s %.0f\n' % (mod, est))
    if fake:
        stubs = []
        for t in terms:
            if t['source'] == 'empty':
                continue
            n = len(sh[t['name']])
            for k, s in enumerate(sh[t['name']]):
                src = shard_module3(spec, t, k, n, s)[2]
                i = src.index('theorem ')
                stubs.append(src[i:].replace(':= by\n  native_decide', ':= by\n  sorry'))
        out = ('import TSPConstant.Cert.Lower\n%s\n\n/-! Stub test of the combination of `%s` with '
               'fake bounds (the paper\'s values spread over the shard ranges), written by '
               '`scripts/gen_shards.py write %s --fake` (WP-N10d). -/\n\n%s\n%s\n' % (
                   '\n'.join('import ' + c for c in cert), p, p, '\n'.join(stubs), data))
        path = os.path.join(ROOT, spec['work'], p + '_FakeStub.lean')
        with open(path, 'w', encoding='utf-8') as f:
            f.write(out)
        print('wrote', os.path.relpath(path, ROOT), '(%d shards)' % len(axioms))
    summ = ['# Shards of `%s`%s' % (p, ' (fake bounds)' if fake else ''), '',
            'B = %s, target %s, margin %.3e.' % (fmt_num(B, 10), fmt_num(tval, 4),
                                                 float(B - tval)), '']
    for t in terms:
        r = KINDS[t['kind']]['role']
        if t['source'] == 'empty':
            summ.append('%s (%s): slot without shards, bound 0.' % (r, t['label']))
        else:
            P = sum(s[3] for s in sh[t['name']])
            nl = sum(1 for s in sh[t['name']] if s[4] == 'lean')
            summ.append('%s (%s): bound %s from the range values %s, %d shards (%d with Lean '
                        'values).' % (r, t['label'], fmt_num(vals[r], 13), fmt_num(P, 13),
                                      len(sh[t['name']]), nl))
    summ += [''] + rows
    with open(os.path.join(ROOT, spec['work'], stem + '.summary.md'), 'w', encoding='utf-8') as f:
        f.write('\n'.join(summ) + '\n')
    print('\n'.join(summ[:4 + len(terms)]))
    return 0


def cmd_stub3(args):
    spec = V3_INSTANCES[args.name]
    blocks = json.load(open(os.path.join(ROOT, spec['work'], args.name + '.blocks.json'),
                            encoding='utf-8'))
    stubs = []
    for line in blocks['shards'].split('\n'):
        if not line:
            continue
        path = os.path.join(ROOT, *line.split()[1].split('.')) + '.lean'
        src = open(path, encoding='utf-8').read()
        i = src.index('theorem ')
        stubs.append(src[i:].replace(':= by\n  native_decide', ':= by\n  sorry'))
    out = ('import TSPConstant.Cert.Lower\n%s\n\n/-! Stub test of the combination of `%s`, written '
           'by `scripts/gen_shards.py stub` (WP-N10d): the shard statements with `sorry`. -/\n\n'
           '%s\n%s\n' % ('\n'.join('import ' + c for c in blocks['cert']), args.name,
                         '\n'.join(stubs), blocks['data']))
    path = os.path.join(ROOT, spec['work'], args.name + '_Stub.lean')
    with open(path, 'w', encoding='utf-8') as f:
        f.write(out)
    print('wrote', os.path.relpath(path, ROOT))
    return 0


def cmd_comb3(args):
    """WORK/NAME_Comb.lean: the shard modules imported and combined (after they are built)."""
    spec = V3_INSTANCES[args.name]
    blocks = json.load(open(os.path.join(ROOT, spec['work'], args.name + '.blocks.json'),
                            encoding='utf-8'))
    out = (HEADER + 'import TSPConstant.Cert.Lower\n%s\n\n/-! The instance `%s` from its built '
           'shards, written by\n`scripts/gen_shards.py comb` (WP-N10d). -/\n\n%s\n\n%s\n' % (
               blocks['imports'], args.name, blocks['data'], blocks['audit']))
    path = os.path.join(ROOT, spec['work'], args.name + '_Comb.lean')
    with open(path, 'w', encoding='utf-8') as f:
        f.write(out)
    print('wrote', os.path.relpath(path, ROOT))
    return 0


def cmd_install3(args):
    spec = V3_INSTANCES[args.name]
    blocks = json.load(open(os.path.join(ROOT, spec['work'], args.name + '.blocks.json'),
                            encoding='utf-8'))
    for part, rel in spec['files'].items():
        replace_marked(os.path.join(ROOT, rel), args.name, part, blocks[part])
    try:
        replace_marked(os.path.join(ROOT, spec['files']['data']), args.name, 'proof',
                       '  exact ' + blocks['proof'])
    except SystemExit:
        print('no marker `gen_shards %s proof` in %s; the proof block was not written' % (
            args.name, spec['files']['data']))
    print('installed %s into %s' % (args.name, ', '.join(sorted(set(spec['files'].values())))))
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('command', choices=['eval', 'status', 'write', 'stub', 'install', 'comb'])
    ap.add_argument('name', choices=sorted(INSTANCES) + sorted(V2_INSTANCES) + sorted(V3_INSTANCES))
    ap.add_argument('--budget', type=float, default=1080.0)
    ap.add_argument('--terms', default='J,T')
    ap.add_argument('--work', default=os.path.join('scratch', 'WP-N10'))
    ap.add_argument('--par', type=int, default=1)
    ap.add_argument('--call', type=float, default=420.0)
    ap.add_argument('--est', type=float, default=30.0)
    ap.add_argument('--fake', action='store_true')
    ap.add_argument('--ranges', default='')
    args = ap.parse_args()
    if args.name in V3_INSTANCES:
        return {'eval': cmd_eval3, 'status': cmd_status3, 'write': cmd_write3, 'stub': cmd_stub3,
                'comb': cmd_comb3, 'install': cmd_install3}[args.command](args)
    if args.name in V2_INSTANCES:
        return {'eval': cmd_eval2, 'status': cmd_status2, 'write': cmd_write2,
                'stub': cmd_stub2, 'install': cmd_install2}[args.command](args)
    return {'eval': cmd_eval, 'status': cmd_status, 'write': cmd_write, 'stub': cmd_stub,
            'install': cmd_install}[args.command](args)


if __name__ == '__main__':
    sys.exit(main())
