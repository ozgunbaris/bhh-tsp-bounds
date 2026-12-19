#!/usr/bin/env python3
"""Hashes of the frozen definitions of lean2 (see FROZEN.md); task S0, 8 December 2026, extended by
task F1, 9 December 2026.

Usage (from any folder; Python only, no Lean; the script imports no other file of lean2, because the
cluster jobs run it from their archive):
  python3 -I scripts/frozen_check.py           all checks below; exit 1 if one fails
  python3 -I scripts/frozen_check.py --table   print the rows of the tables of FROZEN.md
  python3 -I scripts/frozen_check.py --proto   compare every definition of the split modules with
                                               the prototype in ../lean_plan/proto (task S0 test)

Checks (FROZEN.md Section 1):
 1. Definitions. Text of a definition: from its first line (attributes and keyword; the doc comment
    is excluded) to the line before the next line that starts in column 0, trailing blank lines
    dropped. Its hash is the sha256 of that text (UTF-8, lines joined by a newline, no final
    newline) and must equal FROZEN.md Section 2. For `certifyU2` only the call of the check is
    frozen: the table argument `(<sweep> S lay sweeps tasks).1` is replaced by
    `(SWEEP S lay sweeps tasks).1` before hashing.
 2. Files (task F1). `Layout.lean` and `Check.lean` must equal their sha256 in FROZEN.md Section 3,
    and a Section 3 hash other than the freeze of task S0 must appear (first 16 hex digits) in a
    row of the change record, Section 4. A new declaration in one of these files can change the
    meaning of an unchanged frozen text (review R2, mutation MC10: a `def stateSumS` in
    `Check.lean` shadows the phase-1 `stateSumS`). In `Sweep.lean`, which may change, the
    commands before `certifyU2` other than declarations must be exactly the pinned import,
    namespace and open commands, because they decide which constants the names in `certifyU2`
    denote.
 3. Shadowing (task F1). No declaration of a lean2 library source may have a name whose last
    component is an identifier of a frozen definition text, unless it is that frozen definition.
 4. Forbidden text (task F1 extended it from TSPCheck2 and TSPConstant2 to every library source:
    the trees of lakefile.toml, their root files and the program root U2Diag.lean), comments
    removed: `implemented_by`, `extern`, `unsafe`, `attribute [...]` commands, attributes other
    than `inline`, `simp` and `reducible`, the commands `notation`, `infix`, `infixl`, `infixr`,
    `prefix`, `postfix`, `macro`, `macro_rules`, `syntax`, `elab`, `elab_rules`, `export`,
    `initialize`, `builtin_initialize`, and `set_option` with an option outside `maxRecDepth`,
    `maxHeartbeats` and `pp.*`. These can change the compiled code that `native_decide` runs, or
    the meaning of a name, without changing the text of a frozen definition. The script also
    fails if lakefile.toml names a library or program that it does not scan.
Exit code 0 when every check passes, 1 otherwise.
"""
import hashlib
import os
import re
import sys

L2 = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PROTO = os.path.join(os.path.dirname(L2), "lean_plan", "proto")

FROZEN = [
    ("TSPCheck2/Upper/Layout.lean",
     ["Layout", "Layout.rel", "Layout.size", "rflY", "lposGo", "lpos", "storedAt"]),
    ("TSPCheck2/Upper/Check.lean",
     ["gatherT", "gatherAB", "gatherNext", "checkFU", "checkCfgU", "checkHiU", "checkLU",
      "checkParU", "residFU", "residLU", "residAllU"]),
    ("TSPCheck2/Upper/Sweep.lean", ["certifyU2"]),
]
# files whose every byte is frozen (check 2), with their hash at the freeze of task S0
PINNED_FILES = {
    "TSPCheck2/Upper/Layout.lean": "5d565ba1a26d5bdb115fa127bb48bce1206485ad00a33a10e01caa1b51e7689f",
    "TSPCheck2/Upper/Check.lean": "d93331c4c07a4647390394ee4388054d509344772a9057d0e3d0f4fae44a9a56",
}
# the commands of Sweep.lean before `def certifyU2`, other than declarations (check 2)
SWEEP_FILE = "TSPCheck2/Upper/Sweep.lean"
SWEEP_PREFIX = ["import TSPCheck2.Upper.Check", "namespace TSPCheck2.Upper", "open TSPCheck.Upper"]
# library trees of lakefile.toml and the root of the program u2diag (check 4)
LIB_TREES = ["TSPCheck2", "TSPConstant2", "TSPShardsSmall2", "TSPMainSmall2", "TSPAudit2",
             "TSPShards2", "TSPMain2", "TSPDiag2"]
EXE_ROOTS = ["U2Diag"]

SWEEP_ARG = re.compile(r"\((\w+) S lay sweeps tasks\)\.1")
DECL = re.compile(r"^(?:@\[[^\]]*\]\s+)?(?:private\s+|protected\s+)?"
                  r"(def|abbrev|structure|theorem|lemma|instance|inductive)\s+([^\s(:{\[]+)")
# every declaration form, also indented (check 3)
ANY_DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
                      r"(?:def|abbrev|structure|class|theorem|lemma|instance|inductive|opaque|axiom)\s+"
                      r"([^\s(:{\[]+)", re.M)
IDENT = re.compile(r"[A-Za-z_Ͱ-Ͽ][A-Za-z0-9_'!?Ͱ-Ͽ]*"
                   r"(?:\.[A-Za-z_Ͱ-Ͽ][A-Za-z0-9_'!?Ͱ-Ͽ]*)*")
FORBIDDEN_WORDS = re.compile(r"\b(implemented_by|extern|unsafe)\b")
FORBIDDEN_CMDS = re.compile(r"^\s*(attribute\s*\[|(?:local\s+|scoped\s+)?(notation|infix|infixl|infixr|prefix|postfix|"
                            r"macro|macro_rules|syntax|elab|elab_rules|export|initialize|builtin_initialize)\b)",
                            re.M)
ATTR = re.compile(r"@\[([^\]]*)\]")
ALLOWED_ATTRS = {"inline", "simp", "reducible"}
SET_OPTION = re.compile(r"\bset_option\s+([A-Za-z_][A-Za-z0-9_.]*)")
ALLOWED_OPTION = re.compile(r"^(maxRecDepth|maxHeartbeats|pp\..+)$")


def strip_comments(src):
    """Remove `--` line comments and nested `/- ... -/` block comments (doc comments included);
    string literals are kept. The function of scripts/vendor_phase1.py (copied, because the cluster
    jobs run this script without the other scripts), except that the line breaks inside a block
    comment are kept, so that line numbers stay those of the file."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and src.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            if src[i] == '\n':
                out.append('\n')
            i += 1
        elif src.startswith('--', i):
            j = src.find('\n', i)
            i = n if j < 0 else j
        elif src.startswith('"', i):
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            out.append(src[i:j + 1])
            i = j + 1
        else:
            out.append(src[i])
            i += 1
    return ''.join(out)


def decls(path):
    """name -> (first line number, last line number, text) for the top-level declarations of a
    Lean file."""
    t = open(path, encoding="utf-8").read().split("\n")
    out = {}
    for i, s in enumerate(t):
        m = DECL.match(s)
        if not m:
            continue
        j = i + 1
        while j < len(t) and (t[j] == "" or t[j][0] in " \t"):
            j += 1
        blk = t[i:j]
        while blk and blk[-1] == "":
            blk.pop()
        out[m.group(2)] = (i + 1, i + len(blk), "\n".join(blk))
    return out


def frozen_text(name, text):
    return SWEEP_ARG.sub("(SWEEP S lay sweeps tasks).1", text) if name == "certifyU2" else text


def sha(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def file_sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def current():
    rows = []
    for rel, names in FROZEN:
        d = decls(os.path.join(L2, rel))
        for n in names:
            if n not in d:
                rows.append((n, rel, None, None, None, None))
                continue
            a, b, text = d[n]
            rows.append((n, rel, a, b, sha(frozen_text(n, text)), text))
    return rows


def library_files():
    """Relative paths of every library source: the trees, their root files, the program roots."""
    files = [r + ".lean" for r in EXE_ROOTS if os.path.exists(os.path.join(L2, r + ".lean"))]
    for t in LIB_TREES:
        if os.path.exists(os.path.join(L2, t + ".lean")):
            files.append(t + ".lean")
        for dp, dn, fs in os.walk(os.path.join(L2, t)):
            dn.sort()
            files += [os.path.relpath(os.path.join(dp, f), L2) for f in sorted(fs) if f.endswith(".lean")]
    return files


def lakefile_targets():
    """(library names, program roots) of lakefile.toml, read line by line (no TOML module)."""
    libs, roots, sect = [], [], None
    for line in open(os.path.join(L2, "lakefile.toml"), encoding="utf-8"):
        s = line.strip()
        if s.startswith("[["):
            sect = s
            continue
        m = re.match(r'^(name|root)\s*=\s*"([^"]+)"', s)
        if not m:
            continue
        if sect == "[[lean_lib]]" and m.group(1) == "name":
            libs.append(m.group(2))
        if sect == "[[lean_exe]]" and m.group(1) == "root":
            roots.append(m.group(2))
    return libs, roots


def table():
    for n, rel, a, b, h, _ in current():
        print(f"| `{n}` | `{rel}` | {a}-{b} | `{h}` |")
    print()
    for rel, _ in FROZEN:
        print(f"| `{rel}` | `{file_sha(os.path.join(L2, rel))}` |")


def check():
    fz = open(os.path.join(L2, "FROZEN.md"), encoding="utf-8").read()
    want = {}
    for line in fz.split("\n"):
        m = re.match(r"^\|\s*`([^`]+)`\s*\|.*`([0-9a-f]{64})`\s*\|\s*$", line)
        if m:
            want[m.group(1)] = m.group(2)
    record = fz.split("## 4. Change record", 1)[1] if "## 4. Change record" in fz else ""
    rows = current()

    # 1. definitions
    bad = 0
    for n, rel, a, b, h, _ in rows:
        w = want.get(n)
        if h is None:
            print(f"MISSING  {n} in {rel}"); bad += 1
        elif w is None:
            print(f"NO ENTRY {n} in FROZEN.md"); bad += 1
        elif w != h:
            print(f"CHANGED  {n} ({rel}:{a}-{b}): {h} != FROZEN.md {w}"); bad += 1
        else:
            print(f"ok       {n} ({rel}:{a}-{b})")

    # 2. files
    badf = 0
    for rel, _ in FROZEN:
        h = file_sha(os.path.join(L2, rel))
        w = want.get(rel)
        if rel in PINNED_FILES:
            if w != h:
                print(f"FILE CHANGED {rel}: {h} != FROZEN.md Section 3 {w}; a change of this file needs a "
                      f"change-record row and its new hash in Section 3")
                badf += 1
            elif w != PINNED_FILES[rel] and w[:16] not in record:
                print(f"NO RECORD {rel}: the Section 3 hash {w[:16]} differs from the freeze of task S0 and "
                      f"appears in no row of the change record")
                badf += 1
            else:
                print(f"file     {rel}: {h} (same as FROZEN.md)")
        else:
            note = "same as FROZEN.md" if w == h else "differs from FROZEN.md; allowed, this file is not pinned"
            print(f"file     {rel}: {h} ({note})")
    lines = strip_comments(open(os.path.join(L2, SWEEP_FILE), encoding="utf-8").read()).split("\n")
    pre = []
    for s in lines:
        if re.match(r"^(?:@\[[^\]]*\]\s*)?def certifyU2\b", s):
            break
        if s.strip() and s[0] not in " \t" and not ANY_DECL.match(s):
            pre.append(s.rstrip())
    if pre != SWEEP_PREFIX:
        print(f"SWEEP COMMANDS {SWEEP_FILE}: the commands before certifyU2 are {pre}, pinned {SWEEP_PREFIX}")
        badf += 1

    # 3. shadowing
    files = library_files()
    frozen_names = {n for n, *_ in rows}
    tokens = set()
    for n, rel, a, b, h, text in rows:
        if text is not None:
            for m in IDENT.findall(strip_comments(frozen_text(n, text))):
                tokens.update(m.split("."))
    ndecl, shadow = 0, 0
    for rel in files:
        src = strip_comments(open(os.path.join(L2, rel), encoding="utf-8").read())
        for m in ANY_DECL.finditer(src):
            ndecl += 1
            name = m.group(1)
            if name in frozen_names and rel == dict((x, r) for r, xs in FROZEN for x in xs)[name]:
                continue
            if name.split(".")[-1] in tokens:
                k = src[:m.start()].count("\n") + 1
                print(f"SHADOW   {rel}:{k}: declaration {name} has the name of an identifier of a frozen definition")
                shadow += 1

    # 4. forbidden text
    hits = 0
    libs, roots = lakefile_targets()
    for t in libs:
        if t not in LIB_TREES:
            print(f"UNSCANNED library {t} of lakefile.toml"); hits += 1
    for r in roots:
        if r not in EXE_ROOTS:
            print(f"UNSCANNED program root {r} of lakefile.toml"); hits += 1
    for rel in files:
        src = strip_comments(open(os.path.join(L2, rel), encoding="utf-8").read())
        for k, s in enumerate(src.split("\n"), 1):
            why = []
            if FORBIDDEN_WORDS.search(s):
                why.append("implemented_by, extern or unsafe")
            if FORBIDDEN_CMDS.search(s):
                why.append("command")
            for m in ATTR.finditer(s):
                names = [x.strip().split()[0] for x in m.group(1).split(",") if x.strip()]
                if any(x not in ALLOWED_ATTRS for x in names):
                    why.append("attribute " + m.group(0))
            for m in SET_OPTION.finditer(s):
                if not ALLOWED_OPTION.match(m.group(1)):
                    why.append("option " + m.group(1))
            if why:
                print(f"FORBIDDEN {rel}:{k}: {s.strip()} ({'; '.join(why)})")
                hits += 1

    ok = bad == 0 and badf == 0 and shadow == 0 and hits == 0
    print("frozen definitions: " + (f"all {len(rows)} unchanged" if bad == 0 else f"{bad} problem(s)"))
    print("frozen files: " + ("Layout.lean and Check.lean equal FROZEN.md Section 3; commands of Sweep.lean "
                              "before certifyU2 as pinned" if badf == 0 else f"{badf} problem(s)"))
    print(f"declarations that shadow a name of a frozen definition: "
          + ("none" if shadow == 0 else str(shadow)) + f" ({ndecl} declarations in {len(files)} files)")
    print(f"forbidden attributes, commands and options: " + ("none" if hits == 0 else f"{hits} line(s)")
          + f" in {len(files)} files; frozen_check: " + ("pass" if ok else "FAIL"))
    return 0 if ok else 1


# Task F1 replaced the deprecated names in the proofs of Bytes.lean and Gather.lean; the prototype
# texts are compared after the same replacement.
PROTO_RENAMES = {"TSPConstant2/Upper/Bytes.lean": [("if_pos", "ite_eq_left"), ("if_neg", "ite_eq_right")],
                 "TSPConstant2/Upper/Gather.lean": [("if_pos", "ite_eq_left"), ("if_neg", "ite_eq_right")]}


def proto():
    """Every declaration of the split modules against the prototype text of the same name."""
    pairs = [
        ("TSPCheck2/Upper/Layout.lean", ["U2Proto.lean"]),
        ("TSPCheck2/Upper/Check.lean", ["U2Proto.lean"]),
        ("TSPCheck2/Upper/Sweep.lean", ["U2Proto.lean"]),
        ("TSPCheck2/Upper/Inst.lean", ["U2Proto.lean", "U2Test.lean", "U2TestF2.lean",
                                       "ShardSmall.lean", "T6T8.lean"]),
        ("TSPConstant2/Upper/Bytes.lean", ["Bytes.lean"]),
        ("TSPConstant2/Upper/Gather.lean", ["Gather.lean"]),
    ]
    rename = {"instSmall": "inst"}
    bad = 0
    seen = set()
    for rel, srcs in pairs:
        d = decls(os.path.join(L2, rel))
        p = {}
        for s in srcs:
            p.update(decls(os.path.join(PROTO, s)))
        for n, (a, b, text) in d.items():
            pn = rename.get(n, n)
            if pn not in p:
                print(f"NEW       {n} ({rel}:{a}): not in {', '.join(srcs)}")
                continue
            ptext = p[pn][2]
            if n != pn:
                ptext = ptext.replace(f"def {pn} ", f"def {n} ", 1)
            for old, new in PROTO_RENAMES.get(rel, []):
                ptext = re.sub(r"\b" + old + r"\b", new, ptext)
            same = ptext == text
            print(f"{'verbatim' if same else 'DIFFERS '}  {n} ({rel}:{a}-{b})"
                  + ("" if n == pn else f" [prototype name {pn}]"))
            bad += 0 if same else 1
            seen.add(pn)
    missing = [n for n in decls(os.path.join(PROTO, "U2Proto.lean")) if n not in seen]
    for n in missing:
        print(f"MISSING   {n} of U2Proto.lean")
    print(f"definitions differing from the prototype: {bad}; U2Proto definitions missing: {len(missing)}")
    return 0 if bad == 0 and not missing else 1


if __name__ == "__main__":
    if "--table" in sys.argv:
        table()
        sys.exit(0)
    sys.exit(proto() if "--proto" in sys.argv else check())
