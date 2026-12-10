#!/bin/zsh
# Acceptance check A2 of BLUEPRINT.md Section 7.1 for the files of one package.
# Usage: scripts/check_forbidden.sh FILE.lean ...   (from the folder lean/)
# Reports, outside comments and string literals: sorry, admit, stop, axiom, partial, unsafe,
# implemented_by, extern, `maxHeartbeats 0`, a `maxHeartbeats` above 4000000, debug.skipKernelTC,
# and in files under TSPCheck/ also while and repeat (they elaborate to `repeatM`, an
# `@[implemented_by]` wrapper of a `partial def`). Exit status 1 if anything is found.
cd "${0:A:h}/.." || exit 1
exec python3 -I - "$@" <<'PY'
import re, sys

def strip(src):
    """Replace comments and string literals by spaces, keeping line numbers."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        c = src[i]
        if depth == 0 and src.startswith('--', i):
            j = src.find('\n', i)
            j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j; continue
        if src.startswith('/-', i):
            depth += 1; out.append('  '); i += 2; continue
        if depth > 0 and src.startswith('-/', i):
            depth -= 1; out.append('  '); i += 2; continue
        if depth > 0:
            out.append('\n' if c == '\n' else ' '); i += 1; continue
        if c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            seg = src[i:j + 1]
            out.append(''.join('\n' if ch == '\n' else ' ' for ch in seg)); i = j + 1; continue
        out.append(c); i += 1
    return ''.join(out)

common = [
    (r'\bsorry\b', 'sorry'), (r'\badmit\b', 'admit'), (r'^\s*stop\b', 'stop'),
    (r'^\s*(private\s+|protected\s+)?axiom\b', 'axiom'), (r'\bpartial\b', 'partial'),
    (r'\bunsafe\b', 'unsafe'), (r'implemented_by', 'implemented_by'), (r'@\[\s*extern', 'extern'),
    (r'debug\.skipKernelTC', 'debug.skipKernelTC'),
]
check = [(r'\bwhile\b', 'while'), (r'\brepeat\b', 'repeat')]
bad = 0
for path in sys.argv[1:]:
    try:
        text = strip(open(path, encoding='utf-8').read())
    except OSError as e:
        print(f'{path}: cannot read ({e})'); bad += 1; continue
    pats = common + (check if path.startswith('TSPCheck/') or '/TSPCheck/' in path else [])
    for ln, line in enumerate(text.split('\n'), 1):
        for pat, name in pats:
            if re.search(pat, line):
                print(f'{path}:{ln}: {name}: {line.strip()}'); bad += 1
        m = re.search(r'maxHeartbeats\s+(\d+)', line)
        if m and (int(m.group(1)) == 0 or int(m.group(1)) > 4000000):
            print(f'{path}:{ln}: maxHeartbeats {m.group(1)}'); bad += 1
print(f'{len(sys.argv) - 1} files checked, {bad} findings')
sys.exit(1 if bad else 0)
PY
