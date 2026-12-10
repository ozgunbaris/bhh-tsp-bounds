#!/bin/zsh
# Compile one Lean file against the built library; up to three such compiles run at the same time,
# and none while scripts/build.sh writes (scripts/rwlock.py).
# Usage: scripts/check.sh [--json] FILE.lean   (from the folder lean/)
export PATH="$HOME/.elan/bin:$PATH"
cd "${0:A:h}/.." || exit 1
exec python3 -I scripts/rwlock.py shared -- nice -n 15 lake env lean "$@"
