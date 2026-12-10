#!/bin/zsh
# Acceptance check A6 (BLUEPRINT.md Section 7.1): compile one file like scripts/check.sh and print
# Lean's own wall time, maximum resident set and peak memory footprint (/usr/bin/time -l times the
# lean process itself, not the lock wrapper). Usage: scripts/measure.sh FILE.lean   (from lean/)
export PATH="$HOME/.elan/bin:$PATH"
cd "${0:A:h}/.." || exit 1
exec python3 -I scripts/rwlock.py shared -- nice -n 15 lake env /usr/bin/time -l lean "$@"
