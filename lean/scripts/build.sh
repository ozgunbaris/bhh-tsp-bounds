#!/bin/zsh
# Build Lake targets alone: waits until no compile runs, and holds the lock while it writes .olean
# files (scripts/rwlock.py). Usage: scripts/build.sh [targets...]   (from the folder lean/)
export PATH="$HOME/.elan/bin:$PATH"
cd "${0:A:h}/.." || exit 1
exec python3 -I scripts/rwlock.py exclusive -- nice -n 15 lake build "$@"
