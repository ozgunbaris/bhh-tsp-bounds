#!/bin/zsh
# Build Lake targets (default targets when none are given) through scripts/build.sh and list the
# declarations that use `sorry`, one line per site, with the count per file and in total.
# Usage: scripts/sorry_report.sh [targets...]   (from the folder lean/)
cd "${0:A:h}/.." || exit 1
log=$(mktemp -t sorry_report)
./scripts/build.sh "$@" > "$log" 2>&1
st=$?
grep "declaration uses \`sorry\`" "$log" | sed 's/^warning: //; s/: declaration uses.*//' | sort -u \
  > "$log.sites"
cut -d: -f1 "$log.sites" | sort | uniq -c
echo "total: $(wc -l < "$log.sites" | tr -d ' ') declarations with sorry; build exit status $st"
rm -f "$log" "$log.sites"
exit $st
