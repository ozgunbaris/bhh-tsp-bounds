#!/bin/bash
# check/job_repro.sh JOBFILE TMPDIR: unpack the job's sources into TMPDIR, run each of its commands on 2 x 4 there
# (same options, Ng 2 Ny 4) with a numba cache inside TMPDIR, and print the result lines.
set -e
HERE="$(cd "$(dirname "$0")/.." && pwd)"
JOB=$1; OUT=$2
python3 -B "$HERE/check/job_repro.py" "$JOB" "$OUT" > "$OUT.cmds"
cd "$OUT"
while IFS= read -r line; do
  ARGS=()
  while IFS= read -r a; do ARGS+=("$a"); done < <(python3 -c 'import json,sys; [print(x) for x in json.loads(sys.argv[1])]' "$line")
  echo "command: ${ARGS[*]}"
  NUMBA_CACHE_DIR="$OUT/numba_cache" NUMBA_NUM_THREADS="${NTHREADS:-2}" PYTHONDONTWRITEBYTECODE=1 nice -n 5 python3 -B "${ARGS[@]}" < /dev/null | tr ' ' '\n' | grep -E "^(tag|Ng|Ny|LY|r|subspan|tailspan|g_verified|verify_match)=" | tr '\n' ' '; echo
done < "$OUT.cmds"
