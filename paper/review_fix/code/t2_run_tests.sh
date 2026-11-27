#!/bin/zsh
# Task 2 (lower-computations F5): rerun the T_3 area and cell tests against the final cert files.
# The copies in t2_tests differ from explore/j2_impl only in the import path.  One process at a time.
D="<project>/paper/review_fix/code"
cd "$D/t2_tests" || exit 1
export PYTHONDONTWRITEBYTECODE=1 NUMBA_CACHE_DIR="$D/numba_cache" NUMBA_NUM_THREADS=2 OMP_NUM_THREADS=2
run() {
  local name=$1; shift
  echo "=== python3 $* | start $(date '+%Y-%m-%d %H:%M:%S')" > "$D/t2_$name.log"
  local t0=$(date +%s)
  nice -n 15 python3 "$@" >> "$D/t2_$name.log" 2>&1
  local rc=$?
  echo "=== exit code $rc after $(( $(date +%s) - t0 )) s | end $(date '+%Y-%m-%d %H:%M:%S')" >> "$D/t2_$name.log"
}
run test_u3_areas test_u3_areas.py
run test_u3_cell_k0.5_c0 test_u3_cell.py 0.5 0 2500 7
run test_u3_cell_k0.52_c-0.03 test_u3_cell.py 0.52 -0.03 2500 8
run test_u3_cell_k0.545_c-0.08 test_u3_cell.py 0.545 -0.08 2500 9
echo "all four runs finished $(date '+%Y-%m-%d %H:%M:%S')" > "$D/t2_done.txt"
