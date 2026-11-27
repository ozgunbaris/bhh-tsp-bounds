#!/bin/zsh
# Runs the tests of the independent M program on the Mac, one process at a time, and writes the logs to logs/.
# Environment of the runs: nice -n 15, NUMBA_NUM_THREADS=4, Numba cache in numba_cache/ of this folder,
# python3 -I -B (no bytecode).  Production routines are called through their interfaces only (test_grid,
# test_prod_cells, part V2 of test_cell_ref, test_prod_sums); test_enclosures, test_sum_ref and the rest of
# test_cell_ref use no production code.
# Every test prints ALL PASS and exits with code 0, or FAIL and exits with a nonzero code.  This script prints one
# line per test with its exit code and the last line of its log, then "SUITE PASS" (exit code 0) or
# "SUITE FAIL: <tests>" (exit code 1).  Each test process runs well under 60 minutes; the suite takes about
# 75 minutes (estimate).
# usage: zsh run_tests.sh
cd "${0:A:h}" || exit 1
export NUMBA_CACHE_DIR="$PWD/numba_cache" NUMBA_NUM_THREADS=4
P=(nice -n 15 python3 -I -B)
mkdir -p logs
FAILED=()
t() {
  # t <name> <log file in logs/> <script and arguments ...>
  local name=$1 log=$2
  shift 2
  $P "$@" > "logs/$log" 2>&1
  local rc=$?
  echo "$name exit $rc $(tail -1 logs/$log | cut -c1-200)"
  if [[ $rc -ne 0 ]]; then FAILED+=($name); fi
}
echo "start $(date -u +%Y-%m-%dT%H:%M:%SZ)"
t test_enclosures test_enclosures.log test_enclosures.py 4000 20261126
t test_grid test_grid.log test_grid.py
t test_sum_ref test_sum_ref.log test_sum_ref.py full
t test_cell_ref test_cell_ref.log test_cell_ref.py 2000 20261128 20
t test_prod_cells test_prod_cells.log test_prod_cells.py 20000 20261127
t test_prod_sums_small test_prod_sums_small.log test_prod_sums.py 0.5:0.0:2:0.02:0.3:0.0:0:-1 \
   0.5:0.0:3:0.01:0.3:0.0:0:-1 0.5:0.0:4:0.02:0.3:0.0:100:160 0.5:0.0:5:0.02:0.2:0.0:700:712 \
   0.54:-0.08:2:0.02:0.3:0.02:0:-1 0.54:-0.08:3:0.02:0.3:0.02:0:-1 0.54:-0.08:4:0.02:0.3:0.04:200:240 \
   0.55:-0.12:3:0.02:0.3:0.03:0:-1 0.54:-0.08:3:0.005:0.3:0.005:0:-1 0.54:-0.08:4:0.005:0.3:0.005:0:-1 \
   0.54:-0.08:5:0.005:0.3:0.005:1600:1650
t test_prod_sums_k6_squares test_prod_sums_k6_squares.log test_prod_sums.py 0.54:-0.08:6:0.005:0.3:0.005:6500:6528 \
   0.54:-0.08:6:0.005:0.3:0.005:5500:5502 0.54:-0.08:6:0.005:0.3:0.005:4000:4001 \
   0.54:-0.08:6:0.005:0.3:0.005:2500:2501 0.54:-0.08:6:0.005:0.3:0.005:1000:1001 \
   0.54:-0.08:6:0.005:0.3:0.005:115:116 0.54:-0.08:6:0.005:0.3:0.005:0:1
t test_prod_sums_k6_more test_prod_sums_k6_more.log test_prod_sums.py 0.54:-0.08:6:0.005:0.3:0.005:799:800 \
   0.54:-0.08:6:0.005:0.3:0.005:1539:1540 0.54:-0.08:6:0.005:0.3:0.005:3875:3876 \
   0.54:-0.08:6:0.005:0.3:0.005:4603:4604 0.54:-0.08:6:0.005:0.3:0.005:6258:6259
t regress_mind regress_mind_mac.log regress_mind.py expect=03bb7518468ef97835624d4bfb460be4afc8aeac0b48aa135a6f0b6f6f1a0e4f
rm -rf logs/tmp_accept
t test_accept test_accept.log test_accept.py cluster/bhh_indep_m.nomad logs/tmp_accept
rm -rf logs/tmp_accept
echo "end $(date -u +%Y-%m-%dT%H:%M:%SZ)"
if (( ${#FAILED} )); then
  echo "SUITE FAIL: ${FAILED[*]}"
  exit 1
fi
echo "SUITE PASS"
