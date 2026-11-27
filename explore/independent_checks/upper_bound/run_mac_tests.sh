#!/bin/bash
# run_mac_tests.sh  (independent check of the upper bound)
# All tests of the checker on the Mac, one process at a time, with nice -n 15 and two threads.
# Logs go to logs/; the saved tables in tables/ are deleted by the scripts after use.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
export NUMBA_NUM_THREADS=2 OMP_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
export NUMBA_CACHE_DIR="${NUMBA_CACHE_DIR:-$HERE/tables/numba_cache}"
PY="nice -n 15 python3 -B"
mkdir -p logs tables
stamp() { date '+%Y-%m-%dT%H:%M:%S'; }
echo "start $(stamp)" > logs/run_mac_tests.log
run() { echo "=== $* | $(stamp)" >> logs/run_mac_tests.log; "$@"; echo "=== exit $? | $(stamp)" >> logs/run_mac_tests.log; }

run $PY test_enclosures.py 3000 11 > logs/test_enclosures.log 2>&1
run $PY automaton_check.py > logs/automaton_counts.log 2>&1
for g in "5 6 8 3 12" "5 2 4 3 12" "5 2 8 3 12" "5 3 4 3 12" "5 3 8 3 24" "5 4 6 3 24"; do
  run $PY test_moments.py $g >> logs/test_moments.log 2>&1
done
run $PY compare_order.py ../../../upper/spur_final 2 1 2 2 3 2 3 3 4 2 4 3 4 4 5 1 5 2 5 3 5 4 5 5 > logs/compare_order.log 2>&1
run $PY test_cost_tables.py 5 2 4 3 12 5 --engine --max-entries 200 > logs/test_cost_tables_2x4.log 2>&1
run $PY test_cost_tables.py 5 3 8 3 24 4 --engine --max-entries 160 > logs/test_cost_tables_w4_3x8.log 2>&1
run $PY test_cost_tables.py 5 2 8 3 12 5 --engine --max-entries 200 > logs/test_cost_tables_2x8.log 2>&1
run $PY test_cost_tables.py 5 6 8 3 12 5 --engine --max-entries 120 > logs/test_cost_tables_6x8.log 2>&1
run $PY test_spur_check.py 5 2 4 2 2 1 0.1 0.01 256 --engine --rows 8 > logs/test_spur_check_2x4.log 2>&1
run $PY test_spur_check.py 5 3 8 2 2 1 0.2 0.01 256 --engine --rows 10 > logs/test_spur_check_w4_3x8.log 2>&1
run $PY test_spur_check.py 5 6 8 2 2 1 0.1 0.01 256 --engine --rows 14 > logs/test_spur_check_6x8.log 2>&1
for c in w5_2x4_ke1 w5_2x4_ke2 w5_3x4_ke1 w5_3x4_ke2 w4_3x8_ke2 w4_4x6_ke2 w5_3x4_d3e2 w3_4x6_d2; do
  run $PY test_vs_engine.py $c --perstate --lower >> logs/test_vs_engine_stdout.log 2>&1
done
run $PY test_vs_engine.py w5_2x8_ke2_f4 --lower >> logs/test_vs_engine_stdout.log 2>&1
for c in w5_2x4_ke2 w5_3x4_ke1 w4_3x8_ke2 w5_3x4_d3e2; do
  run $PY test_substitution.py $c >> logs/test_substitution_stdout.log 2>&1
done
run $PY test_substitution.py w5_2x8_ke2_f4 --maxonly >> logs/test_substitution_stdout.log 2>&1
run $PY test_negative.py > logs/test_negative_stdout.log 2>&1
run $PY time_prod.py 0.004 > logs/time_prod.log 2>&1
rm -rf "$NUMBA_CACHE_DIR/jobtest" && mkdir -p "$NUMBA_CACHE_DIR/jobtest"
run $PY test_job_locally.py bhh_ub_s5_check.nomad "$NUMBA_CACHE_DIR/jobtest" > logs/test_job_locally.log 2>&1
echo "end $(stamp)" >> logs/run_mac_tests.log
