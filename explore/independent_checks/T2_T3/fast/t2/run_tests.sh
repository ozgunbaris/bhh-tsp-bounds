#!/bin/zsh
# Runs every test of the independent T2 program on the Mac, one process at a time, and writes the logs to logs/.
# Environment of the runs: nice -n 15, NUMBA_NUM_THREADS=2, Numba cache in numba_cache/ of this folder,
# python3 -I -B (no bytecode).  Total about 50 minutes on the Mac.
# usage: zsh run_tests.sh
cd "${0:A:h}" || exit 1
export NUMBA_CACHE_DIR="$PWD/numba_cache" NUMBA_NUM_THREADS=2
P=(nice -n 15 python3 -I -B)
mkdir -p logs runs
echo "start $(date -u +%H:%M:%SZ)"
$P test_counts.py > logs/test_counts.log 2>&1; echo "test_counts exit $? $(tail -1 logs/test_counts.log)"
$P test_enclosures.py 40000 4000 > logs/test_enclosures.log 2>&1; echo "test_enclosures exit $? $(tail -1 logs/test_enclosures.log)"
$P regress_t2.py > logs/regress_t2_mac.log 2>&1; echo "regress_t2 exit $? $(tail -1 logs/regress_t2_mac.log)"
{ $P run_t2.py 0.54 -0.08 3 0.05 0.575 0.02 192 --expect 0.0026896847472482; echo "exit code $?";
  $P run_t2.py 0.54 -0.08 3 0.05 0.575 0.02 192 --expect 0.0026896847472483; echo "exit code $?"; } > logs/test_expect.log 2>&1
echo "test_expect $(grep -c 'exit code' logs/test_expect.log) runs"
$P test_prod_cells.py 100000 20261127 runs/prod_cells_100k.npz > logs/test_prod_cells_100k.log 2>&1; echo "test_prod_cells exit $?"
$P test_exact_points.py 3000 20261128 runs/exact_points_3000.jsonl > logs/test_exact_points_3000.log 2>&1; echo "test_exact_points exit $? $(tail -1 logs/test_exact_points_3000.log)"
$P run_t2.py 0.54 -0.08 9 0.000625 0.575 0.02 192 --square-slice 0:321296:256 --chunk-levels 100 --label timing-sample > logs/timing_sample_slice256.log 2>&1; echo "timing sample exit $?"
$P test_coarse_sums.py 3:0.05:0.575 4:0.0125:0.575 5:0.000625:0.575 6:0.0025:0.575 > logs/test_coarse_sums.log 2>&1; echo "test_coarse_sums exit $?"
$P test_cell_iv.py 600 20261126 runs/cell_iv_600.jsonl 40 > logs/test_cell_iv_600.log 2>&1; echo "test_cell_iv exit $? $(tail -1 logs/test_cell_iv_600.log)"
echo "end $(date -u +%H:%M:%SZ)"
