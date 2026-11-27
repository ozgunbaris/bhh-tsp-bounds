#!/bin/bash
# sequential mutation runs; one process at a time
R="/Users/ozgunbaris/Documents/Northwestern/Second_Year/Bora's_problem"
cd "$R/explore/g4j_final_review"
export NUMBA_NUM_THREADS=2 OMP_NUM_THREADS=2
unset NUMBA_CACHE_DIR
for d in "$@"; do
  echo "######## $d"
  rm -rf "$d/__pycache__"
  nice -n 15 python3 indep_cells.py "$d" 300 7 stop 2>&1 | tail -3; echo "indep exit ${PIPESTATUS[0]}"
  rm -rf "$d/__pycache__"
  nice -n 15 python3 "$d/regress_g4j.py" 2>&1 | tail -3; echo "regress exit ${PIPESTATUS[0]}"
  rm -rf "$d/__pycache__"
  nice -n 15 python3 "$R/explore/g4j_final/test_cells_g4j.py" "$d" 0.54 -0.08 A 60 12 2>&1 | grep -E "FAIL|failures|exit" | head -3; echo "builderA exit ${PIPESTATUS[0]}"
  rm -rf "$d/__pycache__"
  nice -n 15 python3 "$R/explore/g4j_final/test_cells_g4j.py" "$d" 0.5 0.0 rm0 100 11 2>&1 | grep -E "FAIL|failures|exit" | head -3; echo "builderC0 exit ${PIPESTATUS[0]}"
  rm -rf "$d/__pycache__"
done
