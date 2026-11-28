#!/bin/sh
# Check 1b driver: one Python process at a time, each on 50,000 inputs (gmpy2 keeps memory per call; see main()).
# Usage (in this folder): sh run_check1b.sh [N]   (default N = 10^7). Parts already written are skipped.
N=${1:-10000000}
STEP=50000
export NUMBA_NUM_THREADS=2 OMP_NUM_THREADS=2
[ -f <scratch>/option1/mpfr/check1b_inputs_$N.npz ] || nice -n 15 python3 -B check1b_gbounds.py --n $N --make-inputs || exit 1
s=0
while [ $s -lt $N ]; do
  f=$(printf "logs/check1b_parts/part_%08d.json" $s)
  if [ ! -f "$f" ]; then nice -n 15 python3 -B check1b_gbounds.py --n $N --start $s --end $((s+STEP)) || exit 1; fi
  s=$((s+STEP))
done
nice -n 15 python3 -B check1b_gbounds.py --n $N --merge
