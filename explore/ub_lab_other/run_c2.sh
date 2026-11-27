#!/bin/zsh
cd "$(dirname "$0")"
export NUMBA_NUM_THREADS=1 OMP_NUM_THREADS=1
nice -n 15 /opt/anaconda3/bin/python3 c2_repo_grid.py late okeefe > c2_late_okeefe_w4_m1.log 2>&1
nice -n 15 /opt/anaconda3/bin/python3 c2_repo_grid.py fwd quad > c2_fwd_quad_w4_m1.log 2>&1
nice -n 15 /opt/anaconda3/bin/python3 c2_repo_grid.py late quad > c2_late_quad_w4_m1.log 2>&1
