set -u
export NUMBA_NUM_THREADS=2 OMP_NUM_THREADS=2
nice -n 15 python3 test_formula_mc.py 1000000 5 > logs/test_formula_mc.log 2>&1
nice -n 15 python3 run_grid.py 0.54 -0.08 5 5 0 0.005 1.01 5.5 0.02 --mode both --upper --label final_constants_h64 > logs/fc_h64_mine.log 2>&1
nice -n 15 python3 run_prod_grid.py 0.54 -0.08 5 0.005 1.01 5.5 0.02 1000 > logs/fc_h64_prod.log 2>&1
nice -n 15 python3 run_grid.py 0.54 -0.08 6 5 1.0 0.003 1.004 5.5 0.01 --mode paper --upper --label final_constants_split > logs/fc_split_mine.log 2>&1
nice -n 15 python3 run_prod_grid.py 0.54 -0.08 6 0.003 1.004 5.5 0.01 1000 5 1.0 > logs/fc_split_prod.log 2>&1
nice -n 15 python3 estimate_exact_gain.py 20000 3 > logs/exact_gain.log 2>&1
echo REST_DONE > logs/rest_done.flag
