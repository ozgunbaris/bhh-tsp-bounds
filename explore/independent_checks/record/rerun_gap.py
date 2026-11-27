"""Rerun of the independent gap-term program (explore/independent_checks/gap_term/run_gap.py) with its output
folders redirected into explore/independent_checks/record/rerun_gap, so that no file of gap_term changes.

usage: python3 rerun_gap.py HEXP SCHEDULE MAXLEV HFEXP TAG      (the arguments of run_gap.py)

run_gap.main() writes logs/run_<TAG>.log and results/{choice,levels,sets,result}_<TAG>.* below its module
variable HERE; this script imports run_gap unchanged and sets HERE before calling main().
Run with PYTHONDONTWRITEBYTECODE=1 and NUMBA_CACHE_DIR outside gap_term.
"""
import os
import sys

REC = os.path.dirname(os.path.abspath(__file__))
GAP = os.path.normpath(os.path.join(REC, '..', 'gap_term'))
OUT = os.path.join(REC, 'rerun_gap')
assert os.environ.get('NUMBA_CACHE_DIR') and os.environ.get('PYTHONDONTWRITEBYTECODE') == '1'
sys.dont_write_bytecode = True
sys.path.insert(0, GAP)
import run_gap  # noqa: E402

run_gap.HERE = OUT
os.makedirs(OUT, exist_ok=True)
sys.argv = ['run_gap.py'] + sys.argv[1:]
run_gap.main()
