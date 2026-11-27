#!/bin/sh
# Writes the Nomad job file bhh_indep_t3.nomad of this folder with cert/cluster/make_job.py (job bhh-indep-t3,
# mlds-deepdish5, 32 cores, 2048 MB).  The script only writes the file; it does not contact the cluster.
# The archive holds the ten files of cert/ that make_job.py always packs (not used by these commands) and, through
# BHH_EXTRA_SOURCES, the files of the independent programs, at their paths relative to cert/.  The bootstrap unpacks
# the archive into /local/work, so these files land in /local/explore/... and the commands name them from there.
set -e
cd "$(dirname "$0")"
F=../explore/independent_checks/T2_T3/fast/t3
T=../explore/independent_checks/T
BHH_EXTRA_SOURCES="$T/tind_core.py,$T/tind_cells.py,$F/t3_core.py,$F/t3_cells.py,$F/run_t3.py,$F/combine_t3.py" \
python3 -I -B ../../../../../cert/cluster/make_job.py bhh-indep-t3 32 2048 indep-T3-final bhh_indep_t3.nomad \
  "$F/run_t3.py high 0.54 -0.08 3 0.05 0.5 0.04 0.005 --label selftest" \
  "$F/run_t3.py low 0.54 -0.08 3 0.05 0.5 0.04 0.005 --label selftest" \
  "$F/run_t3.py high 0.54 -0.08 8 0.00125 0.5 0.04 0.005 --chunks 40 --label final --expect 0.00140884528 --out results/t3_high.json" \
  "$F/run_t3.py low 0.54 -0.08 8 0.00125 0.5 0.04 0.005 --chunks 40 --label final --expect 0.00004546973 --out results/t3_low.json" \
  "$F/combine_t3.py results/t3_high.json results/t3_low.json"
