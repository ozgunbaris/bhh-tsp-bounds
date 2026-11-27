#!/bin/zsh
# Writes the Nomad job file of the independent M program with cert/cluster/make_job.py (it only writes the file;
# nothing is submitted).  The sources travel as members named relative to cert/ (../explore/independent_checks/...),
# so the job runs them from /local/explore/independent_checks/... in the container, as the T2 job does.
# Commands: the regression (expected Mac digest), the 16 ranges of first squares of production job bhh-deg-c08
# (same grid: kappa 0.54, c -0.08, h = 2^-6, level step 0.005 up to 0.3, bin step 0.005), then the exact sum.
# usage: zsh make_job_m.sh [cores]      (default 32; the file name carries the core count)
cd "${0:A:h}/../../../../cert/cluster" || exit 1
CORES=${1:-32}
M=../explore/independent_checks/M
export BHH_NODE=mlds-deepdish5
export BHH_EXTRA_SOURCES=$M/mind_core.py,$M/run_mind.py,$M/sum_mind.py,$M/regress_mind.py,../explore/independent_checks/T/tind_core.py,../explore/independent_checks/T2_T3/fast/t2/t2_core.py
CUTS=(0 230 529 877 1166 1499 1750 2031 2316 2629 2948 3297 3690 4065 4561 5223 6528)
CMDS=("$M/regress_mind.py expect=03bb7518468ef97835624d4bfb460be4afc8aeac0b48aa135a6f0b6f6f1a0e4f")
for i in {1..16}; do
  CMDS+=("$M/run_mind.py 0.54 -0.08 6 0.005 0.3 0.005 ${CUTS[$i]} ${CUTS[$((i+1))]} --label r$i --parts 10")
done
CMDS+=("$M/sum_mind.py 0.54 -0.08 6 0.005 0.005")
# the output path is relative to cert/cluster; the sources and the commands are relative to cert/ (= /local/work)
if [[ $CORES == 32 ]]; then OUT=../$M/cluster/bhh_indep_m.nomad; else OUT=../$M/cluster/bhh_indep_m_${CORES}c.nomad; fi
python3 -I -B make_job.py bhh-indep-m $CORES 2048 indep-m-final $OUT "${CMDS[@]}"
