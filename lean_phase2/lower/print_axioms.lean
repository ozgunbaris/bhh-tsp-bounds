import TSPMainL2.Milestone06682

/-! Statements and axioms of the milestone of the cluster job bhh-s3-full (written by `scripts/make_job_s3.py`).
Imports only `TSPMainL2.Milestone06682`, which the job builds. Expected axioms: `propext`, `Classical.choice`,
`Quot.sound` and the `native_decide` axioms of the shards of jobs/s3_axioms_full.txt. -/

set_option pp.maxSteps 100000000

#check TSPMainL2.Milestone06682.expectedTourLength_ge_06682
#check TSPMainL2.Milestone06682.bhh_lower_bound_06682
#check TSPMainL2.Gap2Prod.gap_ge
#print axioms TSPMainL2.Milestone06682.bhh_lower_bound_06682
#print axioms TSPMainL2.Gap2Prod.gap_ge
