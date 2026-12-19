/- Task L3 (8 December 2026). Run by the cluster jobs after the default build
(`lake env lean cluster/print_axioms_ci.lean`), so that the job log shows the statements and the
axioms of the CI instance and of the soundness theorems (TSPAudit2/Upper.lean and
TSPConstant2/Upper/Audit.lean fix the same lists with `#guard_msgs`, which prints nothing on
success). -/
import TSPMainSmall2.Upper

#check TSPMain2.upper_3x4U2
#print axioms TSPMain2.upper_3x4U2
#print axioms TSPMain2.expectedTourLength_le_3x4U2
#print axioms TSPConstant2.upper_U2_of_certifyU2
#print axioms TSPConstant2.represents_U2
