module

public import QS.Proofs.AlgSecondaryExtra

/-! Check the additional right-site pressure test and the two rate
coefficients directly on the same polynomial trial as in `TransverseKernelRigidity`. -/

namespace QS.RankTransverse.V.Fast.Angle.Right.Compute

-- Substitute all six even slots in the signed pressure and check the integer identity.
set_option maxHeartbeats 200000000 in
public theorem extra_checked : extra = true := by decide +kernel

end QS.RankTransverse.V.Fast.Angle.Right.Compute
