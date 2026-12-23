module

public import QS.Proofs.AlgLargeTiltParticular
public import QS.Proofs.AlgLargeTiltInputs
import QS.Proofs.AlgLargeTiltRows

/-! The actual chart input to the large-tilt test in `ParticularAlgebraicity`. -/

public section

namespace QS.ParticularAlg.Fast.Branch.LargeTilt

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

/-- The corrected particular equations supply the large tilt chart. -/
theorem prepared (h : Chart d J s) (hx : (polar h).X ≠ 0) :
    QS.LargeTilt.Prepared (raw (polar h)) := largeTiltReady h hx

end QS.ParticularAlg.Fast.Branch.LargeTilt
