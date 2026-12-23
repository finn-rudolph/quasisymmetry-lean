module

public import QS.Proofs.AlgStarCompute

/-! The direct check at the star. In each convolution, first read n−i
as a natural number before asking for the corresponding coefficient.
This allows different summands to share a read of the same lower jet.
The operation is the identity on arbitrary jets. -/

namespace QS.ParticularAlg.Fast.Branch.Signed.StarSeries.Compute

open Cert PressurePlace SeriesJet

noncomputable section

private def pick (a : Jet) : Jet := Nat.rec (a 0) fun i _ => a (i+1)

private theorem pick_eq (a : Jet) : pick a = a := by
  funext i
  cases i <;> rfl

private def conv (a b : Jet) : Jet := fun n =>
  SeriesJet.sum (fun i => (a i).mul (pick b (Nat.sub n i))) (Nat.succ n)

private theorem conv_eq : conv = SeriesJet.mul := by
  funext a b n
  simp only [conv,pick_eq,SeriesJet.mul]

private def applyForm (u : ℕ → Jet) : Formula → Jet
  | .c z => const z
  | .x i => u i
  | .add a b => add (applyForm u a) (applyForm u b)
  | .mul a b => conv (applyForm u a) (applyForm u b)

private theorem applyForm_eq (u : ℕ → Jet) : applyForm u = SeriesJet.subst u := by
  funext e
  induction e <;> simp only [applyForm,conv_eq,SeriesJet.subst, *]

-- Substitute six jets into the complete vector field, the transported
-- pressure rows through rate-one order 22, and the pole pivot at order 12.
set_option maxHeartbeats 200000000 in
public theorem direct : (check 23 && pole) = true := by
  unfold check pole fields pressure transport modelW modelM modelN state expand extend solve
  simp only [← applyForm_eq,← conv_eq]
  decide +kernel

end

end QS.ParticularAlg.Fast.Branch.Signed.StarSeries.Compute
