module

public import QS.Proofs.TransverseCenterSolver

/-! Direct comparison on the six even slots at the right site.
No intermediate tables or assumptions about the solver's pivots. -/

namespace QS.RankTransverse.V.Fast.Angle.Right.Compute

open QS.PressurePlace QS.PressurePlace.SeriesJet

noncomputable section

/- As in AlgIsotropicCheck, reduce n−i before reading the coefficient. The kernel can then share
a lower jet across summands. Equality of the full values retains every carry check. -/
private def pick (a : SeriesJet.Jet) : SeriesJet.Jet := Nat.rec (a 0) fun i _ => a (i+1)

private theorem pick_eq (a : SeriesJet.Jet) : pick a = a := by
  funext i
  cases i <;> rfl

private def conv (a b : SeriesJet.Jet) : SeriesJet.Jet := fun n =>
  SeriesJet.sum (fun i => (a i).mul (pick b (Nat.sub n i))) (Nat.succ n)

private theorem conv_eq : conv = SeriesJet.mul := by
  funext a b n
  simp only [conv,pick_eq,SeriesJet.mul]

private def applyForm (u : Family) : Formula → SeriesJet.Jet
  | .c z => const z
  | .x i => u i
  | .add a b => add (applyForm u a) (applyForm u b)
  | .mul a b => conv (applyForm u a) (applyForm u b)

private theorem applyForm_eq (u : Family) : applyForm u = SeriesJet.subst u := by
  funext e
  induction e <;> simp only [applyForm,conv_eq,SeriesJet.subst, *]

-- Check the six velocity equations and both full pressure inputs through index twelve.
set_option maxHeartbeats 200000000 in
public theorem direct : check = true := by
  unfold check fields anchors outputs last modelM modelN rate state expand extend solve
  simp only [← applyForm_eq]
  decide +kernel

end
end QS.RankTransverse.V.Fast.Angle.Right.Compute
