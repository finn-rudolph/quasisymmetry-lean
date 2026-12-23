module

public import QS.Proofs.QuarticRigidityJetRows

/-! Two further derivatives for the last two applications of W.
Slots 62 and 63 are unused by the cubic and quartic input tables. -/

@[expose] public section

namespace QS.Quartic.Tables

open PressureInput Cert

noncomputable section

def deep (d : PressureData) (i : ℕ) : ℝ → ℝ :=
  if i = 62 then deriv^[7] d.Yc else if i = 63 then deriv^[8] d.Yc else coords d (jets d) i

def deepRates : List (ℕ × CPoly) := jetRates ++ [(11,atom 62),(62,atom 63)]

def deepConsts := [0,1,2,3] ++ (List.range 50).map (12 + ·)

def deepIns := ins 4 fixedTau fixedSigma deepRates deepConsts

def shortP (P : CPoly) : Bool := P.all fun t => decide (digit t.2 62 = 0 ∧ digit t.2 63 = 0)

def shortO : OTab → Bool
  | none => true
  | some (_,t) => t.all fun z => shortP z.2

end

end QS.Quartic.Tables
