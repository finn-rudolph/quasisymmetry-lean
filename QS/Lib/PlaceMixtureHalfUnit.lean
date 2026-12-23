module

public import QS.Lib.CertSum
public import Mathlib.Basic.Complex.Basic

/-! Division-free scalar elimination for the half-speed pole. The tables are in
`QS.Data.PlaceMixtureHalfFast`, `QS.Data.PlaceMixtureHalfLeft` and
`QS.Data.PlaceMixtureHalfRight`. Each step is a linear combination, with no possible zero
denominators except a checked integer. -/

@[expose] public section

namespace QS.PressurePlace.HalfUnit

open Cert

noncomputable section

def combination (p q u v h : CPoly) (k : ℤ) :=
  decide (k ≠ 0) && checkSum [(p,u),(q,v),(h,[(k,0)])]

theorem step {x : ℕ → ℂ} {p q u v h : CPoly} {k : ℤ}
    (ht : combination p q u v h k = true) (hp : eval x p = 0) (hq : eval x q = 0) :
    eval x h = 0 := by
  simp only [combination,Bool.and_eq_true,decide_eq_true_eq] at ht
  have H := checkSum_sound x _ ht.2
  simp [hp,hq,mono_zero,ht.1] at H
  exact H

theorem impossible {x : ℕ → ℂ} (ht : eval x [(1,0)] = 0) : False := by
  simp [mono_zero] at ht

end
end QS.PressurePlace.HalfUnit
