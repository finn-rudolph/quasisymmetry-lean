module

public import QS.Lib.ParticularPlaceBoundary
import QS.Lib.CertSum

/-! Projecting to I=B=0. The second indicial equation is unchanged
on the enlarged open interval. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Cert

def cut (p : CPoly) := p.filter fun e => decide (digit e.2 26 = 0 ∧ digit e.2 35 = 0)

theorem eval_cut {F : Type*} [Field F] {z : ℕ → F}
    (hb : z 26 = 0) (hi : z 35 = 0) (p : CPoly) : eval z (cut p) = eval z p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [cut, List.filter_cons, decide_eq_true_eq] at ih ⊢
    split
    · rw [eval_cons, ih, eval_cons]
    · rename_i hh
      have hz : mono z t.2 = 0 := by
        by_cases h : digit t.2 26 = 0
        · have hd : 1 ≤ digit t.2 35 := Nat.one_le_iff_ne_zero.mpr (fun a => hh ⟨h, a⟩)
          rw [(RowLiftAlt.mono_sub_units z _ _ hd).1, hi, pow_one, mul_zero]
        have hd := Nat.one_le_iff_ne_zero.mpr h
        rw [(RowLiftAlt.mono_sub_units z _ _ hd).1, hb, pow_one, mul_zero]
      rw [ih, eval_cons z t, hz, mul_zero, zero_add]

theorem q_six_open : ends mainW signLoss 8 (-1) 6 (cut (signPoly rowQ)) = true := by
  decide +kernel

theorem c_six_open : ends mainW signLoss 10 (-1) 6 (cut (signPoly rowC32)) = true := by
  decide +kernel

theorem q_six_same :
    top mainW signLoss 8 (-1) (cut (signPoly rowQ)) =
      top mainW signLoss 8 (-1) (signPoly rowQ) := by decide +kernel

theorem c_six_same :
    top mainW signLoss 10 (-1) (cut (signPoly rowC32)) =
      top mainW signLoss 10 (-1) (signPoly rowC32) := by decide +kernel

end QS.PressurePlace.Face
