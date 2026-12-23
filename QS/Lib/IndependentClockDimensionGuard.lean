module

public import QS.Lib.IndependentClockDimensionLayers
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Lower the excess degree of a polar row using the norm guard.
One step replaces 24 Z p² by 1 − 24 Z Y² whenever possible. -/

@[expose] public section

namespace QS.IndependentClock.Shell

open ActiveClock ActiveClock.Polar ActiveClock.Packed Cert

noncomputable section

def piece (t : ℤ × ℕ) : Packed :=
  if 2 ≤ digit t.2 5 ∧ digit t.2 43 ≠ 0 then
    let m := t.2-256^5-256^5
    plus (raw [(t.1,m-256^43)]) (times (raw [(-24*t.1,m)]) (Packed.sq (v 12)))
  else raw [(24*t.1,t.2)]

def step (p : Packed) := collect (p.terms.map piece)

def lower (p : Packed) : ℕ → Packed
  | 0 => p
  | n+1 => step (lower p n)

variable {K : Type*} [Field K] {x : ℕ → K}
  (hz : 24*x 43*(x 5^2+x 12^2) = 1)

private theorem single (x : ℕ → K) (a : ℤ) (m : ℕ) :
    Gives x (raw [(a,m)]) ((a:K)*mono x m) := by
  intro _
  change eval x [(a,m)] = _
  rw [eval_cons,eval_nil,add_zero]

include hz

theorem piece_val (t : ℤ × ℕ) : Gives x (piece t) (24*((t.1:K)*mono x t.2)) := by
  unfold piece
  split
  next h =>
    have h₁ : digit t.2 5 ≠ 0 := by omega
    have h₂ : digit (t.2-256^5) 5 ≠ 0 := by
      rw [digit_sub_unit h₁,ite_eq_left rfl]; omega
    have h₃ : digit (t.2-256^5-256^5) 43 ≠ 0 := by
      rw [digit_sub_unit h₂,ite_eq_right (by decide),digit_sub_unit h₁,
        ite_eq_right (by decide)]
      exact h.2
    intro hc
    rw [((single x _ _).add ((single x _ _).mul (Packed.var x 12).square)) hc,
      mono_sub_unit x h₁,mono_sub_unit x h₂,mono_sub_unit x h₃]
    push_cast
    linear_combination -(t.1:K)*mono x (t.2-256^5-256^5-256^43)*hz
  intro hc
  rw [single x _ _ hc]
  push_cast
  ring

theorem step_val (p : Packed) (hc : (step p).ok = true) : val x (step p) = 24*val x p := by
  rw [show step p = collect (p.terms.map piece) from rfl,collect_val hc,List.map_map]
  unfold val eval
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t ht
  exact piece_val hz t (List.all_eq_true.mp hc _ (List.mem_map.mpr ⟨_,ht,rfl⟩))

theorem lower_val (p : Packed) (n : ℕ) (hc : ∀ j ≤ n, (lower p j).ok = true) :
    val x (lower p n) = 24^n*val x p := by
  induction n with
  | zero => rw [lower,pow_zero,one_mul]
  | succ n ih =>
    rw [lower,step_val hz _ (hc _ le_rfl),ih (fun j hj => hc _ (Nat.le_succ_of_le hj)),
      pow_succ',mul_assoc]

end
end QS.IndependentClock.Shell
