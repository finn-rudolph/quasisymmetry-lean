module

public import QS.Lib.IndependentClockExclusionLinearBase
public import QS.Lib.IndependentClockExclusionLinearMotion
import QS.Lib.ActiveClockFieldQuadratic
import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.IntermediateField

/-! Apply the second-order moving equation to the two actual pairs.
The scalar part has no clock components. -/

public section

namespace QS.ClockExclusion.Expansion

open ActiveClock MomentField Site Linear Packed Cert Edge Parameter

variable {u : Site} {i : Bool} (w : Expansion u i)

theorem env_const {n : ℕ} (h : n < 19 ∨ 25 ≤ n) : w.env n ∈ (⊥ : IntermediateField ℂ Ser) := by
  rcases h with h|h
  · by_cases hs : n < 10
    · interval_cases n
      all_goals first | exact C_mem _ _ | exact inv_mem (C_mem _ _)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ n by omega)
    rw [show 10+j = j+10 by omega]
    simp [env,show j+10 < 19 by omega]
  rw [w.env_high (by omega)]
  exact jet_const _ _ _ _ (by omega)

theorem pure_mem (p : CPoly) : eval w.env (pureRow p) ∈ (⊥ : IntermediateField ℂ Ser) := by
  unfold pureRow splitBy
  induction p with
  | nil => simp [eval_nil]
  | cons e p ih =>
    rw [List.filter_cons]
    split
    next he =>
      rw [eval_cons]
      refine add_mem (mul_mem (intCast_mem _ _) ?_) ih
      unfold mono
      refine prod_mem fun n _ => ?_
      by_cases h : n < 19 ∨ 25 ≤ n
      · exact pow_mem (w.env_const h) _
      rw [pure_digit he h,pow_zero]
      exact one_mem _
    exact ih

theorem locked (hr : w.r = -I u) {p : Packed} {x : Ser} (h : Gives w.env p x) :
    Gives w.env (lock p) x := by
  have hh : Gives w.env (Packed.neg (Packed.v 35)) (w.env 6) := by
    rw [w.s6,hr,map_neg,← w.s35]
    exact (Packed.var _ _).neg
  intro he
  exact (subst_val p hh he).trans (h (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp he).1).1)

theorem oscillatory {y : ℕ → Ser} {p : Packed} {z : ℂ}
    (hz : c z = eval y (pureRow p.terms)) (h : Gives y p 0) :
    Gives y (Linear.moving p) (-(c z)) := by
  intro he
  apply eq_neg_of_add_eq_zero_right
  rw [hz]
  exact (split_eval pureTerm p.terms y).trans (h he)

theorem sine_eq (ha : u.present 1 1) : ∃ z, Higher u.o
    (u.test z (-6*(u.B₁₁+5*w.R)) (24*(2*u.offset-3-40*w.j)) 0 48) 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  obtain ⟨z,hz⟩ := IntermediateField.mem_bot.mp (w.pure_mem secondM.terms)
  rw [ActiveClock.algebraMap_C] at hz
  have h := w.locked (w.first ha).2 (w.subst w.m.d)
  have hh := oscillatory (p := secondM) hz h
  have hf := w.units.eq hh check_motion
  simp only [motion,Linear.E,Linear.J,Form.sq,Form.sum,Form.prod,Form.val,w.s1,w.s3,w.s9,
    w.s19,w.s20,w.s22,w.s25,w.s26,w.s27,map_inv₀] at hf
  refine ⟨z*u.N,.inl ?_⟩
  simp only [Site.test,linear,j,offset,map_add,map_mul,map_neg,map_inv₀,map_sub,map_pow,
    map_ofNat,map_zero,zero_mul]
  push_cast at hf
  have hn : c u.N ≠ 0 := u.nz
  field_simp [hn] at hf
  linear_combination -hf

theorem offset_eq (ha : u.present 1 1) : u.offset = 3/2 + 20*w.j := by
  obtain ⟨z,hz⟩ := w.sine_eq ha
  have he := (mul_eq_zero.mp ((u.separate hz).2.1 ha).2).resolve_left (by norm_num)
  linear_combination he/2

end QS.ClockExclusion.Expansion
