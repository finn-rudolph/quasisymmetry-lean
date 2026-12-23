module

public import QS.Lib.ClockCurveExclusionShiftPack
public import QS.Lib.ActiveClockFieldInfinity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Semantics of the shifted P4 jets. -/

@[expose] public section

namespace QS.ClockCurve.Tilt

open Pressure ActiveClock Packed Cert RowLift LaurentSeries TaylorField

noncomputable section

variable {u : Curve} {j : ℂ}

def env (u : Curve) (j : ℂ) (i : ℕ) :=
  if i < 39 then jetVars u.d u.s i
  else if i = 39 then c j
  else if i < 46 then (derivative ℂ)^[i-40] (u.shift j)
  else (derivative ℂ)^[i-46] u.P

theorem coord_ok (u : Curve) (j : ℂ) :
    ∀ a ∈ coords, Gives (env u j) a.2 (laurentD.intDeriv (env u j a.1)) := by
  intro a ha
  simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · have h : derivative ℂ u.k = u.k * u.P := (mul_div_cancel₀ _ u.nk).symm
    change Gives _ _ (derivative ℂ u.k)
    rw [h]
    exact (var _ 0).mul (var _ 46)
  · have h : env u j 1 = u.k⁻¹ := jet_k_inv u.hr u.hs
    change Gives _ _ (derivative ℂ (env u j 1))
    rw [h,laurentD.inv, show -derivative ℂ u.k * u.k⁻¹ ^ 2 = -(env u j 1 * u.P) by
      rw [h,Curve.P]; field_simp [u.nk]]
    exact ((var _ 1).mul (var _ 46)).neg
  all_goals exact var _ _

theorem fixed_ok (u : Curve) (j : ℂ) :
    ∀ i ∈ [2,3,39], laurentD.intDeriv (env u j i) = 0 := by
  intro i hi
  change derivative ℂ _ = _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · rw [show env u j 2 = c u.n from taylor_const _ _, derivative_C]
  · rw [show env u j 3 = (c u.n)⁻¹ from jet_n_inv u.d u.s,← map_inv₀,derivative_C]
  · exact derivative_C _

theorem advance_ok {p : Packed} {a : Ser} (h : Gives (env u j) p a) (l : ℕ) :
    Gives (env u j) (advance^[l] p) ((derivative ℂ)^[l] a) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    intro ho
    have h₀ : (advance^[l] p).ok = true := by
      simp only [advance,diff,Bool.and_eq_true] at ho
      exact ho.1.1.1
    rw [← ih h₀]
    exact diff_val _ laurentD.intDeriv (coord_ok _ _) (fixed_ok _ _) ho


theorem W_val (u : Curve) (j : ℂ) : Gives (env u j) W (c u.n/u.K) := by
  have he : c u.n/u.K = env u j 2 * (env u j 1)^2 := by
    rw [show env u j 2 = c u.n from taylor_const _ _,show env u j 1 = u.k⁻¹ from
      jet_k_inv u.hr u.hs, div_eq_mul_inv,Curve.K,inv_pow]
  rw [he]
  exact (var _ 2).mul (var _ 1).square

theorem x_val (u : Curve) (j : ℂ) : Gives (env u j) x₀ u.x := by
  have he : u.shift j + c j * (c u.n/u.K) = u.x := by
    rw [Curve.shift,map_mul,← mul_div_assoc,sub_add_cancel]
  exact he ▸ ((var (env u j) 40).add ((var _ 39).mul (W_val u j)) :
    Gives _ _ (u.shift j + c j * (c u.n/u.K)))

theorem y_val (u : Curve) (hj : j^2 = -1) : Gives (env u j) y₀ (2*u.Y) := by
  have h₀ := ((var (env u j) 39).mul ((var _ 40).add (var _ 46)))
  have h₁ := (num (env u j) 2).mul ((W_val u j).add h₀.neg)
  have h₂ := ((var (env u j) 0).square.mul (var _ 3)).mul
    (((var _ 41).add (var _ 40).square.neg).add (var _ 2).square.neg)
  have h := h₁.add h₂
  change Gives _ y₀ ((2:ℤ)* (c u.n/u.K + -(c j * (u.shift j+u.P))) +
    u.K * env u j 3 * (derivative ℂ (u.shift j) + -(u.shift j^2) + -(env u j 2^2))) at h
  rw [show env u j 3 = (c u.n)⁻¹ from jet_n_inv u.d u.s,
    show env u j 2 = c u.n from taylor_const _ _, Int.cast_ofNat] at h
  convert h using 1
  rw [u.Yn, mul_right_comm u.K, ← sub_eq_add_neg (derivative ℂ _), ← sub_eq_add_neg (derivative ℂ _ - _), ← u.shift_eq hj]
  have hn := u.cn
  field_simp
  ring

theorem p_val (u : Curve) (j : ℂ) : Gives (env u j) p₀ u.p := by
  rw [u.pn]
  exact (var _ 46).add (x_val u j)

theorem taylor_iter (f : ℝ → ℝ) (s : ℝ) (i : ℕ) :
    (derivative ℂ)^[i] (taylorAt f s) = taylorAt (deriv^[i] f) s := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' deriv, ih, taylor_deriv]

theorem twos (a : Ser) (i : ℕ) :
    (derivative ℂ)^[i] (2*a) = 2*(derivative ℂ)^[i] a := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, two_mul, map_add,
      Function.iterate_succ_apply', two_mul]


end

end QS.ClockCurve.Tilt
