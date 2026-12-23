module

public import QS.Lib.IndependentClockDimensionTransfer
public import QS.Lib.IndependentClockDimensionOrbit
public import QS.Lib.IndependentClockDimensionLine
public import QS.Lib.IndependentClockDimensionScale
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The disk at a pole of p, over a finite tilt extension of a
curvature and clock field. -/

@[expose] public section

namespace QS.IndependentClock.Pole

open ActiveClock ActiveClock.Polar ActiveClock.LogOrder MomentField MomentField.Puiseux
  IntermediateField

noncomputable section

variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K] {D : Derivation ℤ K K}
  {x : ℕ → K} {T : IntermediateField ℝ K} {o : K → ℚ} {a b : K}

abbrev ambient (T : IntermediateField ℝ K) (x : ℕ → K) := algClosure (Extension T (x 5))

abbrev slow (D : Derivation ℤ K K) (x : ℕ → K) := (x 5)⁻¹ • D

structure Input (T : IntermediateField ℝ K) (x : ℕ → K)
    (D : Derivation ℤ K K) (o : K → ℚ) (a b : K) : Prop extends Line x D o T a b where
  const : ∀ c : ℝ, D (algebraMap ℝ K c) = 0
  params : ∀ i ∈ fixedState, i ≠ 5 → i ≠ 12 → i ≠ 43 → x i ∈ T
  A : IsAlgebraic (Extension T (x 5)) (x 40)
  W : IsAlgebraic (Extension T (x 5)) (x 41)
  real : 117*a^2+145 ≠ 0

namespace Input

variable (h : Input T x D o a b)
include h

omit h [CharZero K] in
theorem coeff_le : T ≤ ambient T x := base_le.trans (le_algClosure _)

omit h [CharZero K] in
theorem p_mem : x 5 ∈ ambient T x := le_algClosure _ variable_mem

omit [CharZero K] in
theorem y_mem : x 12 ∈ ambient T x := by
  rw [h.eqn]
  exact add_mem (mul_mem ((coeff_le (x := x) (T := T)) h.slope) (p_mem (x := x) (T := T))) ((coeff_le (x := x) (T := T)) h.intercept)

omit [CharZero K] in
theorem dp_mem : D (x 5) ∈ ambient T x := by
  rw [h.orbit.dp]
  exact sub_mem (mul_mem (mem_algClosure.mpr h.A) (p_mem (x := x) (T := T)))
    (mul_mem (mem_algClosure.mpr h.W) h.y_mem)

omit [CharZero K] in
theorem z_mem : x 43 ∈ ambient T x := by
  have hh := h.orbit.guard
  rw [mul_right_comm, mul_comm] at hh
  rw [eq_inv_of_mul_eq_one_left hh]
  exact inv_mem (mul_mem (ofNat_mem _ _) (add_mem (pow_mem (p_mem (x := x) (T := T)) _) (pow_mem h.y_mem _)))

omit [CharZero K] in
theorem ep : o (x 5)⁻¹ = 1 := by rw [h.order.inv h.pn,h.pole,neg_neg]

theorem disk : Disk (ambient T x) (slow D x) o := by
  have hd : IsDerivative D := by
    refine ⟨map_add D,fun y z => ?_⟩
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm z,add_comm]
  have hp : AtInfinity T (x 5) o := ⟨h.order,h.coeff,h.pole,h.pn⟩
  have hb : OrdGe o (D (x 5)) (-2) := by
    convert h.dp h.rate_A h.rate_W using 1
    norm_num
  exact ⟨h.order,AtPole.stable hd h.const h.deriv h.dp_mem,
    fun y hy hn => AtPole.scaled hp hd h.const h.deriv hb (mem_algClosure.mp hy) hn⟩

def e : h.disk.ring :=
  ⟨(x 5)⁻¹,inv_mem (p_mem (x := x) (T := T)),Or.inr (by rw [h.ep]; norm_num)⟩

theorem e_val : h.e.val = (x 5)⁻¹ := rfl

theorem start : Start h.e x := by
  have hh : x 42 ∈ ambient T x := by
    have hg := h.disk.mem (x 41) (mem_algClosure.mpr h.W)
    change (x 5)⁻¹*D (x 41) ∈ ambient T x at hg
    have ht := (ambient T x).mul_mem (p_mem (x := x) (T := T)) hg
    rw [h.orbit.dw,mul_inv_cancel_left₀ h.pn] at ht
    exact ht
  refine ⟨inv_mul_cancel₀ h.pn,?_,⟨mul_mem (inv_mem (p_mem (x := x) (T := T))) h.y_mem,?_⟩,
    ⟨mul_mem (inv_mem (p_mem (x := x) (T := T))) (mem_algClosure.mpr h.A),?_⟩,
    ⟨mul_mem (inv_mem (p_mem (x := x) (T := T))) (mem_algClosure.mpr h.W),?_⟩,
    ⟨mul_mem (pow_mem (inv_mem (p_mem (x := x) (T := T))) _) hh,?_⟩,⟨mul_mem (pow_mem (p_mem (x := x) (T := T)) _) h.z_mem,?_⟩⟩
  · intro i hi hp ht hz
    have hf := h.params i hi hp ht hz
    exact ⟨(coeff_le (x := x) (T := T)) hf,h.ge hf⟩
  · exact (h.order.ge_mul (.of_eq h.ep) h.yn).mono (by norm_num)
  · exact (h.order.ge_mul (.of_eq h.ep) h.rate_A).mono (by norm_num)
  · exact (h.order.ge_mul (.of_eq h.ep) h.rate_W).mono (by norm_num)
  · exact (h.order.ge_mul (h.order.ge_pow (.of_eq h.ep) 2) h.rate_H).mono (by norm_num)
  · exact (h.order.ge_mul (h.order.ge_pow (.of_eq h.pole) 2)
      (.of_eq h.inverse_norm)).mono (by norm_num)

end Input
end
end QS.IndependentClock.Pole
