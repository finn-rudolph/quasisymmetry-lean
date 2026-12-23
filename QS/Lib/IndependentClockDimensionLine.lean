module

public import QS.Lib.IndependentClockDimensionPole
public import QS.Lib.IndependentClockDimensionAffine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Third-coordinate test at a real affine slope. The first derivative
of the slope identity controls W. Its second derivative controls H.
This avoids an extension theorem for differentiating Puiseux series. -/

public section

namespace QS.IndependentClock.Pole

open ActiveClock ActiveClock.Polar MomentField IntermediateField

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  {E : IntermediateField F K} {x : ℕ → K} {o : K → ℚ} {δ : Derivation ℤ K K}
  {a b : K} {t : ℚ}

structure Line (x : ℕ → K) (δ : Derivation ℤ K K) (o : K → ℚ)
    (E : IntermediateField F K) (a b : K) : Prop extends Normal x δ o where
  coeff : ∀ z ∈ E, z ≠ 0 → o z = 0
  deriv : ∀ z ∈ E, AffineOver E (x 5) (δ z)
  slope : a ∈ E
  intercept : b ∈ E
  eqn : x 12 = a * x 5 + b
  unit : 1 + a ^ 2 ≠ 0

namespace Line

variable (l : Line x δ o E a b)
include l

theorem ge {z : K} (hz : z ∈ E) : OrdGe o z 0 :=
  or_iff_not_imp_left.mpr fun hn => (l.coeff z hz hn).ge

theorem deriv_ge {z : K} (hz : z ∈ E) : OrdGe o (δ z) (-1) := by
  obtain ⟨c, hc, d, hd, he⟩ := l.deriv z hz
  rw [he]
  apply l.order.ge_add _ ((l.ge hd).mono (by norm_num))
  simpa only [zero_add] using l.order.ge_mul (l.ge hc) (.of_eq l.pole)

theorem denom : x 5 + a * x 12 ≠ 0 ∧ o (x 5 + a * x 12) = -1 := by
  have hn := mul_ne_zero l.unit l.pn
  have hq : o ((1+a^2) * x 5) = -1 := by
    rw [l.order.mul _ _ l.unit l.pn, l.coeff _ (E.add_mem E.one_mem (pow_mem l.slope 2)) l.unit,
      l.pole, zero_add]
  rw [show x 5 + a * x 12 = (1+a^2)*x 5 + a*b by rw [l.eqn]; ring]
  exact l.order.add_exact hn hq (l.ge (E.mul_mem l.slope l.intercept)) (by norm_num)

theorem first_identity :
    x 41 * (x 5 + a*x 12) = δ a * x 5 + δ b - x 40 * b := by
  have h := congrArg δ l.eqn
  rw [map_add, Derivation.leibniz, l.orbit.dy, l.orbit.dp] at h
  simp only [smul_eq_mul] at h
  linear_combination h - x 40 * l.eqn

theorem second_identity :
    x 42 * (x 5 + a*x 12) =
      (δ (δ a) * x 5 + δ a * δ (x 5) + δ (δ b)) -
      (δ (x 40) * b + x 40 * δ b) -
      (δ (x 5) + δ a * x 12 + a * δ (x 12)) * x 41 := by
  have h := congrArg δ l.first_identity
  simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, l.orbit.dw] at h
  linear_combination h

theorem drop_denom {y : K} (h : Higher o (y * (x 5 + a*x 12)) (t-1)) : Higher o y t := by
  by_cases hz : y = 0
  · exact .inl hz
  have ht := h.resolve_left (mul_ne_zero hz l.denom.1)
  rw [l.order.mul _ _ hz l.denom.1, l.denom.2] at ht
  exact .inr (by linarith)

theorem small_W (ht : t < -1) (ha : OrdGe o (x 40) t) : Higher o (x 41) t := by
  apply l.drop_denom
  rw [l.first_identity]
  refine Higher.sub (Higher.add ?_ l.order ?_) l.order ?_
  · exact Higher.of_ge (l.order.ge_mul (l.deriv_ge l.slope) (.of_eq l.pole)) (by linarith)
  · exact Higher.of_ge (l.deriv_ge l.intercept) (by linarith)
  · exact Higher.of_ge (l.order.ge_mul ha (l.ge l.intercept)) (by linarith)

theorem dp (ha : OrdGe o (x 40) t) (hw : OrdGe o (x 41) t) :
    OrdGe o (δ (x 5)) (t-1) := by
  rw [l.orbit.dp, sub_eq_add_neg t]
  exact l.order.ge_sub (l.order.ge_mul ha (.of_eq l.pole)) (l.order.ge_mul hw l.yn)

theorem dy (ha : OrdGe o (x 40) t) (hw : OrdGe o (x 41) t) :
    OrdGe o (δ (x 12)) (t-1) := by
  rw [l.orbit.dy, sub_eq_add_neg t]
  exact l.order.ge_add (l.order.ge_mul ha l.yn) (l.order.ge_mul hw (.of_eq l.pole))

theorem second_ge (ht : t < -1) (hp : OrdGe o (δ (x 5)) (t-1))
    {z : K} (hz : z ∈ E) : OrdGe o (δ (δ z)) (t-1) := by
  obtain ⟨c, hc, d, hd, he⟩ := l.deriv z hz
  rw [he, map_add, Derivation.leibniz]
  simp only [smul_eq_mul]
  refine l.order.ge_add (l.order.ge_add ?_ ?_) ((l.deriv_ge hd).mono (by linarith))
  · exact (l.order.ge_mul (l.ge hc) hp).mono (by linarith)
  · exact (l.order.ge_mul (.of_eq l.pole) (l.deriv_ge hc)).mono (by linarith)

variable [CharZero K]

theorem da (ht : t < -1) (ha : OrdGe o (x 40) t) :
    OrdGe o (δ (x 40)) (2*t) := by
  have hw := (l.small_W ht ha).ge
  have hr := l.first ha hw (l.H_bound ht.le ha hw)
  have hh := l.pivots ht hr 44 (by decide)
  norm_num [grade, extra] at hh
  rw [l.orbit.da]
  refine l.order.ge_add ?_ (hh.mono (by linarith))
  have ht' := l.order.ge_mul (l.order.ge_neg (l.int_ge 2)) (l.order.ge_pow ha 2)
  simpa using ht'

theorem small_H (ht : t < -1) (ha : OrdGe o (x 40) t) :
    Higher o (x 42) (2*t) := by
  have hw := l.small_W ht ha
  have hp := l.dp ha hw.ge
  have hy := l.dy ha hw.ge
  apply l.drop_denom
  rw [l.second_identity]
  refine Higher.sub (Higher.sub (Higher.add (Higher.add ?_ l.order ?_) l.order ?_)
    l.order (Higher.add ?_ l.order ?_)) l.order ?_
  · exact Higher.of_ge (l.order.ge_mul (l.second_ge ht hp l.slope) (.of_eq l.pole)) (by linarith)
  · exact Higher.of_ge (l.order.ge_mul (l.deriv_ge l.slope) hp) (by linarith)
  · exact Higher.of_ge (l.second_ge ht hp l.intercept) (by linarith)
  · exact Higher.of_ge (l.order.ge_mul (l.da ht ha) (l.ge l.intercept)) (by linarith)
  · exact Higher.of_ge (l.order.ge_mul ha (l.deriv_ge l.intercept)) (by linarith)
  · have hg := l.order.ge_add (l.order.ge_add hp
      ((l.order.ge_mul (l.deriv_ge l.slope) l.yn).mono (by linarith)))
      ((l.order.ge_mul (l.ge l.slope) hy).mono (by linarith))
    rw [mul_comm _ (x 41)]
    exact (hw.mul_ge l.order hg).mono (by linarith)

theorem rate_A : OrdGe o (x 40) (-1) := by
  by_contra hn
  obtain ⟨ha, ht⟩ := not_or.mp hn
  have ht' := lt_of_not_ge ht
  have hg : OrdGe o (x 40) (o (x 40)) := .of_eq rfl
  have hw := l.small_W ht' hg
  have hh := l.small_H ht' hg
  have he := l.top ht' (l.first hg hw.ge hh.ge)
  have hh' := hh.pow l.order (by decide : 0 < 2)
  have hf := he.sub l.order (hh'.mono (by push_cast; linarith))
  rw [add_sub_cancel_right] at hf
  have h4 : (4 : K) ≠ 0 := by norm_num
  have h4' : o 4 = 0 := by simpa using l.ints 4 (by norm_num)
  have hlt := hf.resolve_left (mul_ne_zero h4 (pow_ne_zero _ ha))
  rw [l.order.mul _ _ h4 (pow_ne_zero _ ha), h4', l.order.pow ha] at hlt
  norm_num at hlt

theorem rate_W : OrdGe o (x 41) (-1) := by
  have h : OrdGe o (x 41 * (x 5 + a*x 12)) (-2) := by
    rw [l.first_identity]
    refine l.order.ge_sub (l.order.ge_add ?_ ((l.deriv_ge l.intercept).mono (by norm_num))) ?_
    · exact (l.order.ge_mul (l.deriv_ge l.slope) (.of_eq l.pole)).mono (by norm_num)
    · exact (l.order.ge_mul l.rate_A (l.ge l.intercept)).mono (by norm_num)
  have hh := l.order.ge_div h l.denom.1
  rw [mul_div_cancel_right₀ _ l.denom.1, l.denom.2] at hh
  exact hh.mono (by norm_num)

theorem rate_H : OrdGe o (x 42) (-2) :=
  (l.H_bound le_rfl l.rate_A l.rate_W).mono (by norm_num)

end Line

end QS.IndependentClock.Pole
