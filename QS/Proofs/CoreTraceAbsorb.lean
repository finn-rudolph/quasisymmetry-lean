module

public import QS.Proofs.CoreTraceIntegral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic.Linarith

/-! Absorb the first derivatives where the differential inequality holds
and use the gap between the inner and outer weights to force vanishing. -/

public section
noncomputable section
namespace QS.CoreTrace.Radial
open Set Filter Topology CoreVariation MeasureTheory

variable {ι : Type} [Fintype ι] {x y : E3} {f : ι → E3 → ℝ}

theorem weight_step (k : ℕ) {s : ℝ} (hs : 0 < s) :
    s * weight (k + 1) s = Real.exp s * (Real.exp s / s) ^ k := by
  rw [weight, pow_succ]
  field_simp

theorem inner_weight (k : ℕ) {a : ℝ} (ha : 0 < a) (hne : y ≠ x) :
    (2 * a) ^ k * mask a x y ≤ radius x y * weight (k + 1) (radius x y) := by
  have hs := radius_pos hne
  rw [weight_step k hs]
  have he : 1 ≤ Real.exp (radius x y) := Real.one_le_exp_iff.mpr hs.le
  have hn : 0 ≤ Real.exp (radius x y) / radius x y := by positivity
  by_cases h : 1 ≤ 2 * a * radius x y
  · rw [mask, max_eq_right (sub_nonpos.mpr h), mul_zero]
    positivity
  have hu : mask a x y ≤ 1 :=
    max_le (sub_le_self _ (by positivity)) zero_le_one
  exact mul_le_of_le_one_right (show 0 ≤ (2*a)^k by positivity) hu |>.trans
    ((pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hs).mpr ((le_of_not_ge h).trans he)) k).trans
      (le_mul_of_one_le_left (by positivity) he))

theorem outer_weight (k : ℕ) {R : ℝ} (hr : 0 < R) (ho : R ≤ dist y x)
    (hs' : radius x y ≤ 1/2) :
    mask (Real.exp 1 / R ^ 2) x y = 0 ∧
      radius x y * weight (k + 1) (radius x y) ≤
        Real.exp 1 * (Real.exp 1 / R ^ 2) ^ k := by
  have hs : R ^ 2 ≤ radius x y :=
    pow_le_pow_left₀ hr.le (by simpa only [dist_eq_norm] using ho) _
  have hr2 := pow_pos hr 2
  have hs0 := hr2.trans_le hs
  have he : Real.exp (radius x y) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  constructor
  · have hh : 1 ≤ Real.exp 1 / R ^ 2 * radius x y :=
      he1.trans ((div_mul_cancel₀ _ hr2.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left hs (by positivity)))
    exact max_eq_right (by linarith)
  · rw [weight_step k hs0]
    have hh := div_le_div₀ (Real.exp_pos _).le he hr2 hs
    exact mul_le_mul he (pow_le_pow_left₀ (by positivity) hh k) (by positivity) (Real.exp_pos _).le

namespace Test
variable (ht : Test x f)
include ht

theorem weighted {n : ℕ} (hn : 2 ≤ (n : ℝ)) (hne : y ≠ x) (hs : radius x y ≤ 1/2) :
    (n : ℝ) * totalDiv x n f y +
      (radius x y * weight n (radius x y)) * (2 * n * energy f y) ≤
        (radius x y * weight n (radius x y)) * source f y := by
  unfold totalDiv energy source
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => carleman hn (ht.smooth i) hne hs

theorem pointwise {R C : ℝ} (hr : 0 < R)
    (hb : ∀ y ∈ Metric.ball x R, source f y ≤ C * energy f y)
    (k : ℕ) (hn : 2 ≤ (↑(k+1) : ℝ)) (hc : C + 1 ≤ 2 * (↑(k+1) : ℝ))
    (hne : y ≠ x) :
    (↑(k+1) : ℝ) * totalDiv x (k + 1) f y +
      (2 * (Real.exp 1 / R ^ 2)) ^ k * testEnergy (Real.exp 1 / R ^ 2) x f y ≤
        (Real.exp 1 * (Real.exp 1 / R ^ 2) ^ k) * source f y := by
  have hE := energy_nonneg f y
  have hS := source_nonneg f y
  by_cases hy : 1/2 < dist y x
  · rw [ht.div_out _ y hy, testEnergy, ht.energy_out y hy, mul_zero, mul_zero, mul_zero, add_zero]
    positivity
  have hs : radius x y ≤ 1/2 := by
    have hh := le_of_not_gt hy
    rw [dist_eq_norm] at hh
    unfold radius
    nlinarith [norm_nonneg (y - x)]
  have hm := radius_pos hne
  have hw : 0 ≤ radius x y * weight (k+1) (radius x y) := by
    rw [weight_step k hm]; positivity
  have h := ht.weighted hn hne hs
  by_cases hi : dist y x < R
  · have hl := mul_le_mul_of_nonneg_right
      (inner_weight k (a := Real.exp 1 / R ^ 2) (by positivity) hne) hE
    have hu := mul_le_mul_of_nonneg_left (hb y hi) hw
    have hg := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hE) hw
    unfold testEnergy
    refine le_trans ?_ (show 0 ≤ (Real.exp 1 * (Real.exp 1 / R ^ 2) ^ k) * source f y by positivity)
    linarith only [hl, hu, hg, h]
  · obtain ⟨hz,he⟩ := outer_weight k hr (le_of_not_gt hi) hs
    rw [testEnergy, hz, zero_mul, mul_zero, add_zero]
    exact (le_add_of_nonneg_right (mul_nonneg hw
      (mul_nonneg (by positivity) hE))).trans (h.trans (mul_le_mul_of_nonneg_right he hS))

theorem integral_bound {R C : ℝ} (hr : 0 < R)
    (hb : ∀ y ∈ Metric.ball x R, source f y ≤ C * energy f y)
    (k : ℕ) (hn : 2 ≤ (↑(k+1) : ℝ)) (hc : C + 1 ≤ 2 * (↑(k+1) : ℝ)) :
    (2 : ℝ) ^ k * (∫ y, testEnergy (Real.exp 1 / R ^ 2) x f y) ≤
      Real.exp 1 * (∫ y, source f y) := by
  let a := Real.exp 1 / R ^ 2
  obtain ⟨hi,hz⟩ := ht.integral_div (k+1)
  have hd := hi.const_mul (↑(k+1) : ℝ)
  have he := (ht.energy_int a).const_mul ((2*a)^k)
  have hs := ht.source_int.const_mul (Real.exp 1 * a ^ k)
  have h := integral_mono_ae (hd.add he) hs
    ((Measure.ae_ne volume x).mono fun y hy => ht.pointwise hr hb k hn hc hy)
  simp only [Pi.add_apply] at h
  rw [integral_add hd he, integral_const_mul, integral_const_mul, integral_const_mul, hz,
    mul_zero, zero_add, mul_pow] at h
  apply le_of_mul_le_mul_left _ (show 0 < a ^ k by unfold a; positivity)
  dsimp only [a] at h ⊢
  linarith only [h]

/-- Strong unique continuation from a point for the localized array. -/
theorem vanishing {R C : ℝ} (hr : 0 < R)
    (hb : ∀ y ∈ Metric.ball x R, source f y ≤ C * energy f y) :
    ∀ᶠ y in 𝓝 x, ∀ i, f i y = 0 := by
  let a := Real.exp 1 / R ^ 2
  have hp : 0 < mask a x x := by simp [mask, radius]
  filter_upwards [(mask_cont a x).continuousAt.eventually (lt_mem_nhds hp)] with y hy
  have hy' : 0 < mask a x y := hy
  apply energy_zero
  by_contra hne
  have he : 0 < ∫ y, testEnergy a x f y :=
    integral_pos_of_integrable_nonneg_ne_zero (ht.energy_cont a) (ht.energy_int a)
      (fun z => mul_nonneg (le_max_right _ _) (energy_nonneg _ _))
      (x := y) (mul_ne_zero hy'.ne' hne)
  have hpow := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
    (eventually_gt_atTop (Real.exp 1 * (∫ y, source f y) / (∫ y, testEnergy a x f y)))
  have hcast : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨k,hk,hc,hk'⟩ := (hpow.and ((hcast.eventually (eventually_ge_atTop C)).and
    (hcast.eventually (eventually_ge_atTop 2)))).exists
  have hl := ht.integral_bound hr hb k (by push_cast; linarith) (by push_cast; linarith)
  exact (not_lt_of_ge hl) ((div_lt_iff₀ he).mp hk)

end Test
end QS.CoreTrace.Radial
end
