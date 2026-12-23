module

public import QS.Lib.AnalyticODE
public import QS.Lib.CauchyKovalevskayaCurve
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The closed meridian at `e = 1/2`, `m = 1`: the roots of the cubic `c(x)` in `x = ρ²` are
`-v, 1/2, 3/2`. The curve is parametrized by the angle `t` of `x = 1 + cos t / 2`, which
builds in the signed square root across the two turning points:
`ρ(t) = √(1 + cos t / 2)`, `z(t) = -(1/4) ∫₀ᵗ (v + cos τ)/√(1 + v + cos τ / 2) dτ`.
It closes when `∫₀^π (v + cos)/√(1 + v + cos / 2) = 0`, which has a root `v ∈ (0, 1)` by the
intermediate value theorem. The arclength reparametrization is analytic by Mathlib's analytic
inverse function theorem. -/

@[expose] public section

namespace QS.UnitShell.Meridian

open Set Filter Topology Real QS.CK
open scoped ContDiff

noncomputable section

/-- The integrand of the height. -/
def w (v t : ℝ) : ℝ := (v + Real.cos t) / Real.sqrt (1 + v + Real.cos t / 2)

/-- The closing integral, `v + 2e⟨cos⟩` up to a positive factor. -/
def closing (v : ℝ) : ℝ := ∫ t in (0 : ℝ)..π, w v t

/-- The radius `ρ = √x`, `x = 1 + cos t / 2`. -/
def rad (t : ℝ) : ℝ := Real.sqrt (1 + Real.cos t / 2)

/-- The primitive of the integrand. -/
def prim (v t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, w v τ

/-- The height. -/
def height (v t : ℝ) : ℝ := -(1 / 4) * prim v t

/-- The meridian by the angle. -/
def curve (v t : ℝ) : ℝ × ℝ := (rad t, height v t)

/-- The derivative of the radius. -/
def rad' (t : ℝ) : ℝ := -Real.sin t / (4 * rad t)

/-- `L = (e² + v + v²/4)^(-1/2)` at `e = 1/2`. -/
def scale (v : ℝ) : ℝ := 1 / Real.sqrt (1 / 4 + v + v ^ 2 / 4)

/-- `P(0) = Pm/2·2`, `K(0) = L(1 - v/2)`, `a(0) = mL²v(1 - e²)` at `m = 1`, `e = 1/2`. -/
def P0 (v : ℝ) : ℝ := 2 * scale v
def K0 (v : ℝ) : ℝ := scale v * (1 - v / 2)
def a0 (v : ℝ) : ℝ := 3 * scale v ^ 2 * v / 4

/-! ### Elementary facts -/

theorem one_add_cos_half_pos (t : ℝ) : 0 < 1 + Real.cos t / 2 := by
  have := Real.neg_one_le_cos t
  linarith

theorem rad_pos (t : ℝ) : 0 < rad t := Real.sqrt_pos.mpr (one_add_cos_half_pos t)

theorem rad_sq (t : ℝ) : rad t ^ 2 = 1 + Real.cos t / 2 :=
  Real.sq_sqrt (one_add_cos_half_pos t).le

theorem w_den_pos {v : ℝ} (hv : 0 ≤ v) (t : ℝ) : 0 < 1 + v + Real.cos t / 2 := by
  have := one_add_cos_half_pos t
  linarith

theorem scale_sq {v : ℝ} (hv : 0 ≤ v) : scale v ^ 2 * (1 / 4 + v + v ^ 2 / 4) = 1 := by
  have hp : 0 < 1 / 4 + v + v ^ 2 / 4 := by positivity
  simp only [scale, div_pow, one_pow, Real.sq_sqrt hp.le]
  field_simp

theorem scale_pos (v : ℝ) (hv : 0 ≤ v) : 0 < scale v := by
  have hp : 0 < 1 / 4 + v + v ^ 2 / 4 := by positivity
  simp only [scale]
  positivity

theorem a0_pos {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : 0 < a0 v := by
  have := scale_pos v hv.1.le
  simp only [a0]
  have := hv.1
  positivity

/-- `a(0) < x₋ = 1/2 ≤ ρ²`. -/
theorem a0_lt {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (t : ℝ) : a0 v < rad t ^ 2 := by
  have hs := scale_sq hv.1.le
  have hl : a0 v < 1 / 2 := by
    have hp : 0 < 1 / 4 + v + v ^ 2 / 4 := by nlinarith [hv.1]
    have key : 3 * v / 4 < (1 / 2) * (1 / 4 + v + v ^ 2 / 4) := by nlinarith [hv.1, hv.2]
    have h2 : a0 v * (1 / 4 + v + v ^ 2 / 4) = 3 * v / 4 := by
      simp only [a0]; linear_combination (3 * v / 4) * hs
    nlinarith
  rw [rad_sq]
  have := Real.neg_one_le_cos t
  linarith

/-! ### Analyticity and derivatives -/

theorem w_analytic {v : ℝ} (hv : 0 ≤ v) (t : ℝ) : AnalyticAt ℝ (w v) t := by
  have hc : AnalyticAt ℝ (fun t => 1 + v + Real.cos t / 2) t :=
    analyticAt_const.fun_add Real.analyticAt_cos.div_const
  have hs : AnalyticAt ℝ (fun t => Real.sqrt (1 + v + Real.cos t / 2)) t :=
    (hc.contDiffAt.sqrt (w_den_pos hv t).ne').analyticAt
  exact (analyticAt_const.fun_add Real.analyticAt_cos).fun_div hs
    (Real.sqrt_pos.mpr (w_den_pos hv t)).ne'

theorem w_continuous {v : ℝ} (hv : 0 ≤ v) : Continuous (w v) :=
  continuous_iff_continuousAt.mpr fun t => (w_analytic hv t).continuousAt

theorem rad_analytic (t : ℝ) : AnalyticAt ℝ rad t := by
  have hc : AnalyticAt ℝ (fun t => 1 + Real.cos t / 2) t :=
    analyticAt_const.fun_add Real.analyticAt_cos.div_const
  exact (hc.contDiffAt.sqrt (one_add_cos_half_pos t).ne').analyticAt

theorem height_analytic {v : ℝ} (hv : 0 ≤ v) (t : ℝ) : AnalyticAt ℝ (height v) t :=
  analyticAt_const.fun_mul (AnalyticODE.analyticAt_primitive (w_analytic hv) 0 t)

theorem hasDerivAt_rad (t : ℝ) : HasDerivAt rad (rad' t) t := by
  have h1 : HasDerivAt (fun t => 1 + Real.cos t / 2) (-Real.sin t / 2) t := by
    have := ((Real.hasDerivAt_cos t).div_const 2).const_add 1
    convert this using 1
  have := h1.sqrt (one_add_cos_half_pos t).ne'
  have hs : 0 < Real.sqrt (1 + Real.cos t / 2) := rad_pos t
  have e : rad' t = (-Real.sin t / 2) / (2 * Real.sqrt (1 + Real.cos t / 2)) := by
    simp only [rad', rad]
    field_simp
    ring
  rw [e]
  exact this

theorem hasDerivAt_prim {v : ℝ} (hv : 0 ≤ v) (t : ℝ) : HasDerivAt (prim v) (w v t) t := by
  have hc := w_continuous hv
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem hasDerivAt_height {v : ℝ} (hv : 0 ≤ v) (t : ℝ) :
    HasDerivAt (height v) (-(1 / 4) * w v t) t :=
  (hasDerivAt_prim hv t).const_mul (-(1 / 4))

theorem hasDerivAt_curve {v : ℝ} (hv : 0 ≤ v) (t : ℝ) :
    HasDerivAt (curve v) (rad' t, -(1 / 4) * w v t) t :=
  (hasDerivAt_rad t).prodMk (hasDerivAt_height hv t)

theorem curve_analytic {v : ℝ} (hv : 0 ≤ v) (t : ℝ) : AnalyticAt ℝ (curve v) t :=
  (rad_analytic t).prod (height_analytic hv t)

/-- The angle parametrization is regular: `ρ' = 0` only where `cos t = ±1`, and there
`w = (v ± 1)/√(…) ≠ 0`. -/
theorem speed_pos {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    0 < lengthSq (rad' t, -(1 / 4) * w v t) := by
  simp only [lengthSq]
  by_contra hle
  rw [not_lt] at hle
  have ha : rad' t ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (-(1 / 4) * w v t)]) (sq_nonneg _)
  have hb : (-(1 / 4) * w v t) ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (rad' t)]) (sq_nonneg _)
  have hr := rad_pos t
  have hd := Real.sqrt_pos.mpr (w_den_pos hv.1.le t)
  have hs : Real.sin t = 0 := by
    have : rad' t = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ha
    simp only [rad', div_eq_zero_iff, neg_eq_zero] at this
    rcases this with h | h
    · exact h
    · linarith
  have hw : v + Real.cos t = 0 := by
    have h0 : -(1 / 4) * w v t = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hb
    have : w v t = 0 := by linarith
    simp only [w, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · linarith
  have := Real.sin_sq_add_cos_sq t
  rw [hs, show Real.cos t = -v by linarith] at this
  nlinarith [hv.1, hv.2]

/-! ### The closing parameter -/

theorem continuousOn_closing : ContinuousOn closing (Icc 0 1) := by
  have hden : ∀ p : ℝ × ℝ, 0 < 1 + max p.1 0 + Real.cos p.2 / 2 :=
    fun p => w_den_pos (le_max_right _ _) p.2
  have hg : Continuous (Function.uncurry fun v t => w (max v 0) t) := by
    show Continuous (fun p : ℝ × ℝ =>
      (max p.1 0 + Real.cos p.2) / Real.sqrt (1 + max p.1 0 + Real.cos p.2 / 2))
    refine ((continuous_fst.max continuous_const).add (Real.continuous_cos.comp continuous_snd)).div
      ?_ (fun p => (Real.sqrt_pos.mpr (hden p)).ne')
    exact ((continuous_const.add (continuous_fst.max continuous_const)).add
      ((Real.continuous_cos.comp continuous_snd).div_const 2)).sqrt
  have hc : Continuous fun v => ∫ t in (0 : ℝ)..π, w (max v 0) t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 π
  refine hc.continuousOn.congr fun v hv => ?_
  simp only [closing, max_eq_left hv.1]

/-- At `v = 1` the integrand `(1 + cos)/√(…)` is positive inside. -/
theorem closing_one : 0 < closing 1 := by
  have hc := w_continuous (zero_le_one' ℝ)
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
    (fun t ht => ?_) Real.pi_pos
  have h1 : Real.cos π < Real.cos t := Real.cos_lt_cos_of_nonneg_of_le_pi ht.1.le le_rfl ht.2
  rw [Real.cos_pi] at h1
  have := w_den_pos (zero_le_one' ℝ) t
  simp only [w]
  exact div_pos (by linarith) (Real.sqrt_pos.mpr this)

/-- `∫₀^π cos t / √(1 + cos t / 2) dt < 0`, by pairing `t` with `π - t`. -/
theorem closing_zero : closing 0 < 0 := by
  have hc := w_continuous (le_refl (0 : ℝ))
  have hc' : Continuous fun t => w 0 (π - t) := hc.comp (continuous_const.sub continuous_id)
  have hsplit : closing 0 = ∫ t in (0 : ℝ)..π / 2, (w 0 t + w 0 (π - t)) := by
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_left (fun t => w 0 t) π]
    simp only [closing]
    rw [show π - π / 2 = π / 2 by ring, sub_zero,
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)]
  have hneg : 0 < ∫ t in (0 : ℝ)..π / 2, -(w 0 t + w 0 (π - t)) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (((hc.add hc').neg).intervalIntegrable _ _) (fun t ht => ?_) (by positivity)
    have hcos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hcos1 : Real.cos t ≤ 1 := Real.cos_le_one t
    simp only [w, Real.cos_pi_sub, zero_add, add_zero]
    have h2 : 0 < 1 + -Real.cos t / 2 := by linarith
    have hlt : Real.sqrt (1 + -Real.cos t / 2) < Real.sqrt (1 + Real.cos t / 2) :=
      Real.sqrt_lt_sqrt h2.le (by linarith)
    have hs2 := Real.sqrt_pos.mpr h2
    have := div_lt_div_of_pos_left hcos hs2 hlt
    rw [neg_div]
    linarith
  rw [intervalIntegral.integral_neg] at hneg
  rw [hsplit]
  linarith

/-- **The closing parameter** `v ∈ (0, 1)`. -/
theorem exists_closing : ∃ v ∈ Ioo (0 : ℝ) 1, closing v = 0 := by
  have := intermediate_value_Ioo (zero_le_one' ℝ) continuousOn_closing
  exact this ⟨closing_zero, closing_one⟩

/-! ### Periodicity and embedding -/

theorem integral_w_period {v : ℝ} (hv : 0 ≤ v) (hc : closing v = 0) (t : ℝ) :
    ∫ τ in t..t + 2 * π, w v τ = 0 := by
  have hper : Function.Periodic (w v) (2 * π) := fun τ => by simp only [w, Real.cos_add_two_pi]
  have hcont := w_continuous hv
  rw [hper.intervalIntegral_add_eq t (-π), show -π + 2 * π = π by ring,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]
  have heven : ∫ τ in (-π)..0, w v τ = ∫ τ in (0 : ℝ)..π, w v τ := by
    have : ∫ τ in (-π)..0, w v τ = ∫ τ in (-π)..0, w v (-τ) :=
      intervalIntegral.integral_congr fun τ _ => by simp only [w, Real.cos_neg]
    rw [this, intervalIntegral.integral_comp_neg]
    simp
  rw [heven]
  simp only [closing] at hc
  rw [hc]
  ring

theorem prim_periodic {v : ℝ} (hv : 0 ≤ v) (hc : closing v = 0) :
    Function.Periodic (prim v) (2 * π) := fun s => by
  have hcont := w_continuous hv
  simp only [prim]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := s) (hcont.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _), integral_w_period hv hc s, add_zero]

theorem prim_neg (v t : ℝ) : prim v (-t) = -prim v t := by
  simp only [prim]
  have : ∫ τ in (0 : ℝ)..-t, w v τ = ∫ τ in (0 : ℝ)..-t, w v (-τ) :=
    intervalIntegral.integral_congr fun τ _ => by simp only [w, Real.cos_neg]
  rw [this, intervalIntegral.integral_comp_neg, neg_neg, neg_zero, intervalIntegral.integral_symm]

theorem curve_periodic {v : ℝ} (hv : 0 ≤ v) (hc : closing v = 0) :
    Function.Periodic (curve v) (2 * π) := fun t => by
  simp only [curve, rad, height, Real.cos_add_two_pi, prim_periodic hv hc t]

/-- The cumulative integral has strict sign inside `(0, π)`. -/
theorem prim_pos {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (hc : closing v = 0) {s : ℝ}
    (hs : s ∈ Ioo 0 π) : 0 < prim v s := by
  have hcont := w_continuous hv.1.le
  simp only [prim]
  by_cases h : 0 ≤ v + Real.cos s
  · refine intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable _ _)
      (fun τ hτ => ?_) hs.1
    have : Real.cos s < Real.cos τ := Real.cos_lt_cos_of_nonneg_of_le_pi hτ.1.le hs.2.le hτ.2
    exact div_pos (by linarith) (Real.sqrt_pos.mpr (w_den_pos hv.1.le τ))
  · rw [not_le] at h
    have hsplit : ∫ τ in (0 : ℝ)..s, w v τ = -∫ τ in s..π, w v τ := by
      have := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 s)
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) s π)
      simp only [closing] at hc
      linarith
    rw [hsplit, ← intervalIntegral.integral_neg]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ((hcont.neg).intervalIntegrable _ _)
      (fun τ hτ => ?_) hs.2
    have : Real.cos τ < Real.cos s := Real.cos_lt_cos_of_nonneg_of_le_pi hs.1.le hτ.2.le hτ.1
    have hw : w v τ < 0 :=
      div_neg_of_neg_of_pos (by linarith) (Real.sqrt_pos.mpr (w_den_pos hv.1.le τ))
    linarith

/-- The zeros of the cumulative integral are the multiples of `π`. -/
theorem prim_eq_zero {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (hc : closing v = 0) {t : ℝ}
    (h : prim v t = 0) : ∃ j : ℤ, t = (j : ℝ) * π := by
  have hpi := Real.pi_pos
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌊(t + π) / (2 * π)⌋ := ⟨_, rfl⟩
  have h1 : (m : ℝ) ≤ (t + π) / (2 * π) := hm ▸ Int.floor_le _
  have h2 : (t + π) / (2 * π) < m + 1 := hm ▸ Int.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, t₁ = t - m * (2 * π) := ⟨_, rfl⟩
  have hI : prim v t₁ = 0 := by
    have := (prim_periodic hv.1.le hc).int_mul m t₁
    rw [show t₁ + m * (2 * π) = t by rw [ht₁]; ring] at this
    rw [← this]
    exact h
  rcases lt_trichotomy t₁ 0 with hlt | heq | hgt
  · rcases eq_or_lt_of_le (show -π ≤ t₁ by rw [ht₁]; linarith) with he | hlt'
    · exact ⟨2 * m - 1, by push_cast; linarith⟩
    · have := prim_pos hv hc (s := -t₁) ⟨by linarith, by linarith⟩
      rw [prim_neg] at this
      linarith
  · exact ⟨2 * m, by push_cast; linarith⟩
  · have := prim_pos hv hc ⟨hgt, by rw [ht₁]; linarith⟩
    linarith

/-- Embedding modulo `2π`: `ρ` fixes `cos t`, and the odd height vanishes only on `πℤ`. -/
theorem curve_injective {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (hc : closing v = 0) (t t' : ℝ)
    (h : curve v t = curve v t') : ∃ k : ℤ, t - t' = (k : ℝ) * (2 * π) := by
  simp only [curve, Prod.mk.injEq] at h
  obtain ⟨hr, hz⟩ := h
  have hcos : Real.cos t = Real.cos t' := by
    have := congrArg (· ^ 2) hr
    simp only [rad_sq] at this
    linarith
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos
  · exact ⟨-k, by rw [hk]; push_cast; ring⟩
  · have h1 : prim v t' = prim v (-t) := by
      rw [hk, show 2 * (k : ℝ) * π - t = -t + (k : ℝ) * (2 * π) by ring]
      exact (prim_periodic hv.1.le hc).int_mul k (-t)
    have h2 := prim_neg v t
    simp only [height] at hz
    have hIt : prim v t = 0 := by linarith
    obtain ⟨j, hj⟩ := prim_eq_zero hv hc hIt
    exact ⟨j - k, by rw [hk, hj]; push_cast; ring⟩

/-! ### Arclength -/

/-- **Analytic arclength reparametrization** of a regular, periodic, analytic plane curve that is
embedded modulo its period. -/
theorem exists_arclength {c c' : ℝ → ℝ × ℝ} {p : ℝ} (hp : 0 < p) (hper : Function.Periodic c p)
    (han : ∀ t, AnalyticAt ℝ c t) (hd : ∀ t, HasDerivAt c (c' t) t)
    (hreg : ∀ t, 0 < lengthSq (c' t))
    (hinj : ∀ t t', c t = c t' → ∃ k : ℤ, t - t' = (k : ℝ) * p) :
    ∃ (L : ℝ) (γ : ℝ → ℝ × ℝ) (T : ℝ → ℝ), 0 < L ∧ Function.Periodic γ L ∧
      (∀ s, AnalyticAt ℝ γ s) ∧ (∀ s r, γ s = γ r → ∃ k : ℤ, s - r = (k : ℝ) * L) ∧
      (∀ s, lengthSq (deriv γ s) = 1) ∧ Continuous T ∧ (∀ s, γ s = c (T s)) ∧
      Function.Surjective T := by
  have hc'eq : ∀ t, deriv c t = c' t := fun t => (hd t).deriv
  have hc'an : ∀ t, AnalyticAt ℝ c' t := fun t =>
    (han t).deriv.congr (Eventually.of_forall hc'eq)
  have hc'per : Function.Periodic c' p := fun t => by
    have h1 : HasDerivAt (fun s => c (s + p)) (c' (t + p)) t := by
      have := HasDerivAt.scomp t (hd (t + p)) ((hasDerivAt_id t).add_const p)
      simpa [Function.comp_def] using this
    have h2 : (fun s => c (s + p)) = c := funext hper
    rw [h2] at h1
    exact h1.unique (hd t)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → ℝ, σ = fun t => Real.sqrt (lengthSq (c' t)) := ⟨_, rfl⟩
  have hσan : ∀ t, AnalyticAt ℝ σ t := fun t => by
    have h1 : AnalyticAt ℝ (fun t => lengthSq (c' t)) t := by
      simp only [lengthSq]
      have := hc'an t
      exact ((analyticAt_fst.comp this).fun_pow 2).fun_add ((analyticAt_snd.comp this).fun_pow 2)
    rw [hσ]
    exact (h1.contDiffAt.sqrt (hreg t).ne').analyticAt
  have hσpos : ∀ t, 0 < σ t := fun t => by rw [hσ]; exact Real.sqrt_pos.mpr (hreg t)
  have hσc : Continuous σ := continuous_iff_continuousAt.mpr fun t => (hσan t).continuousAt
  have hσper : Function.Periodic σ p := fun t => by rw [hσ]; simp only [hc'per t]
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ, S = fun t => ∫ τ in (0 : ℝ)..t, σ τ := ⟨_, rfl⟩
  have hSd : ∀ t, HasDerivAt S (σ t) t := fun t => by
    rw [hS]
    exact intervalIntegral.integral_hasDerivAt_right (hσc.intervalIntegrable 0 t)
      hσc.aestronglyMeasurable.stronglyMeasurableAtFilter hσc.continuousAt
  have hSan : ∀ t, AnalyticAt ℝ S t := fun t => by
    rw [hS]; exact AnalyticODE.analyticAt_primitive hσan 0 t
  have hSmono : StrictMono S :=
    strictMono_of_deriv_pos fun t => by rw [(hSd t).deriv]; exact hσpos t
  have hS0 : S 0 = 0 := by rw [hS]; exact intervalIntegral.integral_same
  have hLpos : 0 < S p := by have := hSmono hp; rwa [hS0] at this
  have hSadd : ∀ t, S (t + p) = S t + S p := fun t => by
    rw [hS]
    show ∫ τ in (0 : ℝ)..t + p, σ τ = (∫ τ in (0 : ℝ)..t, σ τ) + ∫ τ in (0 : ℝ)..p, σ τ
    rw [← intervalIntegral.integral_add_adjacent_intervals (hσc.intervalIntegrable 0 t)
      (hσc.intervalIntegrable t (t + p)), hσper.intervalIntegral_add_eq t 0, zero_add]
  have hSint : ∀ (k : ℤ) t, S (t + k * p) = S t + k * S p := by
    have hD : Function.Periodic (fun t => S t - S p / p * t) p := fun t => by
      simp only
      rw [hSadd]
      field_simp
      ring
    intro k t
    have h1 : S (t + k * p) - S p / p * (t + k * p) = S t - S p / p * t := hD.int_mul k t
    have e : S p / p * (t + k * p) - S p / p * t = k * S p := by field_simp; ring
    linarith
  have hScont : Continuous S := continuous_iff_continuousAt.mpr fun t => (hSd t).continuousAt
  have hSsurj : Function.Surjective S := fun y => by
    obtain ⟨n, hn⟩ := exists_nat_gt (|y| / S p)
    have hn' : |y| < n * S p := (div_lt_iff₀ hLpos).mp hn
    have hA : S (-(n : ℝ) * p) = -(n : ℝ) * S p := by
      have := hSint (-(n : ℤ)) 0
      rw [zero_add, hS0, zero_add] at this
      push_cast at this
      exact this
    have hB : S ((n : ℝ) * p) = (n : ℝ) * S p := by
      have := hSint (n : ℤ) 0
      rw [zero_add, hS0, zero_add] at this
      push_cast at this
      exact this
    have hy := abs_lt.mp hn'
    have hle : -(n : ℝ) * p ≤ (n : ℝ) * p := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hmem : y ∈ Icc (S (-(n : ℝ) * p)) (S ((n : ℝ) * p)) :=
      ⟨by rw [hA]; linarith [hy.1], by rw [hB]; linarith [hy.2]⟩
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle hScont.continuousOn hmem
    exact ⟨x, hx⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ ≃o ℝ, e = StrictMono.orderIsoOfSurjective S hSmono hSsurj :=
    ⟨_, rfl⟩
  have heS : (e : ℝ → ℝ) = S := by rw [he]; rfl
  have hST : ∀ s, S (e.symm s) = s := fun s => by
    rw [← heS]; exact e.apply_symm_apply s
  have hTS : ∀ t, e.symm (S t) = t := fun t => by
    rw [← heS]; exact e.symm_apply_apply t
  have hTc : Continuous e.symm := e.symm.continuous
  have hTan : ∀ s, AnalyticAt ℝ e.symm s := by
    have hd' : ∀ x, HasDerivAt (e.toHomeomorph : ℝ → ℝ) (σ x) x := fun x => by
      rw [OrderIso.coe_toHomeomorph, heS]; exact hSd x
    have hcd : ContDiff ℝ ω (e.toHomeomorph : ℝ → ℝ) := by
      rw [OrderIso.coe_toHomeomorph, heS]
      exact AnalyticOnNhd.contDiff fun x _ => hSan x
    have := Homeomorph.contDiff_symm_deriv (f := e.toHomeomorph) (f' := σ)
      (fun x => (hσpos x).ne') hd' hcd
    rw [OrderIso.coe_toHomeomorph_symm] at this
    intro s
    exact (this.contDiffAt (x := s)).analyticAt
  have hTd : ∀ s, HasDerivAt e.symm (σ (e.symm s))⁻¹ s := fun s =>
    HasDerivAt.of_local_left_inverse hTc.continuousAt (hSd (e.symm s)) (hσpos _).ne'
      (Eventually.of_forall hST)
  refine ⟨S p, fun s => c (e.symm s), e.symm, hLpos, ?_, ?_, ?_, ?_, hTc, fun s => rfl,
    e.symm.surjective⟩
  · intro s
    have h1 : e.symm (s + S p) = e.symm s + p := by
      have := hTS (e.symm s + p)
      rw [hSadd, hST] at this
      exact this
    show c (e.symm (s + S p)) = c (e.symm s)
    rw [h1, hper]
  · intro s
    exact (han (e.symm s)).comp (hTan s)
  · intro s r h
    have h' : c (e.symm s) = c (e.symm r) := h
    obtain ⟨k, hk⟩ := hinj _ _ h'
    refine ⟨k, ?_⟩
    have h1 : e.symm s = e.symm r + k * p := by linarith
    have := congrArg S h1
    rw [hST, hSint, hST] at this
    linarith
  · intro s
    have hγd : HasDerivAt (fun s => c (e.symm s)) ((σ (e.symm s))⁻¹ • c' (e.symm s)) s :=
      HasDerivAt.scomp s (hd (e.symm s)) (hTd s)
    rw [hγd.deriv]
    have hσs : σ (e.symm s) ^ 2 = lengthSq (c' (e.symm s)) := by
      rw [hσ]; exact Real.sq_sqrt (hreg _).le
    simp only [lengthSq] at hσs ⊢
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hne := (hσpos (e.symm s)).ne'
    field_simp
    linarith [hσs]

/-- The closed meridian by arclength. -/
theorem arclength {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (hc : closing v = 0) :
    ∃ (L : ℝ) (γ : ℝ → ℝ × ℝ) (T : ℝ → ℝ), 0 < L ∧ Function.Periodic γ L ∧
      (∀ s, AnalyticAt ℝ γ s) ∧ (∀ s r, γ s = γ r → ∃ k : ℤ, s - r = (k : ℝ) * L) ∧
      (∀ s, lengthSq (deriv γ s) = 1) ∧ Continuous T ∧ (∀ s, γ s = curve v (T s)) ∧
      Function.Surjective T :=
  exists_arclength (by positivity) (curve_periodic hv.1.le hc) (curve_analytic hv.1.le)
    (hasDerivAt_curve hv.1.le) (speed_pos hv) (curve_injective hv hc)

end

end QS.UnitShell.Meridian
