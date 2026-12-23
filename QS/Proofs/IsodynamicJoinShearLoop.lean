module

public import QS.Proofs.IsodynamicJoinShearAlgebra
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! The integral of a function of `x` over one period of the planar system of
`IsodynamicJoinGeometry`, `x' = 2λq`, `q' = λ c'(x)`, `q² = c(x)`, with
`c(r) = (P²/4)(r - x₀)(r - a)(b - r)` and a time change `λ` without zeros.

The angle `φ` with `x = meridianX a b φ` (`loop_angle`) solves `φ' = λ |P| √(x - x₀)`. It is
built as an integral; `(cos φ, sin φ)` and `(C, S) = ((2x - a - b)/(b - a), -q/κ(x))` solve
the same rotation equation, so `⟨(C, S), (cos φ, sin φ)⟩` is constant `= 1`. No complex lift,
no ODE uniqueness theorem and no improper integral. `loop_integral`: if the orbit first
returns to its start at `2π`, then
`∫₀^{2π} H(x) |λ| = (2/|P|) ∫₀^π H(meridianX a b t)/√(meridianX a b t - x₀) dt`. -/

public section

namespace QS.JoinShear

open Real Set

/-- A continuous function without zeros on `ℝ` has one sign. -/
theorem sign_const {l : ℝ → ℝ} (hl : Continuous l) (h0 : ∀ ϑ, l ϑ ≠ 0) :
    (∀ ϑ, 0 < l ϑ) ∨ (∀ ϑ, l ϑ < 0) := by
  have hne : ∀ ϑ, ¬ (l 0 < 0 ∧ 0 < l ϑ) ∧ ¬ (0 < l 0 ∧ l ϑ < 0) := by
    intro ϑ
    have hivt := intermediate_value_uIcc (a := 0) (b := ϑ) hl.continuousOn
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨c, -, hc⟩ := hivt (Set.mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩))
      exact h0 c hc
    · rintro ⟨h1, h2⟩
      obtain ⟨c, -, hc⟩ := hivt (Set.mem_uIcc.2 (Or.inr ⟨h2.le, h1.le⟩))
      exact h0 c hc
  rcases lt_or_gt_of_ne (h0 0) with h | h
  · right; intro ϑ
    rcases lt_or_gt_of_ne (h0 ϑ) with h' | h'
    · exact h'
    · exact absurd ⟨h, h'⟩ (hne ϑ).1
  · left; intro ϑ
    rcases lt_or_gt_of_ne (h0 ϑ) with h' | h'
    · exact absurd ⟨h, h'⟩ (hne ϑ).2
    · exact h'

/-- The algebra of `S' = ω C` for `S = -q/κ(x)`, `κ = |P| d √(x - x₀)/4`. -/
theorem loop_S_deriv_alg {l g f r Q P' d a b x₀ : ℝ} (hr : 0 < r) (hP : 0 < P') (hd : 0 < d)
    (hrr : r ^ 2 = f - x₀) (hgc : g ^ 2 = P' ^ 2 / 4 * ((f - x₀) * (f - a) * (b - f)))
    (hdab : d = b - a) (hQ : Q = (f - a) * (b - f) + (f - x₀) * (b - f) - (f - x₀) * (f - a)) :
    (-(l * (P' ^ 2 / 4 * Q)) * (P' * d / 4 * r) -
        -g * (P' * d / 4 * (2 * l * g / (2 * r)))) / (P' * d / 4 * r) ^ 2 =
      l * P' * r * ((2 * f - a - b) / d) := by
  have hf : f = r ^ 2 + x₀ := by linarith
  subst hf hdab hQ
  rw [div_eq_iff (by positivity)]
  field_simp
  rw [hgc]
  ring

/-- **The angle of the orbit.** -/
theorem loop_angle {P x₀ a b : ℝ} (hP : P ≠ 0) (hx₀ : x₀ < a) (hab : a < b) {f g l : ℝ → ℝ}
    (hl : Continuous l) (hf : ∀ ϑ, HasDerivAt f (2 * l ϑ * g ϑ) ϑ)
    (hg : ∀ ϑ, HasDerivAt g (l ϑ * (P ^ 2 / 4 * ((f ϑ - a) * (b - f ϑ) + (f ϑ - x₀) * (b - f ϑ) -
      (f ϑ - x₀) * (f ϑ - a)))) ϑ)
    (hgc : ∀ ϑ, g ϑ ^ 2 = P ^ 2 / 4 * ((f ϑ - x₀) * (f ϑ - a) * (b - f ϑ)))
    (hfab : ∀ ϑ, f ϑ ∈ Icc a b) :
    ∃ φ : ℝ → ℝ, (∀ ϑ, HasDerivAt φ (l ϑ * |P| * √(f ϑ - x₀)) ϑ) ∧
      (∀ ϑ, cos (φ ϑ) = (2 * f ϑ - a - b) / (b - a)) ∧
      (∀ ϑ, sin (φ ϑ) = -g ϑ / (|P| * (b - a) / 4 * √(f ϑ - x₀))) := by
  have hd : 0 < b - a := by linarith
  have hP' : 0 < |P| := abs_pos.2 hP
  have hfx : ∀ ϑ, 0 < f ϑ - x₀ := fun ϑ => by linarith [(hfab ϑ).1]
  have hr : ∀ ϑ, 0 < √(f ϑ - x₀) := fun ϑ => Real.sqrt_pos.2 (hfx ϑ)
  have hrr : ∀ ϑ, √(f ϑ - x₀) ^ 2 = f ϑ - x₀ := fun ϑ => Real.sq_sqrt (hfx ϑ).le
  have hgc' : ∀ ϑ, g ϑ ^ 2 = |P| ^ 2 / 4 * ((f ϑ - x₀) * (f ϑ - a) * (b - f ϑ)) := fun ϑ => by
    rw [sq_abs]; exact hgc ϑ
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun ϑ => (hf ϑ).continuousAt
  have hgcont : Continuous g := continuous_iff_continuousAt.2 fun ϑ => (hg ϑ).continuousAt
  set C : ℝ → ℝ := fun ϑ => (2 * f ϑ - a - b) / (b - a) with hC
  set κ : ℝ → ℝ := fun ϑ => |P| * (b - a) / 4 * √(f ϑ - x₀) with hκ
  set S : ℝ → ℝ := fun ϑ => -g ϑ / κ ϑ with hS
  set ω : ℝ → ℝ := fun ϑ => l ϑ * |P| * √(f ϑ - x₀) with hω
  have hκpos : ∀ ϑ, 0 < κ ϑ := fun ϑ => by simp only [hκ]; have := hr ϑ; positivity
  -- the unit circle
  have hunit : ∀ ϑ, C ϑ ^ 2 + S ϑ ^ 2 = 1 := by
    intro ϑ
    have hS2 : S ϑ ^ 2 = g ϑ ^ 2 / κ ϑ ^ 2 := by simp only [hS]; rw [neg_div, neg_sq, div_pow]
    have hκ2 : κ ϑ ^ 2 = |P| ^ 2 * (b - a) ^ 2 / 16 * (f ϑ - x₀) := by
      simp only [hκ]; rw [mul_pow, hrr ϑ]; ring
    rw [hS2, hκ2, hgc' ϑ]
    simp only [hC]
    have := hfx ϑ
    field_simp
    ring
  -- the rotation equation
  have hC' : ∀ ϑ, HasDerivAt C (-ω ϑ * S ϑ) ϑ := by
    intro ϑ
    have h := (((hf ϑ).const_mul 2).sub_const a |>.sub_const b).div_const (b - a)
    convert h using 1
    simp only [hω, hS, hκ]
    have := hr ϑ
    field_simp
    ring
  have hS' : ∀ ϑ, HasDerivAt S (ω ϑ * C ϑ) ϑ := by
    intro ϑ
    have hsq : HasDerivAt (fun y => √(f y - x₀)) (2 * l ϑ * g ϑ / (2 * √(f ϑ - x₀))) ϑ :=
      ((hf ϑ).sub_const x₀).sqrt (hfx ϑ).ne'
    have hκ' : HasDerivAt κ (|P| * (b - a) / 4 * (2 * l ϑ * g ϑ / (2 * √(f ϑ - x₀)))) ϑ :=
      hsq.const_mul _
    have h := (hg ϑ).neg.div hκ' (hκpos ϑ).ne'
    convert h using 1
    simp only [hω, hC, hκ, Pi.neg_apply]
    rw [← sq_abs P]
    exact (loop_S_deriv_alg (l := l ϑ) (hr ϑ) hP' hd (hrr ϑ) (hgc' ϑ) rfl rfl).symm
  -- the angle
  have hωc : Continuous ω := by
    simp only [hω]
    exact (hl.mul continuous_const).mul (Real.continuous_sqrt.comp (hfc.sub continuous_const))
  have hC0 : C 0 ∈ Icc (-1 : ℝ) 1 := by
    have h := hunit 0
    constructor <;> nlinarith [sq_nonneg (S 0), sq_nonneg (C 0 + 1), sq_nonneg (C 0 - 1)]
  obtain ⟨φ₀, hφ₀c, hφ₀s⟩ : ∃ φ₀, cos φ₀ = C 0 ∧ sin φ₀ = S 0 := by
    have hsqrt : √(1 - C 0 ^ 2) = |S 0| := by
      rw [show 1 - C 0 ^ 2 = S 0 ^ 2 by linarith [hunit 0], Real.sqrt_sq_eq_abs]
    by_cases hS0 : 0 ≤ S 0
    · refine ⟨arccos (C 0), Real.cos_arccos hC0.1 hC0.2, ?_⟩
      rw [Real.sin_arccos, hsqrt, abs_of_nonneg hS0]
    · refine ⟨-arccos (C 0), by rw [Real.cos_neg, Real.cos_arccos hC0.1 hC0.2], ?_⟩
      rw [Real.sin_neg, Real.sin_arccos, hsqrt, abs_of_neg (lt_of_not_ge hS0), neg_neg]
  set φ : ℝ → ℝ := fun ϑ => φ₀ + ∫ s in (0 : ℝ)..ϑ, ω s with hφ
  have hφ' : ∀ ϑ, HasDerivAt φ (ω ϑ) ϑ := fun ϑ =>
    ((hωc.integral_hasStrictDerivAt 0 ϑ).hasDerivAt).const_add φ₀
  have hφ0 : φ 0 = φ₀ := by simp [hφ]
  -- `⟨(C, S), (cos φ, sin φ)⟩` is constant
  have hdot : ∀ ϑ, C ϑ * cos (φ ϑ) + S ϑ * sin (φ ϑ) = 1 := by
    have hD : ∀ ϑ, HasDerivAt (fun y => C y * cos (φ y) + S y * sin (φ y)) 0 ϑ := by
      intro ϑ
      have h1 := (hC' ϑ).mul ((hφ' ϑ).cos)
      have h2 := (hS' ϑ).mul ((hφ' ϑ).sin)
      convert h1.add h2 using 1
      ring
    intro ϑ
    have := is_const_of_deriv_eq_zero (fun y => (hD y).differentiableAt)
      (fun y => (hD y).deriv) ϑ 0
    rw [this, hφ0, hφ₀c, hφ₀s]
    nlinarith [hunit 0]
  refine ⟨φ, hφ', fun ϑ => ?_, fun ϑ => ?_⟩
  · have h := hdot ϑ
    have h1 := hunit ϑ
    have h2 := Real.cos_sq_add_sin_sq (φ ϑ)
    have : (C ϑ - cos (φ ϑ)) ^ 2 + (S ϑ - sin (φ ϑ)) ^ 2 = 0 := by nlinarith
    have hc : C ϑ - cos (φ ϑ) = 0 := by
      nlinarith [sq_nonneg (C ϑ - cos (φ ϑ)), sq_nonneg (S ϑ - sin (φ ϑ))]
    show cos (φ ϑ) = C ϑ
    linarith
  · have h := hdot ϑ
    have h1 := hunit ϑ
    have h2 := Real.cos_sq_add_sin_sq (φ ϑ)
    have : (C ϑ - cos (φ ϑ)) ^ 2 + (S ϑ - sin (φ ϑ)) ^ 2 = 0 := by nlinarith
    have hc : S ϑ - sin (φ ϑ) = 0 := by
      nlinarith [sq_nonneg (C ϑ - cos (φ ϑ)), sq_nonneg (S ϑ - sin (φ ϑ))]
    show sin (φ ϑ) = S ϑ
    linarith

theorem meridianX_mem {a b : ℝ} (hab : a ≤ b) (t : ℝ) : meridianX a b t ∈ Icc a b := by
  unfold meridianX
  have h1 := Real.neg_one_le_cos t
  have h2 := Real.cos_le_one t
  constructor <;> nlinarith

/-- **Return of the height**. If `(f, g)` returns at `ϑ₁` and `(f, g, z)` at `2π`, with
`z' = H(f) λ`, then `z` returns at `ϑ₁`. The angle `φ` of `loop_angle` advances by `2πk₁` and
by `2πk₂ ≠ 0` (it is strictly monotone); `z = z(0) + ∫_{φ(0)}^{φ} G` with
`G = H(meridianX)/(|P| √(meridianX - x₀))` `2π`-periodic, so `z(2π) - z(0) = k₂ I = 0` gives
`I = 0` and `z(ϑ₁) - z(0) = k₁ I = 0`. -/
theorem loop_return_height {P x₀ a b : ℝ} (hP : P ≠ 0) (hx₀ : x₀ < a) (hab : a < b)
    {f g l z : ℝ → ℝ} (hl : Continuous l) (hl0 : ∀ ϑ, l ϑ ≠ 0)
    (hf : ∀ ϑ, HasDerivAt f (2 * l ϑ * g ϑ) ϑ)
    (hg : ∀ ϑ, HasDerivAt g (l ϑ * (P ^ 2 / 4 * ((f ϑ - a) * (b - f ϑ) + (f ϑ - x₀) * (b - f ϑ) -
      (f ϑ - x₀) * (f ϑ - a)))) ϑ)
    (hgc : ∀ ϑ, g ϑ ^ 2 = P ^ 2 / 4 * ((f ϑ - x₀) * (f ϑ - a) * (b - f ϑ)))
    (hfab : ∀ ϑ, f ϑ ∈ Icc a b) (H : ℝ → ℝ) (hH : Continuous H)
    (hz : ∀ ϑ, HasDerivAt z (H (f ϑ) * l ϑ) ϑ)
    (hper : f (2 * π) = f 0 ∧ g (2 * π) = g 0 ∧ z (2 * π) = z 0)
    {ϑ₁ : ℝ} (hret : f ϑ₁ = f 0 ∧ g ϑ₁ = g 0) : z ϑ₁ = z 0 := by
  obtain ⟨φ, hφ', hcos, hsin⟩ := loop_angle hP hx₀ hab hl hf hg hgc hfab
  have hP' : 0 < |P| := abs_pos.2 hP
  have hpi := Real.pi_pos
  have hfx : ∀ ϑ, 0 < f ϑ - x₀ := fun ϑ => by linarith [(hfab ϑ).1]
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun ϑ => (hf ϑ).continuousAt
  have hfm : ∀ ϑ, f ϑ = meridianX a b (φ ϑ) := by
    intro ϑ; unfold meridianX; rw [hcos ϑ]; field_simp; ring
  -- returns of `(f, g)` are returns of the angle mod `2π`
  have hang : ∀ ϑ, f ϑ = f 0 → g ϑ = g 0 → ∃ k : ℤ, φ ϑ - φ 0 = 2 * π * k := by
    intro ϑ h1 h2
    have hC2 : cos (φ ϑ) = cos (φ 0) := by rw [hcos, hcos, h1]
    have hS2 : sin (φ ϑ) = sin (φ 0) := by rw [hsin, hsin, h1, h2]
    exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hC2 hS2)
  -- the height as an integral over the angle
  set G : ℝ → ℝ := fun θ => H (meridianX a b θ) / (|P| * √(meridianX a b θ - x₀)) with hG
  have hmc : Continuous (meridianX a b) := by unfold meridianX; fun_prop
  have hmx : ∀ θ, 0 < meridianX a b θ - x₀ := fun θ => by
    linarith [(meridianX_mem hab.le θ).1]
  have hGc : Continuous G :=
    (hH.comp hmc).div (continuous_const.mul (Real.continuous_sqrt.comp (hmc.sub continuous_const)))
      (fun θ => (mul_pos hP' (Real.sqrt_pos.2 (hmx θ))).ne')
  have hGper : Function.Periodic G (2 * π) := by
    intro θ; simp only [hG]; unfold meridianX; rw [Real.cos_add_two_pi]
  have hωc : Continuous (fun ϑ => l ϑ * |P| * √(f ϑ - x₀)) :=
    (hl.mul continuous_const).mul (Real.continuous_sqrt.comp (hfc.sub continuous_const))
  have hzφ : ∀ ϑ, z ϑ - z 0 = ∫ θ in φ 0..φ ϑ, G θ := by
    intro ϑ
    rw [← intervalIntegral.integral_comp_mul_deriv (fun x _ => hφ' x) hωc.continuousOn hGc,
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hz x)
        (((hH.comp hfc).mul hl).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [Function.comp, hG]
    rw [← hfm x]
    have := Real.sqrt_pos.2 (hfx x)
    field_simp
  have hsum : ∀ k : ℤ, ∫ θ in φ 0..φ 0 + 2 * π * k, G θ = k * ∫ θ in φ 0..φ 0 + 2 * π, G θ := by
    intro k
    have h := hGper.intervalIntegral_add_zsmul_eq k (φ 0)
      (fun t₁ t₂ => hGc.intervalIntegrable t₁ t₂)
    rw [zsmul_eq_mul, zsmul_eq_mul] at h
    rw [show φ 0 + 2 * π * k = φ 0 + k * (2 * π) by ring, h]
  -- `φ` is strictly monotone, so the return at `2π` has `k₂ ≠ 0`
  have hne : φ (2 * π) ≠ φ 0 := by
    have hω0 : ∀ x, l x * |P| * √(f x - x₀) ≠ 0 := fun x =>
      mul_ne_zero (mul_ne_zero (hl0 x) hP'.ne') (Real.sqrt_pos.2 (hfx x)).ne'
    rcases sign_const hωc hω0 with h | h
    · exact (strictMono_of_deriv_pos (fun x => by rw [(hφ' x).deriv]; exact h x)
        (show (0 : ℝ) < 2 * π by positivity)).ne'
    · exact (strictAnti_of_deriv_neg (fun x => by rw [(hφ' x).deriv]; exact h x)
        (show (0 : ℝ) < 2 * π by positivity)).ne
  obtain ⟨k₂, hk₂⟩ := hang (2 * π) hper.1 hper.2.1
  obtain ⟨k₁, hk₁⟩ := hang ϑ₁ hret.1 hret.2
  have hk₂0 : (k₂ : ℝ) ≠ 0 := by
    intro h0; rw [h0, mul_zero, sub_eq_zero] at hk₂; exact hne hk₂
  have hI : ∫ θ in φ 0..φ 0 + 2 * π, G θ = 0 := by
    have h := hzφ (2 * π)
    rw [hper.2.2, sub_self, show φ (2 * π) = φ 0 + 2 * π * k₂ by linarith, hsum k₂] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hk₂0
  have h := hzφ ϑ₁
  rw [show φ ϑ₁ = φ 0 + 2 * π * k₁ by linarith, hsum k₁, hI, mul_zero] at h
  linarith

/-- **The loop integral**: over one period of the planar system, with first return at `2π`,
`∫₀^{2π} H(x) |λ| = (2/|P|) ∫₀^π H(meridianX a b t)/√(meridianX a b t - x₀)`. -/
theorem loop_integral {P x₀ a b : ℝ} (hP : P ≠ 0) (hx₀ : x₀ < a) (hab : a < b) {f g l : ℝ → ℝ}
    (hl : Continuous l) (hl0 : ∀ ϑ, l ϑ ≠ 0) (hf : ∀ ϑ, HasDerivAt f (2 * l ϑ * g ϑ) ϑ)
    (hg : ∀ ϑ, HasDerivAt g (l ϑ * (P ^ 2 / 4 * ((f ϑ - a) * (b - f ϑ) + (f ϑ - x₀) * (b - f ϑ) -
      (f ϑ - x₀) * (f ϑ - a)))) ϑ)
    (hgc : ∀ ϑ, g ϑ ^ 2 = P ^ 2 / 4 * ((f ϑ - x₀) * (f ϑ - a) * (b - f ϑ)))
    (hfab : ∀ ϑ, f ϑ ∈ Icc a b) (hper : f (2 * π) = f 0 ∧ g (2 * π) = g 0)
    (hret : ∀ ϑ ∈ Ioo 0 (2 * π), ¬ (f ϑ = f 0 ∧ g ϑ = g 0))
    (H : ℝ → ℝ) (hH : ContinuousOn H (Icc a b)) :
    ∫ ϑ in (0 : ℝ)..(2 * π), H (f ϑ) * |l ϑ| =
      2 / |P| * ∫ t in (0 : ℝ)..π, H (meridianX a b t) / √(meridianX a b t - x₀) := by
  obtain ⟨φ, hφ', hcos, hsin⟩ := loop_angle hP hx₀ hab hl hf hg hgc hfab
  have hd : 0 < b - a := by linarith
  have hP' : 0 < |P| := abs_pos.2 hP
  have hpi := Real.pi_pos
  have hfx : ∀ ϑ, 0 < f ϑ - x₀ := fun ϑ => by linarith [(hfab ϑ).1]
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun ϑ => (hf ϑ).continuousAt
  have hfm : ∀ ϑ, f ϑ = meridianX a b (φ ϑ) := by
    intro ϑ; unfold meridianX; rw [hcos ϑ]; field_simp; ring
  -- the sign of `λ`
  obtain ⟨ε, hε, hεl⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ ϑ, 0 < ε * l ϑ := by
    rcases sign_const hl hl0 with h | h
    · exact ⟨1, Or.inl rfl, fun ϑ => by simpa using h ϑ⟩
    · exact ⟨-1, Or.inr rfl, fun ϑ => by have := h ϑ; linarith⟩
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have habs : ∀ ϑ, |l ϑ| = ε * l ϑ := by
    intro ϑ
    rcases hε with rfl | rfl
    · rw [one_mul]; exact abs_of_pos (by simpa using hεl ϑ)
    · rw [abs_of_neg (by have := hεl ϑ; linarith)]; ring
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun ϑ => (hφ' ϑ).continuousAt
  have hmono : StrictMono (fun ϑ => ε * φ ϑ) := by
    apply strictMono_of_deriv_pos
    intro ϑ
    rw [((hφ' ϑ).const_mul ε).deriv]
    have h : ε * (l ϑ * |P| * √(f ϑ - x₀)) = (ε * l ϑ) * |P| * √(f ϑ - x₀) := by ring
    rw [h]
    exact mul_pos (mul_pos (hεl ϑ) hP') (Real.sqrt_pos.2 (hfx ϑ))
  -- the angle advances by `2πε` over the period
  have hC2 : cos (φ (2 * π)) = cos (φ 0) := by rw [hcos, hcos, hper.1]
  have hS2 : sin (φ (2 * π)) = sin (φ 0) := by rw [hsin, hsin, hper.1, hper.2]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hC2 hS2)
  have hpos : 0 < ε * (φ (2 * π) - φ 0) := by
    have := hmono (show (0 : ℝ) < 2 * π by positivity)
    simp only at this
    linarith
  have hle : ε * (φ (2 * π) - φ 0) ≤ 2 * π := by
    by_contra hcon
    push_neg at hcon
    have hεφc : Continuous (fun ϑ => ε * φ ϑ) := continuous_const.mul hφc
    have hivt := intermediate_value_Ioo (show (0 : ℝ) ≤ 2 * π by positivity) hεφc.continuousOn
    obtain ⟨ϑ₁, hϑ₁, hϑ₁v⟩ :=
      hivt (show ε * φ 0 + 2 * π ∈ Ioo (ε * φ 0) (ε * φ (2 * π)) from
        ⟨by linarith, by linarith⟩)
    have hφ1 : φ ϑ₁ = φ 0 + 2 * π * ε := by
      have h1 : ε * φ ϑ₁ = ε * φ 0 + 2 * π := hϑ₁v
      calc φ ϑ₁ = ε * (ε * φ ϑ₁) := by rw [← mul_assoc, hε2, one_mul]
        _ = ε * (ε * φ 0 + 2 * π) := by rw [h1]
        _ = φ 0 + 2 * π * ε := by rw [mul_add, ← mul_assoc, hε2]; ring
    have hc1 : cos (φ ϑ₁) = cos (φ 0) ∧ sin (φ ϑ₁) = sin (φ 0) := by
      rw [hφ1]
      rcases hε with rfl | rfl
      · rw [mul_one]; exact ⟨Real.cos_add_two_pi _, Real.sin_add_two_pi _⟩
      · rw [show φ 0 + 2 * π * -1 = φ 0 - 2 * π by ring]
        exact ⟨Real.cos_sub_two_pi _, Real.sin_sub_two_pi _⟩
    have hf1 : f ϑ₁ = f 0 := by
      have h := hc1.1
      rw [hcos, hcos] at h
      field_simp at h
      linarith
    have hg1 : g ϑ₁ = g 0 := by
      have h := hc1.2
      rw [hsin, hsin, hf1] at h
      have hκ : 0 < |P| * (b - a) / 4 * √(f 0 - x₀) := by
        have := Real.sqrt_pos.2 (hfx 0); positivity
      field_simp at h
      have h' : g ϑ₁ / √(f 0 - x₀) = g 0 / √(f 0 - x₀) := neg_inj.1 h
      exact (div_left_inj' (Real.sqrt_pos.2 (hfx 0)).ne').1 h'
    exact hret ϑ₁ hϑ₁ ⟨hf1, hg1⟩
  have hεk : ε * k = 1 := by
    rw [hk] at hpos hle
    have h1 : 0 < ε * k := by nlinarith
    have h2 : ε * k ≤ 1 := by nlinarith
    rcases hε with rfl | rfl
    · have ha1 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
      have ha2 : k ≤ 1 := by exact_mod_cast (show (k : ℝ) ≤ 1 by linarith)
      have : k = 1 := by omega
      subst this; norm_num
    · have ha1 : k < 0 := by exact_mod_cast (show (k : ℝ) < 0 by linarith)
      have ha2 : -1 ≤ k := by exact_mod_cast (show (-1 : ℝ) ≤ k by linarith)
      have : k = -1 := by omega
      subst this; norm_num
  have hkε : (k : ℝ) = ε := by
    calc (k : ℝ) = ε * (ε * k) := by rw [← mul_assoc, hε2, one_mul]
      _ = ε := by rw [hεk, mul_one]
  have hφ2 : φ (2 * π) = φ 0 + 2 * π * ε := by rw [← hkε]; linarith
  -- the change of variables
  set Gf : ℝ → ℝ := fun θ => H (meridianX a b θ) / √(meridianX a b θ - x₀) with hGf
  have hmc : Continuous (meridianX a b) := by unfold meridianX; fun_prop
  have hGc : Continuous Gf := by
    have h2 : Continuous (fun θ => H (meridianX a b θ)) :=
      hH.comp_continuous hmc (fun θ => meridianX_mem hab.le θ)
    exact h2.div (Real.continuous_sqrt.comp (hmc.sub continuous_const))
      (fun θ => (Real.sqrt_pos.2 (by linarith [(meridianX_mem hab.le θ).1])).ne')
  have hpt : ∀ ϑ, H (f ϑ) * |l ϑ| =
      ε / |P| * ((Gf ∘ φ) ϑ * (l ϑ * |P| * √(f ϑ - x₀))) := by
    intro ϑ
    simp only [Function.comp, hGf]
    rw [← hfm ϑ, habs ϑ]
    have := Real.sqrt_pos.2 (hfx ϑ)
    field_simp
  have hωc : Continuous (fun ϑ => l ϑ * |P| * √(f ϑ - x₀)) :=
    (hl.mul continuous_const).mul (Real.continuous_sqrt.comp (hfc.sub continuous_const))
  rw [intervalIntegral.integral_congr (fun ϑ _ => hpt ϑ), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_deriv (fun ϑ _ => hφ' ϑ) hωc.continuousOn hGc]
  have hperG : Function.Periodic Gf (2 * π) := by
    intro θ; simp only [hGf]; unfold meridianX; rw [Real.cos_add_two_pi]
  have hfull : ∫ θ in φ 0..φ (2 * π), Gf θ = ε * ∫ θ in (0 : ℝ)..2 * π, Gf θ := by
    rw [hφ2]
    rcases hε with rfl | rfl
    · rw [mul_one, one_mul, hperG.intervalIntegral_add_eq (φ 0) 0, zero_add]
    · have h := hperG.intervalIntegral_add_eq (φ 0 - 2 * π) 0
      rw [sub_add_cancel, zero_add] at h
      rw [show φ 0 + 2 * π * -1 = φ 0 - 2 * π by ring, intervalIntegral.integral_symm, h]
      ring
  have hG2 : ∀ θ, Gf (2 * π - θ) = Gf θ := by
    intro θ; simp only [hGf]; unfold meridianX; rw [Real.cos_two_pi_sub]
  have hhalf : ∫ θ in (0 : ℝ)..2 * π, Gf θ = 2 * ∫ θ in (0 : ℝ)..π, Gf θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π) (hGc.intervalIntegrable _ _)
      (hGc.intervalIntegrable _ _)]
    have h := intervalIntegral.integral_comp_sub_left (fun θ => Gf θ) (a := (0 : ℝ)) (b := π)
      (2 * π)
    simp only [hG2] at h
    rw [show 2 * π - π = π by ring, sub_zero] at h
    rw [← h]
    ring
  rw [hfull, hhalf]
  field_simp
  linear_combination (∫ θ in (0 : ℝ)..π, Gf θ) * hε2

end QS.JoinShear
