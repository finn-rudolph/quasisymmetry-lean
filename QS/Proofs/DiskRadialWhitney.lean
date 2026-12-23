module

public import QS.Defs.DiskGauges
import QS.Proofs.DiskRadialBasic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Whitney's even-function lemma in the form used for the angular mean of `β`:
a smooth rotation-invariant function on the disk `ψ < δ` is a one-sided smooth function of `ψ`
on `[0, δ)`.

For an even `A`, smooth on `(-ρ, ρ)`, `A'(r) = r B(r)` with `B(r) = ∫₀¹ A''(t r) dt` again
even and smooth. Then `F(s) = A(√(2s))` has the one-sided derivative `B(√(2s))` on
`[0, ρ²/2)`, and induction gives every order. -/

namespace QS
namespace DiskRadial

open BoozerDisk Real Set Filter Topology
open scoped ContDiff

/-- `A'(r)/r` for an even `A`, as an integral. -/
noncomputable def divR (A : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, deriv (deriv A) (t * r)

theorem mul_mem_Ioo {ρ r t : ℝ} (hr : r ∈ Ioo (-ρ) ρ) (ht : t ∈ Icc (0 : ℝ) 1) :
    t * r ∈ Ioo (-ρ) ρ := by
  obtain ⟨h1, h2⟩ := hr
  obtain ⟨h3, h4⟩ := ht
  have hρ : 0 < ρ := by linarith
  constructor <;> nlinarith

theorem divR_smooth {A : ℝ → ℝ} {ρ : ℝ} (hA : ContDiffOn ℝ ∞ A (Ioo (-ρ) ρ)) :
    ContDiffOn ℝ ∞ (divR A) (Ioo (-ρ) ρ) := by
  have hA1 : ContDiffOn ℝ ∞ (deriv A) (Ioo (-ρ) ρ) := hA.deriv_of_isOpen isOpen_Ioo (by simp)
  have hA2 : ContDiffOn ℝ ∞ (deriv (deriv A)) (Ioo (-ρ) ρ) :=
    hA1.deriv_of_isOpen isOpen_Ioo (by simp)
  apply ContDiffOn.parametric_intervalIntegral (n := ⊤) isOpen_Ioo
  have hm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.2 * p.1) := by fun_prop
  refine hA2.comp hm.contDiffOn ?_
  rintro ⟨r, t⟩ ⟨hr, ht⟩
  rw [uIcc_of_le zero_le_one] at ht
  exact mul_mem_Ioo hr ht

theorem deriv_neg_of_even {A : ℝ → ℝ} (heven : ∀ r, A (-r) = A r) (x : ℝ) :
    deriv A (-x) = -deriv A x := by
  have h := deriv_comp_neg (f := A) (x := x)
  have hfun : (fun x => A (-x)) = A := funext heven
  rw [hfun] at h
  linarith

theorem deriv_zero_of_even {A : ℝ → ℝ} (heven : ∀ r, A (-r) = A r) : deriv A 0 = 0 := by
  have h := deriv_neg_of_even heven 0
  rw [neg_zero] at h
  linarith

theorem deriv2_even {A : ℝ → ℝ} (heven : ∀ r, A (-r) = A r) (x : ℝ) :
    deriv (deriv A) (-x) = deriv (deriv A) x := by
  have h := deriv_comp_neg (f := deriv A) (x := x)
  have hfun : (fun x => deriv A (-x)) = -(deriv A) := by
    funext x; rw [Pi.neg_apply, deriv_neg_of_even heven]
  rw [hfun, deriv.neg] at h
  linarith

theorem divR_even {A : ℝ → ℝ} (heven : ∀ r, A (-r) = A r) (r : ℝ) : divR A (-r) = divR A r := by
  simp only [divR, mul_neg, deriv2_even heven]

theorem deriv_eq_mul_divR {A : ℝ → ℝ} {ρ : ℝ} (hA : ContDiffOn ℝ ∞ A (Ioo (-ρ) ρ))
    (heven : ∀ r, A (-r) = A r) {r : ℝ} (hr : r ∈ Ioo (-ρ) ρ) :
    deriv A r = r * divR A r := by
  have hA1 : ContDiffOn ℝ ∞ (deriv A) (Ioo (-ρ) ρ) := hA.deriv_of_isOpen isOpen_Ioo (by simp)
  have hA2 : ContDiffOn ℝ ∞ (deriv (deriv A)) (Ioo (-ρ) ρ) :=
    hA1.deriv_of_isOpen isOpen_Ioo (by simp)
  have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => deriv A (t * r))
      (r * deriv (deriv A) (t * r)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hd : DifferentiableAt ℝ (deriv A) (t * r) :=
      (hA1.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds (mul_mem_Ioo hr ht))
    have := hd.hasDerivAt.comp t ((hasDerivAt_id t).mul_const r)
    convert this using 1
    · rfl
    · ring
  have hint : IntervalIntegrable (fun t => r * deriv (deriv A) (t * r)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    refine continuousOn_const.mul (hA2.continuousOn.comp (by fun_prop) ?_)
    intro t ht
    exact mul_mem_Ioo hr ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  simp only [one_mul, zero_mul] at hftc
  rw [deriv_zero_of_even heven, sub_zero] at hftc
  rw [← hftc, intervalIntegral.integral_const_mul]
  rfl

/-- The class of profiles `s ↦ A(√(2s))` with `A` even and smooth on `(-ρ, ρ)`. -/
def EvenProfile (ρ : ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ A : ℝ → ℝ, ContDiffOn ℝ ∞ A (Ioo (-ρ) ρ) ∧ (∀ r, A (-r) = A r) ∧
    ∀ s ∈ Ico 0 (ρ ^ 2 / 2), F s = A (√(2 * s))

theorem sqrt_mem {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ∈ Ico 0 (ρ ^ 2 / 2)) :
    √(2 * s) ∈ Ioo (-ρ) ρ := by
  constructor
  · have := Real.sqrt_nonneg (2 * s); linarith
  · rw [show ρ = √(ρ ^ 2) from (Real.sqrt_sq hρ.le).symm]
    apply Real.sqrt_lt_sqrt (by linarith [hs.1])
    linarith [hs.2]

theorem sqrt_mem' {ρ s : ℝ} (hρ : 0 < ρ) (hs : s < ρ ^ 2 / 2) : √(2 * s) ∈ Ioo (-ρ) ρ := by
  rcases le_or_gt 0 s with h | h
  · exact sqrt_mem hρ ⟨h, hs⟩
  · rw [Real.sqrt_eq_zero'.2 (by linarith)]; exact ⟨by linarith, hρ⟩

theorem EvenProfile.continuousOn {ρ : ℝ} {F : ℝ → ℝ} (hρ : 0 < ρ) (hF : EvenProfile ρ F) :
    ContinuousOn F (Ico 0 (ρ ^ 2 / 2)) := by
  obtain ⟨A, hA, -, hFA⟩ := hF
  refine ContinuousOn.congr (f := fun s => A (√(2 * s))) ?_ hFA
  exact hA.continuousOn.comp (by fun_prop) (fun s hs => sqrt_mem hρ hs)

theorem EvenProfile.deriv {ρ : ℝ} {F : ℝ → ℝ} (hρ : 0 < ρ) (hF : EvenProfile ρ F) :
    ∃ F' : ℝ → ℝ, EvenProfile ρ F' ∧
      ∀ s ∈ Ico 0 (ρ ^ 2 / 2), HasDerivWithinAt F (F' s) (Ico 0 (ρ ^ 2 / 2)) s := by
  obtain ⟨A, hA, heven, hFA⟩ := hF
  set g : ℝ → ℝ := fun σ => divR A (√(2 * σ)) with hg
  refine ⟨g, ⟨divR A, divR_smooth hA, divR_even heven, fun s _ => rfl⟩, ?_⟩
  have hBc : ContinuousOn (divR A) (Ioo (-ρ) ρ) := (divR_smooth hA).continuousOn
  have hgc : ContinuousOn g (Iio (ρ ^ 2 / 2)) :=
    hBc.comp (by fun_prop) (fun σ hσ => sqrt_mem' hρ hσ)
  -- the derivative off zero
  have hder : ∀ σ ∈ Ioo 0 (ρ ^ 2 / 2), HasDerivAt (fun s => A (√(2 * s))) (g σ) σ := by
    intro σ hσ
    have hr := sqrt_mem hρ ⟨hσ.1.le, hσ.2⟩
    have hpos : 0 < √(2 * σ) := Real.sqrt_pos.2 (by linarith [hσ.1])
    have hsq : HasDerivAt (fun s => √(2 * s)) (1 / (2 * √(2 * σ)) * 2) σ :=
      (Real.hasDerivAt_sqrt (by linarith [hσ.1])).comp σ ((hasDerivAt_id σ).const_mul 2 |>.congr_deriv
        (by simp))
    have hAd : DifferentiableAt ℝ A (√(2 * σ)) :=
      (hA.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hr)
    have := hAd.hasDerivAt.comp σ hsq
    convert this using 1
    · rfl
    rw [deriv_eq_mul_divR hA heven hr, hg]
    field_simp
  -- F is the primitive of g on [0, ρ²/2)
  have hprim : ∀ s ∈ Ico 0 (ρ ^ 2 / 2), F s = F 0 + ∫ σ in (0 : ℝ)..s, g σ := by
    intro s hs
    have hint : IntervalIntegrable g MeasureTheory.volume 0 s := by
      apply ContinuousOn.intervalIntegrable
      exact hgc.mono (fun σ hσ => by
        rw [uIcc_of_le hs.1] at hσ; exact lt_of_le_of_lt hσ.2 hs.2)
    have hcont : ContinuousOn (fun s => A (√(2 * s))) (Icc 0 s) :=
      hA.continuousOn.comp (by fun_prop) (fun σ hσ => sqrt_mem hρ ⟨hσ.1, lt_of_le_of_lt hσ.2 hs.2⟩)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hcont
      (fun σ hσ => hder σ ⟨hσ.1, lt_trans hσ.2 hs.2⟩) hint
    rw [h, hFA s hs, hFA 0 ⟨le_rfl, by positivity⟩]
    ring
  intro s hs
  have hs' : s ∈ Iio (ρ ^ 2 / 2) := hs.2
  have hgint : IntervalIntegrable g MeasureTheory.volume 0 s := by
    rcases hs.1.lt_or_eq with h | h
    · apply ContinuousOn.intervalIntegrable
      exact hgc.mono (fun σ hσ => by
        rw [uIcc_of_le h.le] at hσ; exact lt_of_le_of_lt hσ.2 hs.2)
    · simp [← h]
  have hd := intervalIntegral.integral_hasDerivAt_right hgint
    (hgc.stronglyMeasurableAtFilter isOpen_Iio s hs')
    (hgc.continuousAt (isOpen_Iio.mem_nhds hs'))
  have hd2 : HasDerivAt (fun s => F 0 + ∫ σ in (0 : ℝ)..s, g σ) (g s) s := hd.const_add _
  exact hd2.hasDerivWithinAt.congr (fun t ht => hprim t ht) (hprim s hs)

theorem EvenProfile.contDiffOn_nat {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ (n : ℕ) (F : ℝ → ℝ), EvenProfile ρ F → ContDiffOn ℝ n F (Ico 0 (ρ ^ 2 / 2)) := by
  intro n
  induction n with
  | zero =>
    intro F hF
    exact contDiffOn_zero.2 (hF.continuousOn hρ)
  | succ n ih =>
    intro F hF
    obtain ⟨F', hF', hd⟩ := hF.deriv hρ
    have hu : UniqueDiffOn ℝ (Ico 0 (ρ ^ 2 / 2)) := uniqueDiffOn_Ico _ _
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_derivWithin hu]
    refine ⟨fun s hs => (hd s hs).differentiableWithinAt, by simp, ?_⟩
    exact (ih F' hF').congr (fun s hs => (hd s hs).derivWithin (hu s hs))

/-- **Whitney's even-function lemma** for rotation-invariant functions on the disk. -/
public theorem radial_profile_proof {δ : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f {z | ψ z < δ}) (hinv : ∀ z, ψ z < δ → ∀ t, f (turn t z) = f z) :
    ∃ F : ℝ → ℝ, ContDiffOn ℝ ∞ F (Ico 0 δ) ∧ ∀ z, ψ z < δ → f z = F (ψ z) := by
  rcases le_or_gt δ 0 with hδ | hδ
  · refine ⟨fun _ => 0, contDiffOn_const, fun z hz => ?_⟩
    exact absurd hz (not_lt.2 (le_trans hδ (ψ_nonneg z)))
  set ρ := √(2 * δ) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by linarith)
  have hρδ : ρ ^ 2 / 2 = δ := by rw [hρdef, Real.sq_sqrt (by linarith)]; ring
  -- the radial profile on a diameter
  have hdisk : ∀ r ∈ Ioo (-ρ) ρ, ψ ((r, 0) : ℝ × ℝ) < δ := by
    intro r hr
    simp only [ψ, q]
    have : r ^ 2 < ρ ^ 2 := by nlinarith [hr.1, hr.2]
    nlinarith
  have hflip : ∀ r ∈ Ioo (-ρ) ρ, f (-r, 0) = f (r, 0) := by
    intro r hr
    have h := hinv (r, 0) (hdisk r hr) π
    simp only [turn, cos_pi, sin_pi] at h
    simpa using h
  set A : ℝ → ℝ := fun r => f (|r|, 0) with hAdef
  have hAeq : ∀ r ∈ Ioo (-ρ) ρ, A r = f (r, 0) := by
    intro r hr
    rcases le_or_gt 0 r with h | h
    · simp [hAdef, abs_of_nonneg h]
    · simp only [hAdef, abs_of_neg h]; exact hflip r hr
  have hA : ContDiffOn ℝ ∞ A (Ioo (-ρ) ρ) := by
    have h1 : ContDiffOn ℝ ∞ (fun r : ℝ => f (r, 0)) (Ioo (-ρ) ρ) :=
      hf.comp (by fun_prop : ContDiff ℝ ∞ (fun r : ℝ => ((r, 0) : ℝ × ℝ))).contDiffOn
        (fun r hr => hdisk r hr)
    exact h1.congr hAeq
  have heven : ∀ r, A (-r) = A r := by intro r; simp [hAdef]
  have hprof : EvenProfile ρ (fun s => A (√(2 * s))) := ⟨A, hA, heven, fun s _ => rfl⟩
  refine ⟨fun s => A (√(2 * s)), ?_, fun z hz => ?_⟩
  · rw [← hρδ]
    exact contDiffOn_infty.2 (fun n => EvenProfile.contDiffOn_nat hρ n _ hprof)
  · -- polar form of z
    set x : ℂ := ⟨z.1, z.2⟩
    have hr : √(2 * ψ z) = ‖x‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; simp only [ψ, q, x]; congr 1; ring
    have hz' : turn (Complex.arg x) (‖x‖, 0) = z := by
      simp only [turn, mul_zero, sub_zero, add_zero]
      ext
      · show Real.cos x.arg * ‖x‖ = z.1
        rw [mul_comm, Complex.norm_mul_cos_arg]
      · show Real.sin x.arg * ‖x‖ = z.2
        rw [mul_comm, Complex.norm_mul_sin_arg]
    have hn : 0 ≤ ‖x‖ := norm_nonneg _
    have hzd : ψ ((‖x‖, 0) : ℝ × ℝ) < δ := by rw [← ψ_turn (Complex.arg x), hz']; exact hz
    show f z = A (√(2 * ψ z))
    rw [hr, hAdef]
    simp only [abs_of_nonneg hn]
    rw [← hinv _ hzd (Complex.arg x), hz']

end DiskRadial
end QS
