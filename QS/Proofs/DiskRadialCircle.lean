module

public import QS.Defs.DiskTransport
import QS.Proofs.DiskRadialBasic
import QS.Proofs.DiskRadialReturn
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The jets inherit centering, return and characteristic translation. At a fixed longitude they
come from continuous multilinear maps. -/

namespace QS.DiskRadial

open BoozerDisk Real Set Filter Topology
open scoped ContDiff

/-- Smoothness in both parameters of the partial derivative. -/
private theorem radial_smooth {s : Set ℝ} (hs : IsOpen s) {F : ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F.uncurry (s ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => deriv (fun r => F r x.2) x.1) (s ×ˢ univ) := by
  have ho := hs.prod (isOpen_univ (X := ℝ))
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ F.uncurry) (s ×ˢ univ) :=
    hF.fderiv_of_isOpen ho (by simp)
  refine (hd.clm_apply (contDiffOn_const (c := ((1, 0) : ℝ × ℝ)))).congr ?_
  rintro ⟨r, t⟩ h
  have ht := (hF.differentiableOn (by simp)).differentiableAt (ho.mem_nhds h)
  exact (ht.hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const r t))).deriv

/-- Differentiate a zero integral on an open interval as many times as needed. -/
private theorem iterated_integral_zero {s : Set ℝ} (hs : IsOpen s) {F : ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F.uncurry (s ×ˢ univ))
    (h0 : ∀ r ∈ s, (∫ t in (0 : ℝ)..2 * π, F r t) = 0) (j : ℕ) (r : ℝ) (hr : r ∈ s) :
    (∫ t in (0 : ℝ)..2 * π, iteratedDeriv j (fun x => F x t) r) = 0 := by
  induction j generalizing F with
  | zero => simpa using h0 r hr
  | succ j ih =>
    simp_rw [iteratedDeriv_succ']
    have hd := radial_smooth hs hF
    refine ih (F := fun x t => deriv (fun y => F y t) x) hd ?_
    intro x hx
    have hc : Continuous (fun t => deriv (fun y => F y t) x) :=
      hd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨hx, trivial⟩)
    have hclm : Continuous (fun t => fderiv ℝ (fun y => F y t) x) := by
      simp_rw [← toSpanSingleton_deriv]
      exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)).continuous.comp hc
    have ht := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
      (μ := MeasureTheory.volume) (a := 0) (b := 2 * π) (f := F) (hs.mem_nhds hx)
      ((hF.of_le (by simp)).mono (prod_mono (Subset.refl _) (subset_univ _)))
    have he := ht.hasDerivAt.deriv
    rw [ContinuousLinearMap.intervalIntegral_apply (hclm.intervalIntegrable _ _)] at he
    have heq : (fun u => ∫ t in (0 : ℝ)..2 * π, F u t) =ᶠ[𝓝 x] (fun _ => 0) :=
      Filter.mem_of_superset (hs.mem_nhds hx) (fun u hu => h0 u hu)
    rw [heq.deriv_eq, deriv_const] at he
    exact he.symm

variable {δ g : ℝ} {sp : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ}

public theorem jet_centered (hδ : 0 < δ) (hf : IsTransported δ g sp f) (j : ℕ) (l : ℝ) :
    (∫ θ in (0 : ℝ)..2 * π, radialJet f j l θ) = 0 := by
  let s := {r : ℝ | r ^ 2 / 2 < δ}
  let F := fun r θ : ℝ => f (l, r * cos θ, r * sin θ)
  have hs : IsOpen s := isOpen_lt (by fun_prop) continuous_const
  have hF : ContDiffOn ℝ ∞ F.uncurry (s ×ˢ univ) := by
    have hc : ContDiff ℝ ∞ (fun x : ℝ × ℝ => (l, x.1 * cos x.2, x.1 * sin x.2)) := by
      fun_prop
    refine hf.smooth.comp hc.contDiffOn ?_
    intro x hx
    simp only [mem_ofPred_eq, ψ_ray]
    exact hx.1
  have h0 (r : ℝ) (hr : r ∈ s) : (∫ θ in (0 : ℝ)..2 * π, F r θ) = 0 := by
    have h := hf.centered (l, r, 0) (by simpa [ψ, q, s] using hr)
    have h' := (div_eq_zero_iff.mp h).resolve_right (by positivity)
    simpa [turn, F, mul_comm r] using h'
  unfold radialJet
  rw [intervalIntegral.integral_div, iterated_integral_zero hs hF h0 j 0 (by simp [s, hδ]),
    zero_div]

/-- Restriction of the transverse differential of order `j` to the unit circle. -/
public theorem jet_multilinear (hδ : 0 < δ) (hf : IsTransported δ g sp f) (j : ℕ) (l : ℝ) :
    ∃ A : (ℝ × ℝ) [×j]→L[ℝ] ℝ, ∀ θ : ℝ, radialJet f j l θ = A (fun _ => (cos θ, sin θ)) := by
  let s := {z : ℝ × ℝ | ψ z < δ}
  let F := fun z => f (l, z)
  have hs : IsOpen s := isOpen_lt continuous_ψ continuous_const
  have hF : ContDiffOn ℝ ∞ F s :=
    hf.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => hz)
  refine ⟨(j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j F 0, ?_⟩
  intro θ
  let L := ContinuousLinearMap.toSpanSingleton ℝ (cos θ, sin θ)
  have hp := hs.preimage L.continuous
  have hL : L 0 ∈ s := by simp [s, ψ, q, hδ]
  have h := L.iteratedFDerivWithin_comp_right hF hs.uniqueDiffOn hp.uniqueDiffOn
    hL (i := j) (by simp)
  rw [iteratedFDerivWithin_of_isOpen j hp (show 0 ∈ L ⁻¹' s from hL),
    iteratedFDerivWithin_of_isOpen j hs hL, map_zero] at h
  change iteratedDeriv j (F ∘ L) 0 / (j.factorial : ℝ) = _
  rw [iteratedDeriv, h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [L, div_eq_inv_mul]

private theorem turn_ray (α r θ : ℝ) :
    turn α (r * cos θ, r * sin θ) = (r * cos (θ + α), r * sin (θ + α)) := by
  simp only [turn, cos_add, sin_add, Prod.mk.injEq]
  constructor <;> ring

/-- On the plateau the same translation acts on every radial coefficient. -/
public theorem jet_characteristic (hg : 0 < g) (hf : IsTransported δ g sp f)
    {b : ℝ} (hb : 0 < b) (hle : b ≤ δ) (he : ∀ t ∈ Ico 0 b, g * sp t = g * sp 0)
    (j : ℕ) (l θ : ℝ) :
    radialJet f j l θ = radialJet f j 0 (θ - sp 0 * l) := by
  have hev : ∀ᶠ r : ℝ in 𝓝 0, r ^ 2 / 2 < b :=
    (show Continuous (fun r : ℝ => r ^ 2 / 2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hb))
  unfold radialJet
  congr 1
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [hev] with r hr
  have hz : ψ (r * cos θ, r * sin θ) < b := by rwa [ψ_ray]
  have h := characteristic hf l (-l) (hz.trans_le hle)
  rw [mul_left_cancel₀ hg.ne' (he _ ⟨ψ_nonneg _, hz⟩), turn_ray, add_neg_cancel, mul_neg,
    ← sub_eq_add_neg] at h
  exact h.symm

public theorem jet_period (hδ : 0 < δ) (hf : IsTransported δ g sp f)
    (j : ℕ) (l θ : ℝ) : radialJet f j (l + 2 * π * g) θ = radialJet f j l θ := by
  have hev : ∀ᶠ r : ℝ in 𝓝 0, r ^ 2 / 2 < δ :=
    (show Continuous (fun r : ℝ => r ^ 2 / 2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hδ))
  unfold radialJet
  congr 1
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [hev] with r hr
  exact hf.periodic (r * cos θ, r * sin θ) (by rwa [ψ_ray]) l

end QS.DiskRadial
