module

public import QS.Defs.RankEstimates
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue

/-! The even-function step in one variable.

`φ` has a nondegenerate minimum `0` at `0`, and `f` takes equal values wherever `φ` does. Then
`f = G ∘ φ` on `[0, r₁]` with `G` smooth on `[0, δ)`. With `r₊` the inverse of `φ` on `[0, r₁]`,
`G = f ∘ r₊`. The derivative of `g ∘ r₊` within `[0, δ)` is `Dg ∘ r₊` with `Dg = (g'/r)/(φ'/r)`
(Cauchy's mean value theorem, `inverse_slope`), each quotient smooth by Hadamard's division
(`hadamard`). `Dg` again takes equal values wherever `φ` does (compare the derivatives of
`g ∘ r₊ = g ∘ r₋`), and `g'(0) = 0` by Rolle between the two roots of `φ = u`. Induction on the
order gives smoothness. -/

public section

namespace QS

namespace PrimitiveRank

open scoped ContDiff
open Set Filter Topology

/-! ### Hadamard division -/

/-- A smooth function vanishing at `0` is `r` times a smooth function. -/
theorem hadamard {h : ℝ → ℝ} {R : ℝ} (hh : ContDiffOn ℝ ∞ h (Ioo (-R) R)) (h0 : h 0 = 0) :
    ∃ H : ℝ → ℝ, ContDiffOn ℝ ∞ H (Ioo (-R) R) ∧ H 0 = deriv h 0 ∧
      ∀ r ∈ Ioo (-R) R, h r = r * H r := by
  have hO : IsOpen (Ioo (-R) R) := isOpen_Ioo
  have hd : ContDiffOn ℝ ∞ (deriv h) (Ioo (-R) R) := hh.deriv_of_isOpen hO (by simp)
  have hmem : ∀ r ∈ Ioo (-R) R, ∀ t ∈ uIcc (0 : ℝ) 1, t * r ∈ Ioo (-R) R := by
    intro r hr t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : |t * r| ≤ |r| := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg r) ht.2
    have h2 : |r| < R := abs_lt.2 hr
    exact abs_lt.1 (lt_of_le_of_lt h1 h2)
  refine ⟨fun r => ∫ t in (0 : ℝ)..1, deriv h (t * r), ?_, ?_, ?_⟩
  · have hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry fun r t => deriv h (t * r))
        (Ioo (-R) R ×ˢ uIcc (0 : ℝ) 1) := by
      have hm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2 * p.1)
          (Ioo (-R) R ×ˢ uIcc (0 : ℝ) 1) :=
        (contDiff_snd.mul contDiff_fst).contDiffOn
      exact hd.comp hm fun p hp => hmem p.1 hp.1 p.2 hp.2
    exact hk.parametric_intervalIntegral hO
  · simp
  · intro r hr
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [h0]
    have hsub : ∀ x ∈ uIcc (0 : ℝ) r, x ∈ Ioo (-R) R := fun x hx => by
      rcases Set.mem_uIcc.1 hx with h | h <;> constructor <;> linarith [hr.1, hr.2]
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) r, HasDerivAt h (deriv h x) x := fun x hx =>
      ((hh.contDiffAt (hO.mem_nhds (hsub x hx))).differentiableAt (by simp)).hasDerivAt
    have hint : IntervalIntegrable (deriv h) MeasureTheory.volume 0 r :=
      (hd.continuousOn.mono hsub).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hsc := intervalIntegral.integral_comp_mul_right (deriv h) (a := 0) (b := 1) hr0
    simp only [zero_mul, one_mul, smul_eq_mul] at hsc
    show h r = r * ∫ t in (0 : ℝ)..1, deriv h (t * r)
    rw [hsc, hftc, h0, sub_zero]
    field_simp

/-! ### The inverse of `φ` on `[0, r₁]` and the slope of `g ∘ r₊` -/

section Inverse

variable {φ : ℝ → ℝ} {r₁ : ℝ}

theorem inv_spec (hr₁ : 0 ≤ r₁) (hφc : ContinuousOn φ (Icc 0 r₁)) (hφ0 : φ 0 = 0) {v : ℝ}
    (hv : v ∈ Icc 0 (φ r₁)) :
    Function.invFunOn φ (Icc 0 r₁) v ∈ Icc 0 r₁ ∧ φ (Function.invFunOn φ (Icc 0 r₁) v) = v := by
  have hex : ∃ a ∈ Icc 0 r₁, φ a = v :=
    intermediate_value_Icc hr₁ hφc (by rw [hφ0]; exact hv)
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

theorem inv_apply (hφm : StrictMonoOn φ (Icc 0 r₁)) {r : ℝ} (hr : r ∈ Icc 0 r₁) :
    Function.invFunOn φ (Icc 0 r₁) (φ r) = r :=
  hφm.injOn.leftInvOn_invFunOn hr

/-- The derivative of `g ∘ r₊` within `[0, δ)`, by Cauchy's mean value theorem. -/
theorem inverse_slope (hr₁ : 0 < r₁) (hφc : ContinuousOn φ (Icc 0 r₁))
    (hφm : StrictMonoOn φ (Icc 0 r₁)) (hφ0 : φ 0 = 0) {φ' g g' D : ℝ → ℝ}
    (hφd : ∀ ξ ∈ Ioo 0 r₁, HasDerivAt φ (φ' ξ) ξ) (hφ'0 : ∀ ξ ∈ Ioo 0 r₁, φ' ξ ≠ 0)
    (hgc : ContinuousOn g (Ico 0 r₁)) (hgd : ∀ ξ ∈ Ioo 0 r₁, HasDerivAt g (g' ξ) ξ)
    (hDc : ContinuousOn D (Ico 0 r₁)) (hDeq : ∀ ξ ∈ Ioo 0 r₁, D ξ = g' ξ / φ' ξ)
    {δ : ℝ} (hδφ : δ ≤ φ r₁) {u : ℝ} (hu : u ∈ Ico 0 δ) :
    HasDerivWithinAt (fun v => g (Function.invFunOn φ (Icc 0 r₁) v))
      (D (Function.invFunOn φ (Icc 0 r₁) u)) (Ico 0 δ) u := by
  set rp := Function.invFunOn φ (Icc 0 r₁) with hrp
  have hφr₁ : 0 < φ r₁ := by
    rw [← hφ0]
    exact hφm ⟨le_rfl, hr₁.le⟩ ⟨hr₁.le, le_rfl⟩ hr₁
  have hsub : Ico 0 δ ⊆ Icc 0 (φ r₁) := fun v hv => ⟨hv.1, hv.2.le.trans hδφ⟩
  have hspec : ∀ v ∈ Icc 0 (φ r₁), rp v ∈ Icc 0 r₁ ∧ φ (rp v) = v := fun v hv =>
    inv_spec hr₁.le hφc hφ0 hv
  have hlt : ∀ v ∈ Ico 0 δ, rp v < r₁ := fun v hv => by
    obtain ⟨hm, he⟩ := hspec v (hsub hv)
    rcases lt_or_eq_of_le hm.2 with h | h
    · exact h
    · exfalso
      rw [h] at he
      linarith [hv.2]
  have hrpm : StrictMonoOn rp (Icc 0 (φ r₁)) := by
    intro v hv w hw hvw
    obtain ⟨hv1, hv2⟩ := hspec v hv
    obtain ⟨hw1, hw2⟩ := hspec w hw
    by_contra hle
    have := hφm.monotoneOn hw1 hv1 (not_lt.1 hle)
    rw [hv2, hw2] at this
    linarith
  have hrp0 : rp 0 = 0 := by
    have := inv_apply hφm (r := 0) ⟨le_rfl, hr₁.le⟩
    rwa [hφ0] at this
  have himage : rp '' Icc 0 (φ r₁) = Icc 0 r₁ := by
    ext r
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hspec v hv).1
    · intro hr
      refine ⟨φ r, ⟨?_, ?_⟩, inv_apply hφm hr⟩
      · rw [← hφ0]
        exact hφm.monotoneOn ⟨le_rfl, hr₁.le⟩ hr hr.1
      · exact hφm.monotoneOn hr ⟨hr₁.le, le_rfl⟩ hr.2
  have hcont : ContinuousWithinAt rp (Ico 0 δ) u := by
    rcases eq_or_lt_of_le hu.1 with h0 | hpos
    · subst h0
      have := hrpm.continuousWithinAt_right_of_image_mem_nhdsWithin (Icc_mem_nhdsGE hφr₁)
        (by rw [himage, hrp0]; exact Icc_mem_nhdsGE hr₁)
      exact this.mono fun v hv => hv.1
    · have hu' : u < φ r₁ := lt_of_lt_of_le hu.2 hδφ
      have hrpu : rp u ∈ Ioo 0 r₁ := by
        obtain ⟨hm, he⟩ := hspec u (hsub hu)
        refine ⟨lt_of_le_of_ne hm.1 fun h => ?_, hlt u hu⟩
        rw [← h, hφ0] at he
        linarith
      exact (hrpm.continuousAt_of_image_mem_nhds (Icc_mem_nhds hpos hu')
        (by rw [himage]; exact Icc_mem_nhds hrpu.1 hrpu.2)).continuousWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set a := rp u with ha
  have haI : a ∈ Ico 0 r₁ := ⟨(hspec u (hsub hu)).1.1, hlt u hu⟩
  have hφa : φ a = u := (hspec u (hsub hu)).2
  obtain ⟨η₁, hη₁, hD⟩ := Metric.continuousWithinAt_iff.1 (hDc a haI) ε hε
  obtain ⟨η, hη, hrpη⟩ := Metric.continuousWithinAt_iff.1 hcont η₁ hη₁
  refine ⟨η, hη, fun {v} hv hdist => ?_⟩
  have hvI : v ∈ Ico 0 δ := hv.1
  have hvu : v ≠ u := fun h => hv.2 (by rw [h]; rfl)
  set b := rp v with hb
  have hbI : b ∈ Ico 0 r₁ := ⟨(hspec v (hsub hvI)).1.1, hlt v hvI⟩
  have hφb : φ b = v := (hspec v (hsub hvI)).2
  have hφab : φ b - φ a ≠ 0 := sub_ne_zero.2 (by rw [hφa, hφb]; exact hvu)
  have hbη : dist b a < η₁ := hrpη hvI hdist
  have hslope : slope (fun v => g (rp v)) u v = (g b - g a) / (φ b - φ a) := by
    rw [slope_def_field, hφa, hφb]
  obtain ⟨ξ, hξI, hξd, hξeq⟩ : ∃ ξ ∈ Ico 0 r₁, dist ξ a < η₁ ∧
      (g b - g a) / (φ b - φ a) = D ξ := by
    have hab : a ≠ b := fun h => hvu (by rw [← hφb, ← h, hφa])
    rcases lt_or_gt_of_ne hab with h | h
    · have hIcc : Icc a b ⊆ Ico 0 r₁ := fun x hx => ⟨haI.1.trans hx.1, lt_of_le_of_lt hx.2 hbI.2⟩
      have hIoo : ∀ x ∈ Ioo a b, x ∈ Ioo 0 r₁ := fun x hx =>
        ⟨lt_of_le_of_lt haI.1 hx.1, lt_trans hx.2 hbI.2⟩
      obtain ⟨ξ, hξ, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ' h
        (hφc.mono fun x hx => ⟨(hIcc hx).1, (hIcc hx).2.le⟩) (fun x hx => hφd x (hIoo x hx))
        g g' (hgc.mono hIcc) (fun x hx => hgd x (hIoo x hx))
      refine ⟨ξ, ⟨(hIoo ξ hξ).1.le, (hIoo ξ hξ).2⟩, ?_, ?_⟩
      · rw [Real.dist_eq, abs_of_pos (by linarith [hξ.1])]
        rw [Real.dist_eq, abs_of_pos (by linarith)] at hbη
        linarith [hξ.2]
      · rw [hDeq ξ (hIoo ξ hξ), div_eq_div_iff hφab (hφ'0 ξ (hIoo ξ hξ)), he]
        ring
    · have hIcc : Icc b a ⊆ Ico 0 r₁ := fun x hx => ⟨hbI.1.trans hx.1, lt_of_le_of_lt hx.2 haI.2⟩
      have hIoo : ∀ x ∈ Ioo b a, x ∈ Ioo 0 r₁ := fun x hx =>
        ⟨lt_of_le_of_lt hbI.1 hx.1, lt_trans hx.2 haI.2⟩
      obtain ⟨ξ, hξ, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ' h
        (hφc.mono fun x hx => ⟨(hIcc hx).1, (hIcc hx).2.le⟩) (fun x hx => hφd x (hIoo x hx))
        g g' (hgc.mono hIcc) (fun x hx => hgd x (hIoo x hx))
      refine ⟨ξ, ⟨(hIoo ξ hξ).1.le, (hIoo ξ hξ).2⟩, ?_, ?_⟩
      · rw [Real.dist_eq, abs_of_neg (by linarith [hξ.2])]
        rw [Real.dist_eq, abs_of_neg (by linarith)] at hbη
        linarith [hξ.1]
      · rw [hDeq ξ (hIoo ξ hξ), div_eq_div_iff hφab (hφ'0 ξ (hIoo ξ hξ))]
        linear_combination -he
  rw [hslope, hξeq]
  exact hD hξI hξd

end Inverse

/-! ### The even-profile lemma -/

theorem hasDerivAt_neg_comp {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' (-x)) :
    HasDerivAt (fun y => f (-y)) (-f') x := by
  have := h.comp x (hasDerivAt_neg x)
  simpa [Function.comp_def] using this

/-- The even-function step at a diameter, in one variable. A smooth `φ` with
`φ(0) = φ'(0) = 0 < φ''(0)` is strictly monotone on either side of `0`; if `f` takes equal values
wherever `φ` does, then `f = G ∘ φ` near `0⁺` with `G = f ∘ r₊` smooth on `[0, δ)`. -/
theorem even_profile (f φ φ' : ℝ → ℝ) (r₀ c : ℝ) (hr₀ : 0 < r₀) (hc : 0 < c)
    (hf : ContDiffOn ℝ ∞ f (Ioo (-r₀) r₀)) (hφ : ContDiffOn ℝ ∞ φ (Ioo (-r₀) r₀))
    (hφ0 : φ 0 = 0) (hφd : ∀ r ∈ Ioo (-r₀) r₀, HasDerivAt φ (φ' r) r) (hφ'0 : φ' 0 = 0)
    (hφ'd : HasDerivAt φ' c 0)
    (hmatch : ∀ r ∈ Ioo (-r₀) r₀, ∀ r' ∈ Ioo (-r₀) r₀, φ r = φ r' → f r = f r') :
    ∃ (G : ℝ → ℝ) (δ r₁ : ℝ), 0 < δ ∧ 0 < r₁ ∧ r₁ < r₀ ∧ ContDiffOn ℝ ∞ G (Ico 0 δ) ∧
      ∀ r ∈ Icc 0 r₁, φ r < δ ∧ f r = G (φ r) := by
  have hO₀ : IsOpen (Ioo (-r₀) r₀) := isOpen_Ioo
  have h0mem : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr₀⟩
  have hφ'eq : ∀ r ∈ Ioo (-r₀) r₀, deriv φ r = φ' r := fun r hr => (hφd r hr).deriv
  have hdφ : ContDiffOn ℝ ∞ (deriv φ) (Ioo (-r₀) r₀) := hφ.deriv_of_isOpen hO₀ (by simp)
  obtain ⟨Hφ, hHφs, hHφ0, hHφ⟩ := hadamard hdφ (by rw [hφ'eq 0 h0mem, hφ'0])
  have hc' : Hφ 0 = c := by
    rw [hHφ0]
    have hev : deriv φ =ᶠ[𝓝 0] φ' := eventually_of_mem (hO₀.mem_nhds h0mem) hφ'eq
    rw [hev.deriv_eq]
    exact hφ'd.deriv
  have hHc : ContinuousAt Hφ 0 := hHφs.continuousOn.continuousAt (hO₀.mem_nhds h0mem)
  obtain ⟨ρ, hρ, hρH⟩ := Metric.eventually_nhds_iff.1
    (hHc.eventually (lt_mem_nhds (by rw [hc']; exact hc : (0 : ℝ) < Hφ 0)))
  set r₁ := min ρ r₀ / 2 with hr₁_def
  have hr₁ : 0 < r₁ := by positivity
  have hr₁ρ : r₁ < ρ := by
    have := min_le_left ρ r₀
    have := half_lt_self (lt_min hρ hr₀)
    linarith
  have hr₁r₀ : r₁ < r₀ := by
    have := min_le_right ρ r₀
    have := half_lt_self (lt_min hρ hr₀)
    linarith
  have hin : ∀ r, |r| ≤ r₁ → r ∈ Ioo (-r₀) r₀ := fun r hr => by
    have := abs_le.1 hr
    constructor <;> linarith [this.1, this.2]
  have hHpos : ∀ r, |r| ≤ r₁ → 0 < Hφ r := fun r hr =>
    hρH (by rw [Real.dist_eq, sub_zero]; linarith)
  have hdφr : ∀ r, |r| ≤ r₁ → deriv φ r = r * Hφ r := fun r hr => hHφ r (hin r hr)
  have hφdiff : ∀ r, |r| ≤ r₁ → HasDerivAt φ (deriv φ r) r := fun r hr => by
    rw [hφ'eq r (hin r hr)]
    exact hφd r (hin r hr)
  have hφcont : ContinuousOn φ (Icc (-r₁) r₁) := fun r hr =>
    (hφdiff r (abs_le.2 hr)).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn φ (Icc 0 r₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 r₁)
      (hφcont.mono (Icc_subset_Icc (by linarith) le_rfl)) fun r hr => by
        rw [interior_Icc] at hr
        have hr' : |r| ≤ r₁ := abs_le.2 ⟨by linarith [hr.1], hr.2.le⟩
        rw [hdφr r hr']
        exact mul_pos hr.1 (hHpos r hr')
  have hanti : StrictAntiOn φ (Icc (-r₁) 0) :=
    strictAntiOn_of_deriv_neg (convex_Icc (-r₁) 0)
      (hφcont.mono (Icc_subset_Icc le_rfl (by linarith))) fun r hr => by
        rw [interior_Icc] at hr
        have hr' : |r| ≤ r₁ := abs_le.2 ⟨hr.1.le, by linarith [hr.2]⟩
        rw [hdφr r hr']
        exact mul_neg_of_neg_of_pos hr.2 (hHpos r hr')
  -- the reflected function
  set ψ : ℝ → ℝ := fun r => φ (-r) with hψ_def
  have hψc : ContinuousOn ψ (Icc 0 r₁) := hφcont.comp continuous_neg.continuousOn
    fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hψm : StrictMonoOn ψ (Icc 0 r₁) := fun x hx y hy hxy =>
    hanti ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
      (by linarith)
  have hψ0 : ψ 0 = 0 := by simp [ψ, hφ0]
  have hφr₁ : 0 < φ r₁ := by
    rw [← hφ0]; exact hmono ⟨le_rfl, hr₁.le⟩ ⟨hr₁.le, le_rfl⟩ hr₁
  have hφmr₁ : 0 < φ (-r₁) := by
    rw [← hφ0]; exact hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  set δ := min (φ r₁) (φ (-r₁)) with hδ_def
  have hδ : 0 < δ := lt_min hφr₁ hφmr₁
  have hδ₁ : δ ≤ φ r₁ := min_le_left _ _
  have hδ₂ : δ ≤ ψ r₁ := min_le_right _ _
  set O := Ioo (-r₁) r₁ with hO_def
  have hOsub : O ⊆ Ioo (-r₀) r₀ := fun r hr => hin r (abs_le.2 ⟨hr.1.le, hr.2.le⟩)
  set rp := Function.invFunOn φ (Icc 0 r₁) with hrp
  set rm := fun v => -Function.invFunOn ψ (Icc 0 r₁) v with hrm
  have hrp_spec : ∀ v ∈ Ico 0 δ, rp v ∈ Ico 0 r₁ ∧ φ (rp v) = v := fun v hv => by
    obtain ⟨hm, he⟩ := inv_spec hr₁.le (hφcont.mono (Icc_subset_Icc (by linarith) le_rfl)) hφ0
      (⟨hv.1, hv.2.le.trans hδ₁⟩ : v ∈ Icc 0 (φ r₁))
    rw [← hrp] at hm he
    refine ⟨⟨hm.1, lt_of_le_of_ne hm.2 fun h => ?_⟩, he⟩
    rw [h] at he
    linarith [hv.2]
  have hrm_spec : ∀ v ∈ Ico 0 δ, rm v ∈ Ioc (-r₁) 0 ∧ φ (rm v) = v := fun v hv => by
    obtain ⟨hm, he⟩ := inv_spec hr₁.le hψc hψ0 (⟨hv.1, hv.2.le.trans hδ₂⟩ : v ∈ Icc 0 (ψ r₁))
    have hrmv : rm v = -Function.invFunOn ψ (Icc 0 r₁) v := rfl
    refine ⟨⟨?_, by rw [hrmv]; linarith [hm.1]⟩, ?_⟩
    · rw [hrmv, neg_lt_neg_iff]
      refine lt_of_le_of_ne hm.2 fun h => ?_
      rw [h] at he
      linarith [hv.2]
    · rw [hrmv]
      exact he
  have hrp_inv : ∀ r ∈ Icc 0 r₁, rp (φ r) = r := fun r hr => inv_apply hmono hr
  have hrm_inv : ∀ r ∈ Icc (-r₁) 0, rm (φ r) = r := fun r hr => by
    have h1 : φ r = ψ (-r) := by show φ r = φ (-(-r)); rw [neg_neg]
    have h2 := inv_apply hψm (r := -r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    show -Function.invFunOn ψ (Icc 0 r₁) (φ r) = r
    rw [h1, h2, neg_neg]
  have h0O : (0 : ℝ) ∈ O := ⟨by linarith, hr₁⟩
  have hHφpos : ∀ r ∈ O, 0 < Hφ r := fun r hr => hHpos r (abs_le.2 ⟨hr.1.le, hr.2.le⟩)
  have hφ'O : ∀ r ∈ O, φ' r = r * Hφ r := fun r hr => by
    rw [← hφ'eq r (hOsub hr)]
    exact hdφr r (abs_le.2 ⟨hr.1.le, hr.2.le⟩)
  -- a function of `r` takes equal values wherever `φ` does once it does so along `r₊`, `r₋`
  have hmatch_of : ∀ D : ℝ → ℝ, (∀ u ∈ Ico 0 δ, D (rp u) = D (rm u)) →
      ∀ r ∈ O, ∀ r' ∈ O, φ r = φ r' → D r = D r' := by
    have key : ∀ D : ℝ → ℝ, (∀ u ∈ Ico 0 δ, D (rp u) = D (rm u)) →
        ∀ r ∈ O, ∀ r' ∈ O, 0 ≤ r → r' ≤ 0 → φ r = φ r' → D r = D r' := by
      intro D hD r hr r' hr' hr0 hr'0 he
      have hu : φ r ∈ Ico 0 δ := by
        refine ⟨?_, lt_min (hmono ⟨hr0, hr.2.le⟩ ⟨hr₁.le, le_rfl⟩ hr.2) ?_⟩
        · rw [← hφ0]
          exact hmono.monotoneOn ⟨le_rfl, hr₁.le⟩ ⟨hr0, hr.2.le⟩ hr0
        · rw [he]
          exact hanti ⟨le_rfl, by linarith⟩ ⟨hr'.1.le, hr'0⟩ hr'.1
      calc D r = D (rp (φ r)) := by rw [hrp_inv r ⟨hr0, hr.2.le⟩]
        _ = D (rm (φ r)) := hD _ hu
        _ = D r' := by rw [he, hrm_inv r' ⟨hr'.1.le, hr'0⟩]
    intro D hD r hr r' hr' he
    rcases le_total 0 r with hr0 | hr0 <;> rcases le_total 0 r' with hr'0 | hr'0
    · rw [hmono.injOn ⟨hr0, hr.2.le⟩ ⟨hr'0, hr'.2.le⟩ he]
    · exact key D hD r hr r' hr' hr0 hr'0 he
    · exact (key D hD r' hr' r hr hr'0 hr0 he.symm).symm
    · rw [hanti.injOn ⟨hr.1.le, hr0⟩ ⟨hr'.1.le, hr'0⟩ he]
  -- two roots of `φ = u` on either side of `0`, within `[-a, a]`
  have hpartner : ∀ a, 0 < a → a ≤ r₁ →
      ∃ b b', -a ≤ b ∧ b < 0 ∧ 0 < b' ∧ b' ≤ a ∧ φ b = φ b' := by
    intro a ha har
    have hφa : 0 < φ a := by
      rw [← hφ0]
      exact hmono ⟨le_rfl, hr₁.le⟩ ⟨ha.le, har⟩ ha
    have hφma : 0 < φ (-a) := by
      rw [← hφ0]
      exact hanti ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    rcases le_or_gt (φ a) (φ (-a)) with h | h
    · obtain ⟨b, hb, hbe⟩ := intermediate_value_Icc' (by linarith : -a ≤ 0)
        (hφcont.mono (Icc_subset_Icc (by linarith) (by linarith)))
        (⟨by rw [hφ0]; exact hφa.le, h⟩ : φ a ∈ Icc (φ 0) (φ (-a)))
      refine ⟨b, a, hb.1, lt_of_le_of_ne hb.2 fun h0 => ?_, ha, le_rfl, hbe⟩
      rw [h0, hφ0] at hbe
      linarith
    · obtain ⟨b', hb', hbe⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ a)
        (hφcont.mono (Icc_subset_Icc (by linarith) har))
        (⟨by rw [hφ0]; exact hφma.le, h.le⟩ : φ (-a) ∈ Icc (φ 0) (φ a))
      refine ⟨-a, b', le_rfl, by linarith, lt_of_le_of_ne hb'.1 fun h0 => ?_, hb'.2, hbe.symm⟩
      rw [← h0, hφ0] at hbe
      linarith
  -- one derivative step: `(g ∘ r₊)' = Dg ∘ r₊` with `Dg` in the same class
  have hstep : ∀ g : ℝ → ℝ, ContDiffOn ℝ ∞ g O → (∀ r ∈ O, ∀ r' ∈ O, φ r = φ r' → g r = g r') →
      ∃ D : ℝ → ℝ, (ContDiffOn ℝ ∞ D O ∧ ∀ r ∈ O, ∀ r' ∈ O, φ r = φ r' → D r = D r') ∧
        ∀ u ∈ Ico 0 δ, HasDerivWithinAt (fun v => g (rp v)) (D (rp u)) (Ico 0 δ) u := by
    intro g hg hgm
    have hgd : ∀ r ∈ O, HasDerivAt g (deriv g r) r := fun r hr =>
      ((hg.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
    have hdg : ContDiffOn ℝ ∞ (deriv g) O := hg.deriv_of_isOpen isOpen_Ioo (by simp)
    have hd0 : deriv g 0 = 0 := by
      by_contra hne
      have hdc : ContinuousAt (deriv g) 0 :=
        hdg.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0O)
      obtain ⟨ε, hε, hεd⟩ := Metric.eventually_nhds_iff.1
        (hdc.eventually (isOpen_compl_singleton.mem_nhds hne))
      have hεr : 0 < min ε r₁ := lt_min hε hr₁
      have ha : 0 < min ε r₁ / 2 := half_pos hεr
      have haε : min ε r₁ / 2 < ε := by
        have := min_le_left ε r₁
        have := half_lt_self hεr
        linarith
      have har : min ε r₁ / 2 < r₁ := by
        have := min_le_right ε r₁
        have := half_lt_self hεr
        linarith
      obtain ⟨b, b', hb1, hb2, hb3, hb4, hbe⟩ := hpartner _ ha har.le
      obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_zero (by linarith : b < b')
        (hg.continuousOn.mono fun x hx =>
          (⟨by linarith [hx.1], by linarith [hx.2]⟩ : x ∈ Ioo (-r₁) r₁))
        (hgm b ⟨by linarith, by linarith⟩ b' ⟨by linarith, by linarith⟩ hbe)
      exact hεd (show dist ξ 0 < ε by
        rw [Real.dist_eq, sub_zero, abs_lt]
        constructor <;> linarith [hξ.1, hξ.2]) hξd
    obtain ⟨Hg, hHgs, -, hHg⟩ := hadamard hdg hd0
    set Dg : ℝ → ℝ := fun r => Hg r / Hφ r with hDg_def
    have hDs : ContDiffOn ℝ ∞ Dg O :=
      hHgs.div (hHφs.mono hOsub) fun r hr => (hHφpos r hr).ne'
    have hDeq : ∀ r ∈ O, r ≠ 0 → Dg r = deriv g r / φ' r := fun r hr hr0 => by
      rw [hHg r hr, hφ'O r hr, mul_div_mul_left _ _ hr0]
    have hIco : Ico 0 r₁ ⊆ O := fun r hr => ⟨by linarith [hr.1], hr.2⟩
    have hIoo : ∀ ξ ∈ Ioo 0 r₁, ξ ∈ O := fun ξ hξ => ⟨by linarith [hξ.1], hξ.2⟩
    have hIco' : ∀ r ∈ Ico 0 r₁, -r ∈ O := fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hIoo' : ∀ ξ ∈ Ioo 0 r₁, -ξ ∈ O := fun ξ hξ => ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
    have hdp : ∀ u ∈ Ico 0 δ, HasDerivWithinAt (fun v => g (rp v)) (Dg (rp u)) (Ico 0 δ) u :=
      fun u hu => inverse_slope (φ' := φ') (g := g) (g' := deriv g) (D := Dg) hr₁
        (hφcont.mono (Icc_subset_Icc (by linarith) le_rfl)) hmono hφ0
        (fun ξ hξ => hφd ξ (hOsub (hIoo ξ hξ)))
        (fun ξ hξ => by
          rw [hφ'O ξ (hIoo ξ hξ)]
          exact mul_ne_zero hξ.1.ne' (hHφpos ξ (hIoo ξ hξ)).ne')
        (hg.continuousOn.mono hIco) (fun ξ hξ => hgd ξ (hIoo ξ hξ))
        (hDs.continuousOn.mono hIco) (fun ξ hξ => hDeq ξ (hIoo ξ hξ) hξ.1.ne') hδ₁ hu
    have hdm : ∀ u ∈ Ico 0 δ, HasDerivWithinAt (fun v => g (rm v)) (Dg (rm u)) (Ico 0 δ) u :=
      fun u hu => inverse_slope (φ := ψ) (φ' := fun ξ => -φ' (-ξ)) (g := fun r => g (-r))
        (g' := fun ξ => -deriv g (-ξ)) (D := fun r => Dg (-r)) hr₁ hψc hψm hψ0
        (fun ξ hξ => hasDerivAt_neg_comp (hφd (-ξ) (hOsub (hIoo' ξ hξ))))
        (fun ξ hξ => by
          show -φ' (-ξ) ≠ 0
          rw [hφ'O (-ξ) (hIoo' ξ hξ), neg_ne_zero]
          exact mul_ne_zero (neg_ne_zero.2 hξ.1.ne') (hHφpos _ (hIoo' ξ hξ)).ne')
        (hg.continuousOn.comp continuous_neg.continuousOn fun r hr => hIco' r hr)
        (fun ξ hξ => hasDerivAt_neg_comp (hgd (-ξ) (hIoo' ξ hξ)))
        (hDs.continuousOn.comp continuous_neg.continuousOn fun r hr => hIco' r hr)
        (fun ξ hξ => by
          show Dg (-ξ) = -deriv g (-ξ) / -φ' (-ξ)
          rw [neg_div_neg_eq]
          exact hDeq (-ξ) (hIoo' ξ hξ) (neg_ne_zero.2 hξ.1.ne')) hδ₂ hu
    have hcomp : ∀ v ∈ Ico 0 δ, g (rp v) = g (rm v) := fun v hv =>
      hgm _ (hIco (hrp_spec v hv).1) _
        ⟨(hrm_spec v hv).1.1, by linarith [(hrm_spec v hv).1.2]⟩
        (by rw [(hrm_spec v hv).2, (hrp_spec v hv).2])
    have hkey : ∀ u ∈ Ico 0 δ, Dg (rp u) = Dg (rm u) := fun u hu =>
      (uniqueDiffOn_Ico 0 δ u hu).eq_deriv _ (hdp u hu) ((hdm u hu).congr_of_mem hcomp hu)
    exact ⟨Dg, ⟨hDs, hmatch_of Dg hkey⟩, hdp⟩
  -- induction on the order
  have hind : ∀ n : ℕ, ∀ g : ℝ → ℝ, ContDiffOn ℝ ∞ g O →
      (∀ r ∈ O, ∀ r' ∈ O, φ r = φ r' → g r = g r') →
        ContDiffOn ℝ n (fun v => g (rp v)) (Ico 0 δ) := by
    intro n
    induction n with
    | zero =>
      intro g hg hgm
      obtain ⟨D, -, hd⟩ := hstep g hg hgm
      simp only [Nat.cast_zero, contDiffOn_zero]
      exact fun u hu => (hd u hu).continuousWithinAt
    | succ n ih =>
      intro g hg hgm
      obtain ⟨D, ⟨hDs, hDm⟩, hd⟩ := hstep g hg hgm
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 δ)]
      refine ⟨fun u hu => (hd u hu).differentiableWithinAt, fun h => by simp at h, ?_⟩
      exact (ih D hDs hDm).congr fun u hu => (hd u hu).derivWithin (uniqueDiffOn_Ico 0 δ u hu)
  have hfm : ∀ r ∈ O, ∀ r' ∈ O, φ r = φ r' → f r = f r' := fun r hr r' hr' he =>
    hmatch r (hOsub hr) r' (hOsub hr') he
  have hG : ContDiffOn ℝ ∞ (fun v => f (rp v)) (Ico 0 δ) :=
    contDiffOn_infty.2 fun n => hind n f (hf.mono hOsub) hfm
  have hδ2 : δ / 2 ∈ Ico 0 δ := ⟨by linarith, by linarith⟩
  obtain ⟨hq1, hq2⟩ := hrp_spec (δ / 2) hδ2
  refine ⟨fun v => f (rp v), δ, rp (δ / 2), hδ, lt_of_le_of_ne hq1.1 fun h => ?_,
    by linarith [hq1.2], hG, fun r hr => ?_⟩
  · rw [← h, hφ0] at hq2
    linarith
  · have hrI : r ∈ Icc 0 r₁ := ⟨hr.1, hr.2.trans hq1.2.le⟩
    have hle : φ r ≤ δ / 2 := by
      rw [← hq2]
      exact hmono.monotoneOn hrI ⟨hq1.1, hq1.2.le⟩ hr.2
    refine ⟨by linarith, ?_⟩
    show f r = f (rp (φ r))
    rw [hrp_inv r hrI]

end PrimitiveRank

end QS
