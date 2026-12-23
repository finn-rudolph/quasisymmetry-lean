module

public import QS.Defs.RankEstimates
import QS.Lib.Vector3
import QS.Proofs.AxialStrengthLeaves
import QS.Proofs.PrimitiveRankHessian
import QS.Proofs.PrimitiveRankSignature
import QS.Proofs.PrimitiveRankProfile
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue

/-! Ranks one and two of `PrimitiveRanks`: the signed label.

Take a core point `x` and a direction `b` with `σ D²Ψ(x)(b,b) > 0` (`exists_pos_direction`).
On the ray `x + r b`, `σ(Ψ - Ψ₀)` and `σ ∂_b Ψ` are positive for small `r > 0`. Every small
leaf meets the ray, so the speed `a` has no zero below some level `t₁` and `g = σ(ψ - Ψ₀) > 0`
there, with `ψ` the radial primitive. Since `g → 0` at the core end (`shrinking`), `σ a > 0`
there (`pos_of_limit`), so `g` is strictly increasing and `u = σ(Ψ - Ψ₀) = g(s)` is a regular
label off the core. The profiles of `A` and `p` in `u` come from the even-function step at the
diameter through `x` (`even_profile`), whose matching hypothesis is that equal values of `u`
on the diameter lie on one leaf or on the core. -/

public section

namespace QS

namespace PrimitiveRank

open scoped ContDiff
open Set Filter Topology

/-- The sign of a derivative from the limit of its primitive at the lower end. -/
theorem pos_of_limit {J : Set ℝ} (hJ : J.OrdConnected) {g h : ℝ → ℝ} {t₁ : ℝ} (ht₁ : t₁ ∈ J)
    (hJt : ∀ t ∈ J, t ≤ t₁) (hg : ∀ t ∈ J, HasDerivAt g (h t) t) (hh : ContinuousOn h J)
    (hne : ∀ t ∈ J, h t ≠ 0) (hpos : 0 < g t₁) (hlim : ∀ η > 0, ∃ t ∈ J, g t < η) :
    ∀ t ∈ J, 0 < h t := by
  by_cases hneg : ∃ t ∈ J, h t < 0
  · exfalso
    obtain ⟨t₀, ht₀, hlt⟩ := hneg
    have hall : ∀ t ∈ J, h t < 0 := by
      intro t ht
      rcases lt_or_gt_of_ne (hne t ht) with h1 | h1
      · exact h1
      · exfalso
        obtain ⟨τ, hτ, hτ0⟩ := hJ.isPreconnected.intermediate_value ht₀ ht hh ⟨hlt.le, h1.le⟩
        exact hne τ hτ hτ0
    have hgc : ContinuousOn g J := fun t ht => (hg t ht).continuousAt.continuousWithinAt
    have hanti : AntitoneOn g J := antitoneOn_of_deriv_nonpos hJ.convex hgc
      (fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hg t (interior_subset ht)).deriv]; exact (hall t (interior_subset ht)).le)
    obtain ⟨t, ht, hgt⟩ := hlim (g t₁) hpos
    have := hanti ht ht₁ (hJt t ht)
    linarith
  · simp only [not_exists, not_and, not_lt] at hneg
    intro t ht
    exact lt_of_le_of_ne (hneg t ht) (hne t ht).symm

section Label

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}

/-- At positive rank the signed second derivative is positive in some direction. -/
theorem exists_pos_direction (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {d : ℕ} {σ : ℝ}
    (hS : HasPrimitiveSignature Γ K Ψ d σ) (hd : d ≠ 0) {x : E3} (hx : x ∈ Γ) :
    ∃ b : E3, 0 < σ * fderiv ℝ (fderiv ℝ Ψ) x b b := by
  have hxU := core_subset hF hx
  have hg := primitive_gradient_differentiableAt hF hC hxU
  have hf := primitive_fderiv_differentiableAt hF hC hxU
  have hσ0 : σ ≠ 0 := by rcases hS.sign with h | h <;> rw [h] <;> norm_num
  have hsemi : ∀ u, 0 ≤ σ * fderiv ℝ (fderiv ℝ Ψ) x u u := fun u => by
    rw [← inner_hessian hg hf]; exact hS.semidefinite x hx u
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  have hzero : ∀ u, primitiveHessian Ψ x u = 0 := fun u =>
    (hessian_eq_zero_iff hg hf u).2 (eq_zero_of_semidefinite (primitive_symm hF hC hxU) hsemi
      (le_antisymm (hcon u) (hsemi u)) hσ0)
  have hrange : LinearMap.range (primitiveHessian Ψ x).toLinearMap = ⊥ := by
    rw [LinearMap.range_eq_bot]
    refine LinearMap.ext fun u => ?_
    simp [hzero u]
  have := hS.rank x hx
  unfold primitiveRank at this
  rw [hrange, finrank_bot] at this
  exact hd this.symm

/-- Every leaf below some level meets a given segment from the core. -/
theorem leaves_meet_ray (hF : IsAngularFilling U Γ B p s I) {x b : E3} (hx : x ∈ Γ) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hout : x + r₀ • b ∉ Γ) :
    ∃ t₁ ∈ I, ∀ t ∈ I, t ≤ t₁ → ∃ r ∈ Ioo 0 r₀, x + r • b ∈ leaf (U \ Γ) s t := by
  obtain ⟨t₁, ht₁, hdisj⟩ := Axial.eventually_disjoint_inside hF
    (isCompact_singleton (x := x + r₀ • b)) (disjoint_singleton_left.2 hout)
  refine ⟨t₁, ht₁, fun t ht htt => ?_⟩
  exact Axial.exists_leaf_on_ray hF ht hx hr₀.le (disjoint_singleton_left.1 (hdisj t ht htt))

theorem min_mem_of_mem {I : Set ℝ} {t t' : ℝ} (ht : t ∈ I) (ht' : t' ∈ I) : min t t' ∈ I := by
  rcases min_choice t t' with h | h <;> rw [h] <;> assumption

theorem mem_diff_of_inside {t : ℝ} {y : E3} (hy : y ∈ inside U Γ s t) (hyΓ : y ∉ Γ) :
    y ∈ U \ Γ ∧ s y ≤ t := by
  rcases hy with h | h
  · exact absurd h hyΓ
  · exact h

theorem inside_subset (hF : IsAngularFilling U Γ B p s I) {t : ℝ} : inside U Γ s t ⊆ U := by
  rintro y (hy | hy)
  · exact core_subset hF hy
  · exact hy.1.1

theorem signedLabel_of (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {d : ℕ} {σ : ℝ}
    (hS : HasPrimitiveSignature Γ K Ψ d σ) (hd : d ≠ 0) :
    HasSignedLabel U Γ B p s I K Ψ a Ψ₀ σ := by
  have hU := hF.equilibrium.isOpen
  have hσ0 : σ ≠ 0 := by rcases hS.sign with h | h <;> rw [h] <;> norm_num
  obtain ⟨-, γ, L, -, hrange, -⟩ := hF.axis
  have hx : γ 0 ∈ Γ := hrange ▸ ⟨0, rfl⟩
  set x := γ 0 with hx_def
  have hxU := core_subset hF hx
  obtain ⟨b, hb⟩ := exists_pos_direction hF hC hS hd hx
  set c := σ * fderiv ℝ (fderiv ℝ Ψ) x b b with hc_def
  -- rays
  obtain ⟨ε₁, hε₁, hpos₁⟩ := primitive_ray hF hC hx hb
  have hb' : 0 < σ * fderiv ℝ (fderiv ℝ Ψ) x (-b) (-b) := by simpa using hb
  obtain ⟨ε₂, hε₂, hpos₂⟩ := primitive_ray hF hC hx hb'
  obtain ⟨ε₃, hε₃, hder⟩ := deriv_pos_on_ray (primitive_fderiv_differentiableAt hF hC hxU)
    (hC.critical x hx) hb
  set ε := min ε₁ (min ε₂ ε₃) with hε_def
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ hε₃)
  have hεle₁ : ε ≤ ε₁ := min_le_left _ _
  have hεle₂ : ε ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hεle₃ : ε ≤ ε₃ := (min_le_right _ _).trans (min_le_right _ _)
  -- the signed primitive and its profile
  set u : E3 → ℝ := fun y => σ * (Ψ y - Ψ₀) with hu_def
  obtain ⟨ψ, -, hψd, hψ⟩ := hC.extended.regular.radial
  set g : ℝ → ℝ := fun t => σ * (ψ t - Ψ₀) with hg_def
  have hug : ∀ y ∈ U \ Γ, u y = g (s y) := fun y hy => by simp [u, g, hψ y hy]
  have huΓ : ∀ y ∈ Γ, u y = 0 := fun y hy => by simp [u, hC.value y hy]
  have hupos : ∀ r : ℝ, r ≠ 0 → |r| < ε → 0 < u (x + r • b) := by
    intro r hr hrε
    rcases lt_or_gt_of_ne hr with hneg | hpos
    · have := hpos₂ (-r) ⟨neg_pos.2 hneg, by
        rw [abs_of_neg hneg] at hrε; exact lt_of_lt_of_le hrε hεle₂⟩
      simpa [u, neg_smul_neg] using this
    · have := hpos₁ r ⟨hpos, by rw [abs_of_pos hpos] at hrε; exact lt_of_lt_of_le hrε hεle₁⟩
      simpa [u] using this
  have hoffΓ : ∀ r : ℝ, r ≠ 0 → |r| < ε → x + r • b ∉ Γ := fun r hr hrε hin => by
    have := hupos r hr hrε
    rw [huΓ _ hin] at this
    exact lt_irrefl _ this
  -- the speed has no zero on the leaves met by the ray
  have hspeed : ∀ r ∈ Ioo 0 ε, x + r • b ∈ U \ Γ → a (s (x + r • b)) ≠ 0 := by
    intro r hr hy ha
    have h1 := hder r ⟨hr.1, lt_of_lt_of_le hr.2 hεle₃⟩
    rw [fderiv_eq_inner_gradient, hC.extended.regular.speed _ hy, ha, zero_smul,
      inner_zero_left, mul_zero] at h1
    exact lt_irrefl _ h1
  -- first level
  have hhalf : 0 < ε / 2 := half_pos hε
  have hhalfε : ε / 2 < ε := half_lt_self hε
  obtain ⟨t₁, ht₁, hmeet₁⟩ := leaves_meet_ray hF (b := b) hx hhalf
    (hoffΓ _ hhalf.ne' (by rw [abs_of_pos hhalf]; exact hhalfε))
  set J := I ∩ Iic t₁ with hJ_def
  have hJ : J.OrdConnected := hF.label.interval_connected.inter ordConnected_Iic
  have hJfacts : ∀ t ∈ J, a t ≠ 0 ∧ 0 < g t := by
    intro t ht
    obtain ⟨r, hr, hy⟩ := hmeet₁ t ht.1 ht.2
    have hrε : r ∈ Ioo 0 ε := ⟨hr.1, hr.2.trans hhalfε⟩
    have hs := hy.2
    refine ⟨hs ▸ hspeed r hrε hy.1, ?_⟩
    rw [← hs, ← hug _ hy.1]
    exact hupos r hrε.1.ne' (by rw [abs_of_pos hrε.1]; exact hrε.2)
  have hgd : ∀ t ∈ J, HasDerivAt g (σ * a t) t := fun t ht =>
    ((hψd t ht.1).sub_const Ψ₀).const_mul σ
  have hac : ContinuousOn (fun t => σ * a t) J :=
    continuousOn_const.mul (hC.extended.regular.speed_smooth.continuousOn.mono inter_subset_left)
  have hlim : ∀ η > 0, ∃ t ∈ J, g t < η := by
    intro η hη
    have hΨc : ContinuousOn u U :=
      continuousOn_const.mul (hC.extended.primitive.smooth.continuousOn.sub continuousOn_const)
    set W := U ∩ u ⁻¹' Iio η
    have hW : IsOpen W := hΨc.isOpen_inter_preimage hU isOpen_Iio
    have hΓW : Γ ⊆ W := fun y hy => ⟨core_subset hF hy, by
      show u y < η; rw [huΓ y hy]; exact hη⟩
    obtain ⟨t, ht, hsub⟩ := hF.shrinking W hW hΓW
    have ht' : min t t₁ ∈ I := min_mem_of_mem ht ht₁
    rw [← hF.label.image_eq] at ht'
    obtain ⟨y, hy, hsy⟩ := ht'
    have hyin : y ∈ inside U Γ s t := Or.inr ⟨hy, by rw [hsy]; exact min_le_left _ _⟩
    refine ⟨s y, ⟨hF.label.image_eq ▸ mem_image_of_mem s hy, by
      rw [hsy]; exact min_le_right _ _⟩, ?_⟩
    rw [← hug y hy]
    exact (hsub hyin).2
  have hsign : ∀ t ∈ J, 0 < σ * a t :=
    pos_of_limit hJ ⟨ht₁, le_rfl⟩ (fun t ht => ht.2) hgd hac
      (fun t ht => mul_ne_zero hσ0 (hJfacts t ht).1) (hJfacts t₁ ⟨ht₁, le_rfl⟩).2 hlim
  have hmono : StrictMonoOn g J :=
    strictMonoOn_of_deriv_pos hJ.convex
      (fun t ht => (hgd t ht).continuousAt.continuousWithinAt)
      (fun t ht => by rw [(hgd t (interior_subset ht)).deriv]; exact hsign t (interior_subset ht))
  -- the diameter through x inside the first solid
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    (mem_interior_iff_mem_nhds.1 ((hF.enclosed t₁ ht₁).2 hx))
  set r₀ := min (ε / 2) (ρ / (‖b‖ + 1)) with hr₀_def
  have hnb : 0 < ‖b‖ + 1 := by positivity
  have hr₀ : 0 < r₀ := lt_min hhalf (div_pos hρ hnb)
  have hr₀ε : r₀ < ε := lt_of_le_of_lt (min_le_left _ _) hhalfε
  have hseg : ∀ r ∈ Ioo (-r₀) r₀, x + r • b ∈ inside U Γ s t₁ := by
    intro r hr
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hr' : |r| < ρ / (‖b‖ + 1) := lt_of_lt_of_le (abs_lt.2 hr) (min_le_right _ _)
    rw [lt_div_iff₀ hnb] at hr'
    nlinarith [abs_nonneg r, norm_nonneg b]
  have hsegU : ∀ r ∈ Ioo (-r₀) r₀, x + r • b ∈ U := fun r hr => inside_subset hF (hseg r hr)
  -- equal values of u on the diameter lie on the core or on one leaf
  have hmatch : ∀ r ∈ Ioo (-r₀) r₀, ∀ r' ∈ Ioo (-r₀) r₀, u (x + r • b) = u (x + r' • b) →
      (x + r • b ∈ Γ ∧ x + r' • b ∈ Γ) ∨
        (x + r • b ∈ U \ Γ ∧ x + r' • b ∈ U \ Γ ∧ s (x + r • b) = s (x + r' • b)) := by
    intro r hr r' hr' heq
    have hrε : ∀ r ∈ Ioo (-r₀) r₀, |r| < ε := fun r hr =>
      lt_trans (abs_lt.2 hr) hr₀ε
    by_cases h0 : r = 0
    · subst h0
      have hr'0 : r' = 0 := by
        by_contra hne
        have := hupos r' hne (hrε r' hr')
        rw [← heq, zero_smul, add_zero, huΓ x hx] at this
        exact lt_irrefl _ this
      subst hr'0
      exact Or.inl ⟨by simpa using hx, by simpa using hx⟩
    · have hr'0 : r' ≠ 0 := by
        rintro rfl
        have := hupos r h0 (hrε r hr)
        rw [heq, zero_smul, add_zero, huΓ x hx] at this
        exact lt_irrefl _ this
      obtain ⟨hy, hys⟩ := mem_diff_of_inside (hseg r hr) (hoffΓ r h0 (hrε r hr))
      obtain ⟨hy', hys'⟩ := mem_diff_of_inside (hseg r' hr') (hoffΓ r' hr'0 (hrε r' hr'))
      refine Or.inr ⟨hy, hy', ?_⟩
      have hJy : s (x + r • b) ∈ J := ⟨hF.label.image_eq ▸ mem_image_of_mem s hy, hys⟩
      have hJy' : s (x + r' • b) ∈ J := ⟨hF.label.image_eq ▸ mem_image_of_mem s hy', hys'⟩
      rw [hug _ hy, hug _ hy'] at heq
      exact hmono.injOn hJy hJy' heq
  -- the functions on the diameter
  have hline : ∀ r : ℝ, HasDerivAt (fun r : ℝ => x + r • b) b r := fun r => by
    simpa using ((hasDerivAt_id r).smul_const b).const_add x
  have hlineC : ContDiff ℝ ∞ (fun r : ℝ => x + r • b) := by fun_prop
  have hmaps : MapsTo (fun r : ℝ => x + r • b) (Ioo (-r₀) r₀) U := fun r hr => hsegU r hr
  have hAsmooth : ContDiffOn ℝ ∞ (angularPairing B K) U :=
    ContDiffOn.inner ℝ hF.equilibrium.field_smooth hC.extended.action.generator_smooth
  set fA : ℝ → ℝ := fun r => angularPairing B K (x + r • b) with hfA
  set fp : ℝ → ℝ := fun r => p (x + r • b) with hfp
  set φ : ℝ → ℝ := fun r => u (x + r • b) with hφ
  set φ' : ℝ → ℝ := fun r => σ * fderiv ℝ Ψ (x + r • b) b with hφ'
  have hfA_s : ContDiffOn ℝ ∞ fA (Ioo (-r₀) r₀) := hAsmooth.comp hlineC.contDiffOn hmaps
  have hfp_s : ContDiffOn ℝ ∞ fp (Ioo (-r₀) r₀) :=
    hF.equilibrium.pressure_smooth.comp hlineC.contDiffOn hmaps
  have hφ_s : ContDiffOn ℝ ∞ φ (Ioo (-r₀) r₀) :=
    (contDiffOn_const.mul (hC.extended.primitive.smooth.sub contDiffOn_const)).comp
      hlineC.contDiffOn hmaps
  have hφ0 : φ 0 = 0 := by simp [φ, huΓ x hx]
  have hφd : ∀ r ∈ Ioo (-r₀) r₀, HasDerivAt φ (φ' r) r := fun r hr => by
    have := (primitive_differentiableAt hF hC (hsegU r hr)).hasFDerivAt.comp_hasDerivAt r (hline r)
    exact (this.sub_const Ψ₀).const_mul σ
  have hφ'0 : φ' 0 = 0 := by simp [φ', hC.critical x hx]
  have hφ'd : HasDerivAt φ' c 0 := by
    have h1 : HasDerivAt (fun r : ℝ => fderiv ℝ Ψ (x + r • b)) (fderiv ℝ (fderiv ℝ Ψ) x b) 0 :=
      (primitive_fderiv_differentiableAt hF hC hxU).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (hline 0) (by simp)
    have h2 := (h1.clm_apply (hasDerivAt_const (0 : ℝ) b)).const_mul σ
    simpa using h2
  have hmA : ∀ r ∈ Ioo (-r₀) r₀, ∀ r' ∈ Ioo (-r₀) r₀, φ r = φ r' → fA r = fA r' := by
    intro r hr r' hr' heq
    rcases hmatch r hr r' hr' heq with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · simp only [fA, hC.pairing _ h1, hC.pairing _ h2]
    · simp only [fA, hC.extended.regular.pairing _ h1, hC.extended.regular.pairing _ h2, h3]
  have hmp : ∀ r ∈ Ioo (-r₀) r₀, ∀ r' ∈ Ioo (-r₀) r₀, φ r = φ r' → fp r = fp r' := by
    intro r hr r' hr' heq
    obtain ⟨p₀, hp₀⟩ := hC.axial.pressure_eq
    rcases hmatch r hr r' hr' heq with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · simp only [fp, hp₀ _ h1, hp₀ _ h2]
    · have ht : s (x + r • b) ∈ I := hF.label.image_eq ▸ mem_image_of_mem s h1
      exact hF.label.pressure _ ht _ ⟨h1, rfl⟩ _ ⟨h2, h3.symm⟩
  obtain ⟨GA, δA, rA, hδA, hrA, hrA₀, hGA, hGAeq⟩ :=
    even_profile fA φ φ' r₀ c hr₀ hb hfA_s hφ_s hφ0 hφd hφ'0 hφ'd hmA
  obtain ⟨Gp, δp, rp, hδp, hrp, hrp₀, hGp, hGpeq⟩ :=
    even_profile fp φ φ' r₀ c hr₀ hb hfp_s hφ_s hφ0 hφd hφ'0 hφ'd hmp
  set δ := min δA δp with hδ_def
  set r₁ := min rA rp with hr₁_def
  have hδ : 0 < δ := lt_min hδA hδp
  have hr₁ : 0 < r₁ := lt_min hrA hrp
  have hr₁₀ : r₁ < r₀ := lt_of_le_of_lt (min_le_left _ _) hrA₀
  -- final level
  obtain ⟨t₂, ht₂, hmeet₂⟩ := leaves_meet_ray hF (b := b) hx hr₁
    (hoffΓ _ hr₁.ne' (by rw [abs_of_pos hr₁]; exact hr₁₀.trans hr₀ε))
  set T := min t₁ t₂ with hT_def
  have hT : T ∈ I := min_mem_of_mem ht₁ ht₂
  have hTJ : ∀ t, t ≤ T → t ≤ t₁ := fun t ht => ht.trans (min_le_left _ _)
  -- the ray point of each leaf below T
  have hray : ∀ y ∈ inside U Γ s T, y ∉ Γ → ∃ r ∈ Ioo 0 r₁, y ∈ U \ Γ ∧
      x + r • b ∈ leaf (U \ Γ) s (s y) ∧ s y ∈ J := by
    intro y hy hyΓ
    obtain ⟨hyd, hys⟩ := mem_diff_of_inside hy hyΓ
    have hsI : s y ∈ I := hF.label.image_eq ▸ mem_image_of_mem s hyd
    obtain ⟨r, hr, hl⟩ := hmeet₂ (s y) hsI (hys.trans (min_le_right _ _))
    exact ⟨r, hr, hyd, hl, hsI, hTJ _ hys⟩
  refine ⟨T, hT, g, GA, Gp, δ, hδ,
    hmono.mono (inter_subset_inter_right _ (Iic_subset_Iic.2 (min_le_left _ _))),
    fun t ht => hsign t ⟨ht.1, hTJ t ht.2⟩, ?_,
    hGA.mono (Ico_subset_Ico_right (min_le_left _ _)),
    hGp.mono (Ico_subset_Ico_right (min_le_right _ _)), ?_⟩
  · intro y hy
    obtain ⟨hyd, hys⟩ := mem_diff_of_inside hy.1 hy.2
    have hJy : s y ∈ J := ⟨hF.label.image_eq ▸ mem_image_of_mem s hyd, hTJ _ hys⟩
    have hyU : y ∈ U := hyd.1
    refine ⟨?_, ?_, hug y hyd⟩
    · show 0 < u y
      rw [hug y hyd]; exact (hJfacts _ hJy).2
    · have hfd : HasFDerivAt u (σ • fderiv ℝ Ψ y) y :=
        ((primitive_differentiableAt hF hC hyU).hasFDerivAt.sub_const Ψ₀).const_mul σ
      rw [hfd.fderiv]
      refine smul_ne_zero hσ0 fun h0 => ?_
      have hgrad := gradient_eq_zero_of_fderiv h0
      rw [hC.extended.regular.speed y hyd] at hgrad
      exact (smul_ne_zero (hJfacts _ hJy).1 (hF.label.regular y hyd)) hgrad
  · intro y hy
    show u y ∈ Ico 0 δ ∧ angularPairing B K y = GA (u y) ∧ p y = Gp (u y)
    by_cases hyΓ : y ∈ Γ
    · obtain ⟨p₀, hp₀⟩ := hC.axial.pressure_eq
      have h0 : (0 : ℝ) ∈ Icc 0 rA := ⟨le_rfl, hrA.le⟩
      have h0' : (0 : ℝ) ∈ Icc 0 rp := ⟨le_rfl, hrp.le⟩
      have huy : u y = 0 := huΓ y hyΓ
      refine ⟨by rw [huy]; exact ⟨le_rfl, hδ⟩, ?_, ?_⟩
      · rw [huy, ← hφ0, ← (hGAeq 0 h0).2]
        simp [fA, hC.pairing y hyΓ, hC.pairing x hx]
      · rw [huy, ← hφ0, ← (hGpeq 0 h0').2]
        simp [fp, hp₀ y hyΓ, hp₀ x hx]
    · obtain ⟨r, hr, hyd, hl, hJy⟩ := hray y hy hyΓ
      have hrA' : r ∈ Icc 0 rA := ⟨hr.1.le, hr.2.le.trans (min_le_left _ _)⟩
      have hrp' : r ∈ Icc 0 rp := ⟨hr.1.le, hr.2.le.trans (min_le_right _ _)⟩
      have hur : u y = φ r := by
        show u y = u (x + r • b)
        rw [hug y hyd, hug _ hl.1, hl.2]
      have hrε : r ∈ Ioo 0 ε := ⟨hr.1, hr.2.trans (hr₁₀.trans hr₀ε)⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [hur]
        exact (hupos r hr.1.ne' (by rw [abs_of_pos hr.1]; exact hrε.2)).le
      · rw [hur]
        exact lt_min (hGAeq r hrA').1 (hGpeq r hrp').1
      · rw [hur, ← (hGAeq r hrA').2]
        simp only [fA, hC.extended.regular.pairing _ hyd, hC.extended.regular.pairing _ hl.1,
          hl.2]
      · rw [hur, ← (hGpeq r hrp').2]
        exact hF.label.pressure _ hJy.1 _ ⟨hyd, rfl⟩ _ hl

end Label

/-- Ranks one and two: the signed primitive is a regular increasing label off the core,
with one-sided smooth profiles of A and p. -/
theorem signedLabel :
    ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
      IsAngularFilling U Γ B p s I →
        ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) (F₀ A₀ Ψ₀ : ℝ),
          HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀ →
            ∀ (d : ℕ) (σ : ℝ), HasPrimitiveSignature Γ K Ψ d σ → d ≠ 0 →
              HasSignedLabel U Γ B p s I K Ψ a Ψ₀ σ :=
  fun _ _ _ _ _ _ hF _ _ _ _ _ _ _ _ hC _ _ hS hd => signedLabel_of hF hC hS hd

end PrimitiveRank

end QS
