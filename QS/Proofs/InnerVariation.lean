module

public import QS.Statements.InnerVariation
import QS.Proofs.AxialStrengthLeaves
import QS.Proofs.AxialStrengthAxis
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex

/-! With leafwise pressure, the strength varies on every sufficiently small level of a flux label
around a magnetic axis.

See `statements/InnerVariation.md`. Only the axis, the fields `smooth` (for continuity),
`enclosed`, `small` and `shrinking` of `IsFluxLabel`, and the equilibrium enter. Not used: the
fields `pos`, `bounded`, `regular`, `tangent`, `compact` and `connected` of `IsFluxLabel`,
solenoidality, and the injectivity of the axis curve. Leafwise pressure enters only on levels
with small labels.

* `frontier_inside_subset`: the frontier of `inside t` lies in the level `S_t`.
* `exists_leaf_on_segment`: a segment from an axis point to a point outside `inside t` meets
  `S_t`.
* `exists_cone_sign`: on a small open cone around a direction where `df_x > 0`, `f - f x` has
  opposite strict signs at `x + h` and `x - h`.
* `fderiv_eq_zero_of_frequently_leafwise` (two rays on a cone): a function constant on levels
  with arbitrarily small labels has zero differential at every axis point where it is
  differentiable. Unlike `Axial.fderiv_eq_zero_of_leafwise`, it does not assume the function
  constant on `Γ`; the cone and the density of `Γᶜ` (a C¹ curve in ℝ³) replace a transverse
  ray.
* `InnerVariation.proof`: if arbitrarily small levels were isodynamic, then `dp = 0` and
  `d|B|² = 0` on `Γ`, so `DB B = 0` there by force balance (`Axial.gradient_strengthSq_eq`),
  and the closed axis would be straight everywhere, against `Axial.exists_curved_on_axis`. -/

public section

namespace QS

namespace InnerVar

open Set Filter Topology Asymptotics

variable {U Γ : Set E3} {B : E3 → E3} {s : E3 → ℝ}

/-- The axis is closed: the range of a continuous periodic curve is compact. -/
theorem isClosed_core (hax : IsMagneticAxis U Γ B) : IsClosed Γ := by
  obtain ⟨-, γ, L, hγ, hrange, -⟩ := hax
  rw [← hrange]
  exact (hγ.periodic.compact_of_continuous hγ.period_pos.ne' hγ.contDiff.continuous).isClosed

/-- The regular region `U \ Γ` is open. -/
theorem isOpen_regular (hU : IsOpen U) (hax : IsMagneticAxis U Γ B) : IsOpen (U \ Γ) :=
  hU.sdiff (isClosed_core hax)

/-- The axis has dense complement: it is the range of a C¹ curve in three dimensions. -/
theorem dense_compl_core (hax : IsMagneticAxis U Γ B) : Dense Γᶜ := by
  obtain ⟨-, γ, L, hγ, hrange, -⟩ := hax
  rw [← hrange]
  refine (hγ.contDiff.differentiable one_ne_zero).dense_compl_range_of_finrank_lt_finrank ?_
  rw [Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin]
  norm_num

/-- The frontier of the solid `inside t` enclosed by an attained level lies in that level. -/
theorem frontier_inside_subset (hU : IsOpen U) (hax : IsMagneticAxis U Γ B)
    (hs : IsFluxLabel U Γ B s) {t : ℝ} (ht : t ∈ s '' (U \ Γ)) :
    frontier (inside U Γ s t) ⊆ leaf (U \ Γ) s t := by
  intro y hy
  have hclosed : IsClosed (inside U Γ s t) := (hs.enclosed t ht).1.isClosed
  have hyin : y ∈ inside U Γ s t := by
    have := frontier_subset_closure hy
    rwa [hclosed.closure_eq] at this
  have hynint : y ∉ interior (inside U Γ s t) := hy.2
  rcases hyin with hyΓ | hyV
  · exact absurd ((hs.enclosed t ht).2 hyΓ) hynint
  · refine ⟨hyV.1, ?_⟩
    by_contra hne
    have hlt : s y < t := lt_of_le_of_ne hyV.2 hne
    apply hynint
    have hopen : IsOpen ((U \ Γ) ∩ s ⁻¹' Iio t) :=
      hs.smooth.continuousOn.isOpen_inter_preimage (isOpen_regular hU hax) isOpen_Iio
    exact interior_maximal (fun z hz => Or.inr ⟨hz.1, le_of_lt hz.2⟩) hopen ⟨hyV.1, hlt⟩

/-- The segment `r ↦ x + r h`, `r ∈ [0, 1]`, from an axis point to a point outside `inside t`
meets the level at `t` at some `r ∈ (0, 1]`. -/
theorem exists_leaf_on_segment (hU : IsOpen U) (hax : IsMagneticAxis U Γ B)
    (hs : IsFluxLabel U Γ B s) {t : ℝ} (ht : t ∈ s '' (U \ Γ)) {x h : E3} (hx : x ∈ Γ)
    (hout : x + h ∉ inside U Γ s t) : ∃ r ∈ Ioc (0 : ℝ) 1, x + r • h ∈ leaf (U \ Γ) s t := by
  have hC : IsPreconnected ((fun r : ℝ => x + r • h) '' Icc 0 1) :=
    isPreconnected_Icc.image _ (by fun_prop)
  have hxi : x ∈ interior (inside U Γ s t) := (hs.enclosed t ht).2 hx
  obtain ⟨z, ⟨r, hr, rfl⟩, hz⟩ := Axial.IsPreconnected.inter_frontier_nonempty' hC
    ⟨0, left_mem_Icc.2 zero_le_one, by simp⟩ hxi ⟨1, right_mem_Icc.2 zero_le_one, by simp⟩ hout
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, hr.2⟩, frontier_inside_subset hU hax hs ht hz⟩
  rintro rfl
  exact hz.2 (by simpa using hxi)

/-- A nonzero functional is positive at some unit vector. -/
theorem exists_unit_pos {L : E3 →L[ℝ] ℝ} (hL : L ≠ 0) : ∃ u : E3, ‖u‖ = 1 ∧ 0 < L u := by
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hL
  rw [zero_apply] at hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hnorm : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · refine ⟨-(‖w‖⁻¹ • w), by rw [norm_neg, hnorm], ?_⟩
    rw [map_neg, map_smul, smul_eq_mul]
    have := mul_pos (inv_pos.2 hn) (neg_pos.2 hneg)
    rwa [mul_neg] at this
  · exact ⟨‖w‖⁻¹ • w, hnorm, by rw [map_smul, smul_eq_mul]; exact mul_pos (inv_pos.2 hn) hpos⟩

/-- Signs on a cone: if `a > 0`, there is `δ > 0` such that `f (x - h) < f x < f (x + h)` whenever
`‖h‖ < δ` and `(a / 2) ‖h‖ < df_x h`. -/
theorem exists_cone_sign {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) {a : ℝ}
    (ha : 0 < a) :
    ∃ δ > 0, ∀ h : E3, ‖h‖ < δ → a / 2 * ‖h‖ < fderiv ℝ f x h →
      f x < f (x + h) ∧ f (x - h) < f x := by
  have hlo := hasFDerivAt_iff_isLittleO_nhds_zero.1 hf.hasFDerivAt
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.1 (hlo.def (show (0 : ℝ) < a / 4 by positivity))
  refine ⟨δ, hδ, fun h hh hcone => ?_⟩
  have hpos : 0 < ‖h‖ := by
    refine norm_pos_iff.2 ?_
    rintro rfl
    simp at hcone
  have h1 := hball (y := h) (by rwa [dist_zero_right])
  have h2 := hball (y := -h) (by rwa [dist_zero_right, norm_neg])
  rw [Real.norm_eq_abs] at h1 h2
  rw [norm_neg, map_neg, ← sub_eq_add_neg] at h2
  have hah := mul_pos ha hpos
  obtain ⟨h1l, -⟩ := abs_le.1 h1
  obtain ⟨-, h2r⟩ := abs_le.1 h2
  constructor <;> linarith

/-- Two rays on a cone. A function constant on levels with arbitrarily small labels has zero
differential at each axis point where it is differentiable. -/
theorem fderiv_eq_zero_of_frequently_leafwise (hU : IsOpen U) (hax : IsMagneticAxis U Γ B)
    (hs : IsFluxLabel U Γ B s) {f : E3 → ℝ}
    (hfreq : ∀ ε : ℝ, 0 < ε → ∃ t ∈ s '' (U \ Γ), t < ε ∧
      ∀ y ∈ leaf (U \ Γ) s t, ∀ z ∈ leaf (U \ Γ) s t, f y = f z)
    {x : E3} (hx : x ∈ Γ) (hf : DifferentiableAt ℝ f x) : fderiv ℝ f x = 0 := by
  by_contra hL
  obtain ⟨u, hu1, hu⟩ := exists_unit_pos hL
  obtain ⟨δ, hδ, hsign⟩ := exists_cone_sign hf hu
  set a := fderiv ℝ f x u with ha_def
  -- the open cone `K` at the origin, stable under scaling by `(0, 1]`
  set K : Set E3 := {h | ‖h‖ < δ ∧ a / 2 * ‖h‖ < fderiv ℝ f x h} with hK
  have hKopen : IsOpen K :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (continuous_const.mul continuous_norm) (fderiv ℝ f x).continuous)
  have hKmem : (δ / 2) • u ∈ K := by
    have hn : ‖(δ / 2) • u‖ = δ / 2 := by
      rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg (by positivity)]
    refine ⟨by rw [hn]; linarith, ?_⟩
    rw [hn, map_smul, smul_eq_mul]
    nlinarith
  have hKsmul : ∀ h ∈ K, ∀ r ∈ Ioc (0 : ℝ) 1, r • h ∈ K := by
    rintro h ⟨h1, h2⟩ r ⟨hr0, hr1⟩
    have hn : ‖r • h‖ = r * ‖h‖ := by rw [norm_smul, Real.norm_of_nonneg hr0.le]
    refine ⟨?_, ?_⟩
    · rw [hn]
      calc r * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hr1 (norm_nonneg h)
        _ < δ := by rw [one_mul]; exact h1
    · rw [hn, map_smul, smul_eq_mul]
      calc a / 2 * (r * ‖h‖) = r * (a / 2 * ‖h‖) := by ring
        _ < r * fderiv ℝ f x h := mul_lt_mul_of_pos_left h2 hr0
  -- a point off the axis in each of the cones `x + K` and `x - K`
  have hdense := dense_compl_core hax
  have hOp : IsOpen ((fun z => z - x) ⁻¹' K) :=
    hKopen.preimage (continuous_id.sub continuous_const)
  have hOm : IsOpen ((fun z => x - z) ⁻¹' K) :=
    hKopen.preimage (continuous_const.sub continuous_id)
  obtain ⟨zp, hzpK, hzpΓ⟩ :=
    hdense.inter_open_nonempty _ hOp ⟨x + (δ / 2) • u, by simpa using hKmem⟩
  obtain ⟨zm, hzmK, hzmΓ⟩ :=
    hdense.inter_open_nonempty _ hOm ⟨x - (δ / 2) • u, by simpa using hKmem⟩
  -- both points lie outside `inside t` for every sufficiently small `t`
  have hWopen : IsOpen ({zp, zm} : Set E3)ᶜ := (Set.toFinite _).isClosed.isOpen_compl
  have hΓW : Γ ⊆ ({zp, zm} : Set E3)ᶜ := by
    intro y hy hmem
    rcases hmem with rfl | hmem
    · exact hzpΓ hy
    · rw [mem_singleton_iff] at hmem
      subst hmem
      exact hzmΓ hy
  obtain ⟨ε, hε, hW⟩ := hs.shrinking _ hWopen hΓW
  obtain ⟨t, ht, htε, hconst⟩ := hfreq ε hε
  have hout : ∀ z, z ∉ Γ → z ∈ ({zp, zm} : Set E3) → z ∉ inside U Γ s t := by
    intro z hzΓ hz hin
    rcases hin with hin | hin
    · exact hzΓ hin
    · exact (hW z hin.1 (lt_of_le_of_lt hin.2 htε)) hz
  -- the two segments meet the level `S_t`
  obtain ⟨rp, hrp, hyp⟩ := exists_leaf_on_segment hU hax hs ht hx (h := zp - x)
    (by simpa using hout zp hzpΓ (by simp))
  obtain ⟨rm, hrm, hym⟩ := exists_leaf_on_segment hU hax hs ht hx (h := -(x - zm))
    (by simpa using hout zm hzmΓ (by simp))
  have hKp := hKsmul (zp - x) hzpK rp hrp
  have hKm := hKsmul (x - zm) hzmK rm hrm
  have hp := (hsign _ hKp.1 hKp.2).1
  have hm := (hsign _ hKm.1 hKm.2).2
  have heq := hconst _ hyp _ hym
  rw [smul_neg, ← sub_eq_add_neg] at heq
  linarith

end InnerVar

open InnerVar in
/-- If levels with arbitrarily small labels had constant strength, then `dp = 0` and
`d|B|² = 0` on the axis, so force balance gives `DB B = 0` there and the closed axis would have
no curved point. -/
public theorem InnerVariation.proof : InnerVariation := by
  intro U Γ B p s heq hax hs hp
  by_contra hcon
  have hfreq : ∀ ε : ℝ, 0 < ε → ∃ t ∈ s '' (U \ Γ), t < ε ∧
      HasConstantStrength (leaf (U \ Γ) s t) B := by
    intro ε hε
    obtain ⟨y, hy, hys⟩ := hs.small ε hε
    by_contra hno
    exact hcon ⟨s y, ⟨y, hy, rfl⟩, fun t ht hle hc => hno ⟨t, ht, lt_of_le_of_lt hle hys, hc⟩⟩
  have hdB : ∀ x ∈ Γ, DifferentiableAt ℝ B x := fun x hx =>
    (heq.field_smooth.contDiffAt (heq.isOpen.mem_nhds (hax.1 hx))).differentiableAt (by simp)
  have hdp : ∀ x ∈ Γ, fderiv ℝ p x = 0 := by
    intro x hx
    refine fderiv_eq_zero_of_frequently_leafwise heq.isOpen hax hs (fun ε hε => ?_) hx
      ((heq.pressure_smooth.contDiffAt (heq.isOpen.mem_nhds (hax.1 hx))).differentiableAt
        (by simp))
    obtain ⟨t, ht, htε, -⟩ := hfreq ε hε
    exact ⟨t, ht, htε, hp t ht⟩
  have hdF : ∀ x ∈ Γ, fderiv ℝ (strengthSq B) x = 0 := by
    intro x hx
    refine fderiv_eq_zero_of_frequently_leafwise heq.isOpen hax hs (fun ε hε => ?_) hx
      ((hdB x hx).norm_sq ℝ)
    obtain ⟨t, ht, htε, hc⟩ := hfreq ε hε
    refine ⟨t, ht, htε, fun y hy z hz => ?_⟩
    show ‖B y‖ ^ 2 = ‖B z‖ ^ 2
    rw [hc y hy z hz]
  have hne : ∀ x ∈ Γ, B x ≠ 0 := fun x hx => heq.nonzero x (hax.1 hx)
  obtain ⟨x, hx, hκ⟩ := Axial.exists_curved_on_axis hax hdB hne
  have hg := Axial.gradient_strengthSq_eq (hdB x hx) (heq.balance x (hax.1 hx)) (hdp x hx)
  have hg0 : gradient (strengthSq B) x = 0 := by
    rw [gradient, hdF x hx, map_zero]
  rw [hg0] at hg
  have hDB : fderiv ℝ B x (B x) = (0 : ℝ) • B x := by
    rw [zero_smul]
    have := hg.symm
    rwa [smul_eq_zero, or_iff_right two_ne_zero] at this
  rw [Axial.fieldCurvature_eq_zero_of_parallel (hdB x hx) (hne x hx) hDB, norm_zero] at hκ
  exact lt_irrefl _ hκ

end QS
