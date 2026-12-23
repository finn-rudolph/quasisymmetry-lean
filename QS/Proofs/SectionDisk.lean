module

public import QS.Proofs.OpenLineVariation
public import QS.Lib.RadialDisk
import QS.Lib.PuncturedSection
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Algebra.Field.Periodic

/-! # A disk in a section (step C6.3)

Let the level `g = 0` be transverse to the field, and let `C` be a circle
that is open in its cut with the flux surface `S_b`. Then a part of the
cut of the level with `D_b = Γ ∪ {s ≤ b}` is a closed disk, open in this
cut. The label divided by `b`, extended by zero on the axis, serves as the
radius. A field `W` tangent to the level with `W(s) = b` carries the circle
to all smaller radii. The level meets the axis in finitely many points,
and near each of them it is a surface, with connected punctured
neighbourhoods. So the circles shrink to one point of the axis and fill a
disk around it.
-/

namespace QS.Analytic

open Set Filter Topology SmoothFlow OpenLine
open scoped ContDiff

variable {U Γ C : Set E3} {B W : E3 → E3} {p s g : E3 → ℝ} {b : ℝ} {x : E3}

private theorem finite_axis (h : IsMagneticAxis U Γ B)
    (hg : AnalyticOnNhd ℝ g U)
    (ht : ∀ z ∈ U, g z = 0 → fderiv ℝ g z (B z) ≠ 0) :
    (leaf Γ g 0).Finite := by
  obtain ⟨sub,γ,L,hγ,rfl,hB⟩ := h
  have hd (t) : HasDerivAt (g ∘ γ) (fderiv ℝ g (γ t) (B (γ t))) t := by
    rw [← hB]
    exact (hg _ (sub ⟨t,rfl⟩)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (hγ.contDiff.differentiable_one t).hasDerivAt
  let A := Icc 0 (0+L) ∩ (g ∘ γ) ⁻¹' ({0} : Set ℝ)
  have hc : Continuous (g ∘ γ) := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hk : IsCompact A := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  have hf : A.Finite := by
    apply hk.finite
    rw [isDiscrete_iff_nhdsNE]
    intro t ht'
    rw [inf_principal_eq_bot]
    filter_upwards [(hd t).eventually_ne (c := 0) (ht _ (sub ⟨t,rfl⟩) ht'.2)] with u hu
    exact fun h => hu h.2
  apply (hf.image γ).subset
  rintro z ⟨hz,hg'⟩
  rw [← hγ.periodic.image_Icc hγ.period_pos 0] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  exact ⟨t,⟨ht,hg'⟩,rfl⟩

private noncomputable def radius (Γ : Set E3) (s : E3 → ℝ) (b : ℝ) (x : E3) : ℝ :=
  Γᶜ.indicator s x / b

private theorem radius_eq (hx : x ∉ Γ) : radius Γ s b x = s x / b :=
  congrArg (· / b) (indicator_of_mem (mem_compl hx) s)

/-- The normalized radius is continuous on the solid, also at the axis. -/
private theorem radius_cont (h : IsNestedEquilibrium U Γ B p s) (b : ℝ) (hx : x ∈ U) :
    ContinuousAt (radius Γ s b) x :=
  (continuousAt_extend h hx).div_const b

private theorem radius_regular (h : IsNestedEquilibrium U Γ B p s) (b : ℝ)
    (hx : x ∈ U \ Γ) :
    HasFDerivAt (radius Γ s b) (b⁻¹ • fderiv ℝ s x) x := by
  have hd := (h.label.smooth.contDiffAt ((Analytic.isOpen_regular h).mem_nhds hx)).differentiableAt (by simp)
  apply (hd.hasFDerivAt.const_smul b⁻¹).congr_of_eventuallyEq
  filter_upwards [(Analytic.isOpen_regular h).mem_nhds hx] with y hy
  rw [radius_eq hy.2, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem compact_shell (h : IsNestedEquilibrium U Γ B p s) (hb : b ∈ s '' (U \ Γ))
    (hb' : 0 < b) (a : ℝ) (ha : a ∈ Ioc (0 : ℝ) 1) :
    IsCompact {z | z ∈ U \ Γ ∧ a ≤ radius Γ s b z ∧ radius Γ s b z ≤ 1} := by
  have hk := (h.label.enclosed b hb).1
  have hc : ContinuousOn (radius Γ s b) (inside U Γ s b) :=
    fun z hz => (radius_cont h b (inside_subset h b hz)).continuousWithinAt
  have hh : IsCompact (inside U Γ s b ∩ (radius Γ s b) ⁻¹' Ici a) :=
    hk.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hk.isClosed isClosed_Ici)
      inter_subset_left
  convert hh using 1
  ext z
  constructor
  · rintro ⟨hz,h1,h2⟩
    rw [radius_eq hz.2, div_le_one hb'] at h2
    exact ⟨Or.inr ⟨hz,h2⟩,h1⟩
  rintro ⟨hz,h1⟩
  change a ≤ radius Γ s b z at h1
  rcases hz with hz|⟨hz,h2⟩
  · rw [radius,indicator_of_notMem (notMem_compl_iff.mpr hz),zero_div] at h1
    exact False.elim (ha.1.not_ge h1)
  exact ⟨hz,h1,by rwa [radius_eq hz.2,div_le_one hb']⟩

private theorem at_axis (h : IsNestedEquilibrium U Γ B p s)
    (hb' : 0 < b)
    (hx : x ∈ leaf (inside U Γ s b) g 0) (hr : radius Γ s b x = 0) :
    x ∈ Γ := by
  rcases hx.1 with hax|⟨hy,-⟩
  · exact hax
  rw [radius_eq hy.2] at hr
  exact False.elim ((div_pos (h.label.pos _ hy) hb').ne' hr)

/-- Step C6.3. The disk in the section `g = 0` of `D_b` bounded by a circle
on the flux surface `S_b`, given a radial field `W` tangent to the section. -/
public theorem section_disk (h : IsNestedEquilibrium U Γ B p s)
    (hb : b ∈ s '' (U \ Γ)) (hg : AnalyticOnNhd ℝ g U)
    (ht : ∀ z ∈ U, g z = 0 → fderiv ℝ g z (B z) ≠ 0)
    (hw : ContDiffOn ℝ ∞ W (U \ Γ))
    (hs : ∀ z ∈ U \ Γ, fderiv ℝ s z (W z) = b)
    (hc : ∀ z ∈ U \ Γ, fderiv ℝ g z (W z) = 0)
    (e : Circle ≃ₜ C) (hC : C ⊆ leaf (leaf (U \ Γ) s b) g 0)
    (hn : ∀ z ∈ C, C ∈ 𝓝[leaf (leaf (U \ Γ) s b) g 0] z) :
    ∃ D ⊆ leaf (inside U Γ s b) g 0, Nonempty (Metric.closedBall (0 : ℂ) 1 ≃ₜ D) ∧
      ∀ z ∈ D, D ∈ 𝓝[leaf (inside U Γ s b) g 0] z := by
  have hb' : 0 < b := by
    obtain ⟨z,hz,rfl⟩ := hb
    exact h.label.pos z hz
  have R : Radial (U \ Γ) W (radius Γ s b) g := by
    refine ⟨Analytic.isOpen_regular h,hw,fun z hz => (radius_regular h b hz).differentiableAt,
      fun z hz => (hg z hz.1).differentiableAt,fun z hz => ?_,hc,compact_shell h hb hb'⟩
    rw [(radius_regular h b hz).fderiv,smul_apply,hs z hz,smul_eq_mul,inv_mul_cancel₀ hb'.ne']
  have ht' : {z | z ∈ U \ Γ ∧ g z = 0 ∧ radius Γ s b z = 1} =
      leaf (leaf (U \ Γ) s b) g 0 := by
    ext z
    constructor
    · rintro ⟨hz,hg',hr⟩
      rw [radius_eq hz.2,div_eq_iff hb'.ne',one_mul] at hr
      exact ⟨⟨hz,hr⟩,hg'⟩
    rintro ⟨⟨hz,hz'⟩,hg'⟩
    exact ⟨hz,hg',by rw [radius_eq hz.2,hz',div_self hb'.ne']⟩
  refine R.disk ?_ ?_ ?_ ?_ ?_ e (ht' ▸ hC) (ht' ▸ hn)
  · have hk := (h.label.enclosed b hb).1
    exact hk.of_isClosed_subset
      ((hg.continuousOn.mono (inside_subset h b)).preimage_isClosed_of_isClosed hk.isClosed
        (isClosed_singleton (X := ℝ) (x := 0))) (fun _ hx => hx.1)
  · exact fun z hz => (radius_cont h b (inside_subset h _ hz.1)).continuousWithinAt
  · exact (finite_axis h.axis hg ht).isDiscrete.mono fun z hz =>
      ⟨at_axis h hb' hz.1 hz.2,hz.1.2⟩
  · intro z hz hr
    have hzΓ := at_axis h hb' hz hr
    apply PuncturedSection.regular (g := g) (by simp [E3]) hz _ (hg _ (h.axis.1 hzΓ))
    · intro he
      exact ht z (h.axis.1 hzΓ) hz.2 (by rw [he,zero_apply])
    filter_upwards [mem_interior_iff_mem_nhds.mp ((h.label.enclosed b hb).2 hzΓ)] with y hy
    exact ⟨fun h => h.2,fun h => ⟨hy,h⟩⟩
  · intro z hz
    rw [radius_eq hz.2]
    constructor
    · rintro ⟨hz',hg'⟩
      exact ⟨hg',div_pos (h.label.pos _ hz) hb',(div_le_one hb').mpr
        (hz'.resolve_left hz.2).2⟩
    rintro ⟨hg',_,hs'⟩
    exact ⟨Or.inr ⟨hz,(div_le_one hb').mp hs'⟩,hg'⟩

end QS.Analytic
