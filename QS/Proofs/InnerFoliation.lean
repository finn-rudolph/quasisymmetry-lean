module

public import QS.Proofs.InnerSolid
import QS.Proofs.InnerAxis
import QS.Proofs.InnerSequence
import QS.Proofs.OpenLineFlow
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # A quasisymmetric filling around the innermost line (step C5.5)

In the tube `U'` around the line `G`, with the label `w = |c_l|²`: the sets
`G ∪ {w ≤ t}` are compact neighbourhoods of `G` and shrink to `G`, so `w`
is a flux label. Each level of `w` is a regular leaf of the invariant `w`,
so the field is quasisymmetric on it with the label `w` (step C1.7). Hence
`(U', G, B, p, w)` is a quasisymmetric filling.
-/

public section

namespace QS.Inner

open Set Filter Topology Metric Analytic
open scoped ContDiff

variable {U Γ G : Set E3} {B : E3 → E3} {p s m T w : E3 → ℝ}
    {I : Set ℝ} {c : ℤ → E3 → ℂ} {E : ℝ × ℂ → E3} {L ε t : ℝ}

namespace Tube

variable (h : Tube U G w E L ε)
include h

/-- The part of the tube inside the level `t` is the sublevel `{w ≤ t}`. -/
theorem sublevel (ht : 0 ≤ t) :
    inside (E '' cylinder ε) G w t = (E '' cylinder ε) ∩ w ⁻¹' Iic t := by
  ext x
  constructor
  · rintro (hx | ⟨hx,hw⟩)
    · exact ⟨h.sub hx, (h.zero hx).trans_le ht⟩
    exact ⟨hx.1,hw⟩
  · rintro ⟨hx,hw⟩
    by_cases hg : x ∈ G
    · exact .inl hg
    exact .inr ⟨⟨hx,hg⟩,hw⟩

/-- The sublevels are compact neighbourhoods of the line. -/
theorem enclosed (hw : AnalyticOnNhd ℝ w U) (ht : 0 < t) (hlt : t < ε ^ 2) :
    IsCompact (inside (E '' cylinder ε) G w t) ∧
    G ⊆ interior (inside (E '' cylinder ε) G w t) := by
  rw [h.sublevel ht.le]
  constructor
  · let K := Icc 0 L ×ˢ closedBall (0 : ℂ) (Real.sqrt t)
    have mem (z : ℝ × ℂ) : z.2 ∈ closedBall (0 : ℂ) (Real.sqrt t) ↔ ‖z.2‖ ^ 2 ≤ t := by
      rw [mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) ht.le]
    have sub : K ⊆ cylinder ε := by
      intro z hz
      have hh := hz.2
      rw [mem_closedBall, dist_zero_right] at hh
      exact hh.trans_lt ((Real.sqrt_lt ht.le h.pos.le).mpr hlt)
    have he : (E '' cylinder ε) ∩ w ⁻¹' Iic t = E '' K := by
      ext x
      constructor
      · rintro ⟨⟨z,hz,rfl⟩,hwz⟩
        obtain ⟨r,hL,he⟩ := h.reduce z hz
        exact ⟨(r,z.2),⟨hL,(mem z).mpr ((h.radius z hz).symm.trans_le hwz)⟩,he⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨⟨z,sub hz,rfl⟩,(h.radius z (sub hz)).trans_le ((mem z).mp hz.2)⟩
    rw [he]
    exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
      (h.an.continuousOn.mono sub)
  · have hc := hw.continuousOn.mono (image_subset_iff.mpr h.mem)
    have ho := hc.isOpen_inter_preimage (h.open_image (open_cylinder _) Subset.rfl)
      (isOpen_Iio (a := t))
    exact fun x hx => interior_maximal (inter_subset_inter_right _
      (preimage_mono Iio_subset_Iic_self)) ho ⟨h.sub hx,(h.zero hx).trans_lt ht⟩

/-- The sublevels shrink to the line. -/
theorem shrinking (hw : AnalyticOnNhd ℝ w U) (W : Set E3) (ho : IsOpen W) (hg : G ⊆ W) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ E '' cylinder ε \ G, w x < a → x ∈ W := by
  have hp := pow_pos h.pos 2
  have hk := (h.enclosed hw (half_pos hp) (half_lt_self hp)).1
  rw [h.sublevel (half_pos hp).le] at hk
  have hc := (hk.inter_right ho.isClosed_compl).image_of_continuousOn
    (hw.continuousOn.mono fun _ hx => image_subset_iff.mpr h.mem hx.1.1)
  have hn : (0 : ℝ) ∉ w '' (((E '' cylinder ε) ∩ w ⁻¹' Iic (ε ^ 2 / 2)) ∩ Wᶜ) := by
    rintro ⟨x,hx,he⟩
    exact (h.bounds ⟨hx.1.1, fun hG => hx.2 (hg hG)⟩).1.ne' he
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp (hc.isClosed.isOpen_compl.mem_nhds hn)
  refine ⟨min δ (ε ^ 2 / 2),lt_min hδ (half_pos hp),fun x hx hl => ?_⟩
  obtain ⟨hδ',hε⟩ := lt_min_iff.mp hl
  by_contra hn
  have hb : w x ∈ ball (0 : ℝ) δ := by
    rwa [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (h.bounds hx).1]
  exact he hb ⟨x,⟨⟨hx.1,hε.le⟩,hn⟩,rfl⟩

/-- `w` is a flux label on the tube. -/
theorem label (hw : AnalyticOnNhd ℝ w U)
    (ht : ∀ x ∈ U, inner ℝ (B x) (gradient w x) = 0) :
    IsFluxLabel (E '' cylinder ε) G B w := by
  have hu : E '' cylinder ε ⊆ U := image_subset_iff.mpr h.mem
  refine ⟨fun x hx => (hw _ (hu hx.1)).contDiffAt.contDiffWithinAt,
    fun _ hx => (h.bounds hx).1,⟨ε^2,fun _ hx => (h.bounds hx).2.le⟩,
    fun _ hx => h.regular hw hx, fun _ hx => ht _ (hu hx.1), ?_, ?_, ?_, ?_, h.shrinking hw⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (h.surface (h.bounds hx).1 (h.bounds hx).2).1
  · rintro _ ⟨x,hx,rfl⟩
    exact (h.surface (h.bounds hx).1 (h.bounds hx).2).2
  · rintro _ ⟨x,hx,rfl⟩
    exact h.enclosed hw (h.bounds hx).1 (h.bounds hx).2
  · intro a ha
    have hp := lt_min (pow_pos h.pos 2) ha
    obtain ⟨hl,hr⟩ := lt_min_iff.mp (half_lt_self hp)
    obtain ⟨x,hx,he⟩ := (h.surface (half_pos hp) hl).2.nonempty
    exact ⟨x,hx,he.trans_lt hr⟩

/-- The tube with the label `w` is a quasisymmetric filling. -/
theorem filling (d : ClosedData U Γ B p s I T c) (hw : Inv U Γ s I w)
    (hG : IsMagneticAxis U G B) :
    IsQuasisymmetricFilling (E '' cylinder ε) G B p w := by
  have hu : E '' cylinder ε ⊆ U := image_subset_iff.mpr h.mem
  have ho := h.open_image (open_cylinder _) Subset.rfl
  have hM := d.eq.equilibrium
  have hf := h.label hw.1 (d.tangent w hw)
  refine ⟨h.solid, ⟨ho, hM.field_smooth.mono hu, hM.pressure_smooth.mono hu,
    fun _ hx => hM.solenoidal _ (hu hx), fun _ hx => hM.balance _ (hu hx)⟩,
    fun _ hx => d.eq.nonzero _ (hu hx), ⟨h.sub,hG.2⟩, hf, fun t ht => ?_⟩
  exact regular_qs d hw ⟨hf.compact t ht, hf.connected t ht,
    _, t, ho.sdiff (Analytic.isCompact_axis hG).isClosed, sdiff_subset.trans hu, hf.regular, rfl⟩

end Tube

/-- Step C5.5. If some invariant is not constant, there is a quasisymmetric
filling of an open solid torus inside the solid, with the same field and
pressure. -/
theorem exists_filling (d : ClosedData U Γ B p s I T c) (hm : Inv U Γ s I m)
    (hne : ∃ x ∈ U, ∃ y ∈ U, m x ≠ m y) :
    ∃ V G w, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ IsQuasisymmetricFilling V G B p w := by
  obtain ⟨G,D,g⟩ := innermost d hm hne
  obtain ⟨hG,u,v,b,q,ht⟩ := core_axis d hm g
  obtain ⟨E,L,ε,h⟩ := tube d hG q ht
  exact ⟨_,G,_,h.open_image (open_cylinder _) Subset.rfl,g.conn.nonempty.mono h.sub,
    image_subset_iff.mpr h.mem,h.filling d q.radius hG⟩

end QS.Inner
