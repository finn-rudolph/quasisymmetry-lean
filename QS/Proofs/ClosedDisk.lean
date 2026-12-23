module

public import QS.Proofs.SectionDisk
import QS.Proofs.InnerVariation
import QS.Lib.FlowBarrier
import QS.Lib.DiskFlow

/-! # A field without zero on a disk (steps C6.2 and C6.4)

Let `Z` be an analytic field without zero on the solid, tangent to the
level `g = 0`, whose product with `∇s` is one number on the flux surface
`S_b`. After a change of sign `Z` does not point out of
`D_b = Γ ∪ {s ≤ b}` (step C2.4). If a part of `{g = 0} ∩ D_b` is a closed
disk that is open in it, the flow of `Z` maps the disk to itself for short
times and has fixed points by Brouwer's theorem. These accumulate at a zero
of `Z`, a contradiction. The disk is found in step C6.3.
-/

namespace QS.Analytic

open Set Filter Topology SmoothFlow OpenLine
open scoped ContDiff

variable {U Γ C : Set E3} {B W Z : E3 → E3} {p s g : E3 → ℝ} {a b : ℝ}

private theorem solid_trap (h : IsNestedEquilibrium U Γ B p s) (hb : b ∈ s '' (U \ Γ))
    (hw : AnalyticOnNhd ℝ W U)
    (hs : ∀ z ∈ leaf (U \ Γ) s b, fderiv ℝ s z (W z) ≤ 0) :
    Traps W U (inside U Γ s b) := by
  refine traps_of_barrier (fun z hz => (hw _ hz).contDiffAt)
    (h.label.enclosed b hb).1.isClosed (inside_subset h b) ?_
  intro z hz
  have hz' := InnerVar.frontier_inside_subset h.equilibrium.isOpen h.axis h.label hb hz
  have ha (x) (hx : x ∈ U \ Γ) := h.label.smooth.contDiffAt ((Analytic.isOpen_regular h).mem_nhds hx)
  have he (x) (hx : x ∈ U \ Γ) :
      fderiv ℝ (fun y => s y - b) x = fderiv ℝ s x :=
    ((ha x hx).differentiableAt (by simp)).hasFDerivAt.sub_const b |>.fderiv
  refine ⟨fun y => s y - b, ((ha _ hz'.1).sub contDiffAt_const).of_le (by simp), ?_, ?_⟩
  · rw [he _ hz'.1]
    intro hn
    exact h.label.regular z hz'.1 (by rw [gradient,hn,map_zero])
  filter_upwards [(Analytic.isOpen_regular h).mem_nhds hz'.1] with x hx
  refine ⟨⟨fun hi => sub_nonpos.mpr (hi.resolve_left hx.2).2,
    fun hi => Or.inr ⟨hx,sub_nonpos.mp hi⟩⟩,fun h0 => ?_⟩
  rw [he _ hx]
  exact hs x ⟨hx,sub_eq_zero.mp h0⟩

private theorem disk_contradiction (h : IsNestedEquilibrium U Γ B p s)
    (hb : b ∈ s '' (U \ Γ)) (hg : AnalyticOnNhd ℝ g U)
    {D : Set E3} (sub : D ⊆ leaf (inside U Γ s b) g 0)
    (disk : Metric.closedBall (0 : ℂ) 1 ≃ₜ D)
    (ho : ∀ z ∈ D, D ∈ 𝓝[leaf (inside U Γ s b) g 0] z)
    (hz : AnalyticOnNhd ℝ Z U) (hne : ∀ z ∈ U, Z z ≠ 0)
    (hc : ∀ z ∈ U, fderiv ℝ g z (Z z) = 0)
    (hs : ∀ z ∈ leaf (U \ Γ) s b, fderiv ℝ s z (Z z) ≤ 0) : False := by
  have hu : D ⊆ U := fun _ hy => inside_subset h b (sub hy).1
  apply (not_exists.mpr fun x => not_and.mpr fun hx => hne x (hu hx))
  apply exists_zero_on_disk (solid_trap h hb hz hs) h.equilibrium.isOpen
    (hz.contDiffOn h.equilibrium.isOpen.uniqueDiffOn) hu disk
  intro z hd
  obtain ⟨V,hV,hV'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (ho z hd)
  refine ⟨g,fun _ => 0,?_⟩
  filter_upwards [h.equilibrium.isOpen.mem_nhds (hu hd),hV] with y hy hyv
  refine ⟨(hg _ hy).differentiableAt,hc y hy,differentiableAt_const _,by simp,?_⟩
  exact ⟨fun h => ⟨(sub h).1,(sub h).2,le_rfl⟩,fun hh => hV' ⟨hyv,hh.1,hh.2.1⟩⟩

/-- Steps C6.2 to C6.4. There are no analytic field `Z` without zero and
level `g = 0` transverse to `B` such that `Z` is tangent to the level,
`Z · ∇s` is constant on the flux surface `S_b`, and the level cuts `S_b` in
a circle that is open in the cut. -/
public theorem no_section (h : IsNestedEquilibrium U Γ B p s)
    (hb : b ∈ s '' (U \ Γ)) (hg : AnalyticOnNhd ℝ g U)
    (ht : ∀ z ∈ U, g z = 0 → fderiv ℝ g z (B z) ≠ 0)
    (hw : ContDiffOn ℝ ∞ W (U \ Γ))
    (hs : ∀ z ∈ U \ Γ, fderiv ℝ s z (W z) = b)
    (hc : ∀ z ∈ U \ Γ, fderiv ℝ g z (W z) = 0)
    (e : Circle ≃ₜ C) (hC : C ⊆ leaf (leaf (U \ Γ) s b) g 0)
    (hn : ∀ z ∈ C, C ∈ 𝓝[leaf (leaf (U \ Γ) s b) g 0] z)
    (hz : AnalyticOnNhd ℝ Z U) (hne : ∀ z ∈ U, Z z ≠ 0)
    (hzc : ∀ z ∈ U, fderiv ℝ g z (Z z) = 0)
    (hzs : ∀ z ∈ leaf (U \ Γ) s b, fderiv ℝ s z (Z z) = a) : False := by
  obtain ⟨D,hD,⟨d⟩,ho⟩ := section_disk h hb hg ht hw hs hc e hC hn
  rcases le_total a 0 with ha|ha
  · exact disk_contradiction h hb hg hD d ho hz hne hzc fun z h => (hzs z h).le.trans ha
  apply disk_contradiction h hb hg hD d ho (Z := -Z) (fun z hy => (hz z hy).neg)
    (fun z hy => neg_ne_zero.mpr (hne z hy))
  · intro z hy
    rw [Pi.neg_apply,map_neg,hzc z hy,neg_zero]
  · intro z hy
    rw [Pi.neg_apply,map_neg,hzs z hy]
    exact neg_nonpos.mpr ha

end QS.Analytic
