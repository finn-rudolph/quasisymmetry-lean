module

public import QS.Proofs.CoreZeroKernel
public import QS.Proofs.CoreZeroControl
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.AngularDefectFlow
import QS.Lib.ParametricIntegral
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.Thickening

/-! Smoothness of the averaging coefficients in the base point, the independent spatial variable,
and rescaled time. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology CoreVariation Metric
open scoped ContDiff

noncomputable section

abbrev Args := E3 × E3 × ℝ

def domain (W : Set E3) : Set Args := W ×ˢ (W ×ˢ univ)
def extend {F : Type} (f : E3 → E3 → ℝ → F) (p : Args) := f p.1 p.2.1 p.2.2

variable {b : Background} {W : Set E3} {x : E3}

theorem domain_open (op : IsOpen W) : IsOpen (domain W) :=
  op.prod (op.prod isOpen_univ)

theorem path_mem (hx : x ∈ b.region) (t : ℝ) : b.path x t ∈ b.region := by
  refine ⟨b.core.extended.action.mem hx.1 _, ?_⟩
  change 0 < angularPairing b.B b.K (b.path x t)
  have pos : 0 < angularPairing b.B b.K x := hx.2
  by_cases hc : x ∈ b.Γ
  · have ht : b.path x t ∈ b.Γ := b.core.orbit x hc ▸ mem_range_self (t * period)
    rw [b.core.pairing _ ht]
    exact b.core.pairing_pos
  · have hr := b.core.extended.regular
    have hm : x ∈ b.U \ b.Γ := ⟨hx.1, hc⟩
    rw [path, hr.pairing _ (hr.action.mem hm _), hr.label_invariant _ hm,
      ← hr.pairing _ hm]
    exact pos

theorem smooth_path (b : Background) :
    ContDiffOn ℝ ∞ (Function.uncurry b.path) (b.U ×ˢ univ) := by
  have hc : ContDiff ℝ ∞ (fun p : E3 × ℝ => (p.2 * period, p.1)) :=
    (contDiff_snd.mul contDiff_const).prodMk contDiff_fst
  exact b.core.extended.action.smooth.comp hc.contDiffOn fun _ hp => ⟨trivial, hp.1⟩

theorem Ready.smooth_path (hw : b.Ready W) :
    ContDiffOn ℝ ∞ (fun p : Args => b.path p.2.1 p.2.2) (domain W) :=
  (b.smooth_path.comp contDiffOn_snd fun _ hp => ⟨(hw.within hp.2.1).1, trivial⟩)

theorem Ready.smooth_test (hw : b.Ready W) :
    ContDiffOn ℝ ∞ (extend b.testVec) (domain W) := by
  have he : ContDiffOn ℝ ∞ (fun p : Args => fitAxis b.K p.1) (domain W) :=
    hw.axis.comp contDiffOn_fst fun _ hp => hp.1
  have hk : ContDiffOn ℝ ∞ (fun p : Args => b.K p.2.1) (domain W) :=
    hw.setting.generator_smooth.comp (contDiff_fst.comp contDiff_snd).contDiffOn
      fun _ hp => hw.within hp.2.1
  have ht : ContDiffOn ℝ ∞ (fun p : Args => p.2.2 * period) (domain W) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn.mul contDiffOn_const
  unfold extend testVec
  simp only [rotatePoint, rotateVector, sub_zero, zero_add]
  exact ((ht.cos.smul hk).add (ht.sin.smul (contDiffOn_cross he hk))).add
    (((contDiffOn_const.sub ht.cos).mul (hk.inner ℝ he)).smul he)

theorem Ready.smooth_weight (hw : b.Ready W) :
    ContDiffOn ℝ ∞ (extend b.weight) (domain W) :=
  hw.smooth_test.inner ℝ (hw.setting.generator_smooth.comp hw.smooth_path fun _ hp =>
    path_mem (hw.within hp.2.1) _)

theorem comp_time : ContDiff ℝ ∞ (fun p : Args × ℝ => (p.1.1, p.1.2.1, p.2 * p.1.2.2)) := by
  have x : ContDiff ℝ ∞ (fun p : Args × ℝ => p.1.1) := contDiff_fst.comp contDiff_fst
  have y : ContDiff ℝ ∞ (fun p : Args × ℝ => p.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have t : ContDiff ℝ ∞ (fun p : Args × ℝ => p.1.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  exact x.prodMk (y.prodMk (contDiff_snd.mul t))

-- Joint derivatives of the rescaled integral use several nested product projections.
set_option maxHeartbeats 500000 in
theorem smooth_primitive {f : Args → ℝ} (op : IsOpen W) (hf : ContDiffOn ℝ ∞ f (domain W)) :
    ContDiffOn ℝ ∞ (fun p : Args => ∫ t in (0 : ℝ)..p.2.2, f (p.1,p.2.1,t)) (domain W) := by
  have hc : ContDiffOn ℝ ∞ (fun p : Args × ℝ => f (p.1.1, p.1.2.1, p.2 * p.1.2.2))
      (domain W ×ˢ univ) :=
    hf.comp comp_time.contDiffOn fun _ hp => ⟨hp.1.1, hp.1.2.1, trivial⟩
  have hi := contDiffOn_paramIntegral_infty (domain_open op) hc
  have ht : ContDiffOn ℝ ∞ (fun p : Args => p.2.2) (domain W) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  refine (ht.smul hi).congr ?_
  intro p _
  exact (by simpa only [zero_mul, one_mul, Pi.smul_apply] using!
    (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
      (fun t => f (p.1,p.2.1,t)) p.2.2).symm)

theorem Ready.smooth_prim (hw : b.Ready W) :
    ContDiffOn ℝ ∞ (extend b.prim) (domain W) :=
  smooth_primitive hw.open_fit hw.smooth_weight

theorem Ready.prim_one (hw : b.Ready W) :
    ContDiffOn ℝ ∞ (fun p : E3 × E3 => b.prim p.1 p.2 1) (W ×ˢ W) :=
  hw.smooth_prim.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
    fun _ hp => ⟨hp.1, hp.2, trivial⟩

theorem Ready.exists_prim (hw : b.Ready W) :
    ∃ V, b.Ready V ∧ ∀ z ∈ V, ∀ x ∈ V, b.prim z x 1 ≠ 0 := by
  let D := (W ×ˢ W) ∩ (fun p : E3 × E3 => b.prim p.1 p.2 1) ⁻¹' Ioi 0
  have op : IsOpen D := hw.prim_one.continuousOn.isOpen_inter_preimage
    (hw.open_fit.prod hw.open_fit) isOpen_Ioi
  have inc : b.Γ ×ˢ b.Γ ⊆ D :=
    fun _ hp => ⟨⟨hw.around hp.1, hw.around hp.2⟩, prim_pos hw hp.1 hp.2⟩
  have comp := PrimitiveRank.isCompact_core b.fill
  obtain ⟨V₁, V₂, o₁, o₂, h₁, h₂, prod⟩ := generalized_tube_lemma comp comp op inc
  exact ⟨W ∩ (V₁ ∩ V₂), hw.restrict (hw.open_fit.inter (o₁.inter o₂))
    (subset_inter hw.around (subset_inter h₁ h₂)) inter_subset_left,
    fun z hz x hx => ne_of_gt (show 0 < b.prim z x 1 from (prod
      (show (z,x) ∈ V₁ ×ˢ V₂ from ⟨hz.2.1, hx.2.2⟩)).2)⟩

theorem Ready.orbit_compact (hw : b.Ready W) :
    ∃ V T, b.Ready V ∧ IsCompact T ∧ T ⊆ W ∧ V ⊆ T ∧
      ∀ z ∈ V, ∀ t, b.Φ t z ∈ T := by
  have comp := PrimitiveRank.isCompact_core b.fill
  obtain ⟨δ, hd, hδ⟩ := comp.exists_cthickening_subset_open hw.open_fit hw.around
  let T := cthickening δ b.Γ
  let O := thickening δ b.Γ
  have sub : O ⊆ T := thickening_subset_cthickening δ b.Γ
  have hO : b.Γ ⊆ O := self_subset_thickening hd _
  let D := (univ ×ˢ b.U) ∩ Function.uncurry b.Φ ⁻¹' O
  have op : IsOpen D := b.core.extended.action.smooth.continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod b.fill.equilibrium.isOpen) isOpen_thickening
  have inc : Icc 0 period ×ˢ b.Γ ⊆ D := by
    rintro ⟨t, x⟩ ⟨_, h⟩
    exact ⟨⟨trivial, b.fill.axis.1 h⟩, hO (b.core.orbit _ h ▸ mem_range_self t)⟩
  obtain ⟨J, V, _, hv, hj, hg, prod⟩ := generalized_tube_lemma isCompact_Icc comp op inc
  refine ⟨V ∩ O, T, hw.restrict (hv.inter isOpen_thickening) (subset_inter hg hO)
    (inter_subset_right.trans (sub.trans hδ)), comp.cthickening, hδ,
    inter_subset_right.trans sub, ?_⟩
  intro z hz t
  have hzU := (hw.within (hδ (sub hz.2))).1
  have hp : Function.Periodic (fun v => b.Φ v z) period :=
    b.core.extended.action.add_period hzU
  obtain ⟨u, hu, eq⟩ := hp.exists_mem_Ico₀ period_pos t
  change b.Φ t z = b.Φ u z at eq
  rw [eq]
  exact sub (prod (show (u,z) ∈ J ×ˢ V from ⟨hj (Ico_subset_Icc_self hu), hz.1⟩)).2

end

end QS.CoreZero.Background
