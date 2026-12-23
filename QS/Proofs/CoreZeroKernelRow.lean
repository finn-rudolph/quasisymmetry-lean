module

public import QS.Proofs.CoreZeroIntegralRow
import QS.Lib.Vector3
import QS.Lib.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import QS.Proofs.CoreVariationRows
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! The averaging kernel and each of its spatial derivatives as linear rows of known order on the
orbit. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology CoreVariation
open scoped ContDiff

noncomputable section

variable {b : Background} {W : Set E3}

theorem Ready.div_row (hw : b.Ready W) :
    b.IntegralRow W 1 (fun p => divergence (b.departure p.1) (b.path p.2.1 p.2.2)) := by
  refine (IntegralRow.sum3 (f := fun j => b.entry j [j]) fun j => .input j [j] le_rfl).congr ?_
  rintro ⟨z,x,t⟩ ⟨_,hx,_⟩
  have hd : DifferentiableAt ℝ (b.departure z) (b.path x t) :=
    ((hw.setting.varU_smooth _ _).contDiffAt (hw.setting.isOpen.mem_nhds
      (path_mem (hw.within hx) _))).differentiableAt (by simp)
  exact Finset.sum_congr rfl fun j _ => pd_comp hd j j

theorem Ready.weighted_row (hw : b.Ready W) :
    b.IntegralRow W 1 (extend b.row) := by
  have a (j : Fin 3) : b.IntegralRow W 1 (fun p =>
      b.testVec p.1 p.2.1 p.2.2 j * b.departure p.1 (b.path p.2.1 p.2.2) j) :=
    .mul (contDiffOn_euclidean.mp hw.smooth_test j) (.input j [] (by decide))
  have d := IntegralRow.mul (contDiffOn_const (c := period) |>.mul hw.smooth_prim) hw.div_row
  refine ((((a 0).add (a 1)).add (a 2)).add d).congr ?_
  intro p _
  simp only [extend, row, inner_eq_sum3]
  ring

theorem extend_one_time {f : Args → ℝ} (hf : ContDiffOn ℝ ∞ f (domain W)) :
    ContDiffOn ℝ ∞ (fun p : Args => f (p.1,p.2.1,1)) (domain W) := by
  have h : ContDiff ℝ ∞ (fun p : Args => (p.1,p.2.1,(1 : ℝ))) :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const)
  exact hf.comp h.contDiffOn fun _ hp => ⟨hp.1,hp.2.1,trivial⟩

-- The kernel has several nested parameter projections under the chain rule.
set_option maxHeartbeats 500000 in
theorem Ready.kernel_row (hw : b.Ready W) (hn : ∀ z ∈ W, ∀ x ∈ W, b.prim z x 1 ≠ 0)
    (i : Fin 3) : b.IntegralRow W 1 (extend (fun z => b.kernel z i)) := by
  have hx : ContDiffOn ℝ ∞ (fun p : Args => b.K p.2.1) (domain W) :=
    hw.setting.generator_smooth.comp (contDiff_fst.comp contDiff_snd).contDiffOn
      fun _ hp => hw.within hp.2.1
  have hk : ContDiffOn ℝ ∞ (fun p : Args => b.K (b.path p.2.1 p.2.2)) (domain W) :=
    hw.setting.generator_smooth.comp hw.smooth_path fun p hp => path_mem (hw.within hp.2.1) _
  have hg := extend_one_time hw.smooth_prim
  have hq := (contDiffOn_euclidean.mp hx i).div hg fun _ hp => hn _ hp.1 _ hp.2.1
  have ht : ContDiffOn ℝ ∞ (fun p : Args => (p.2.2 - 1) * period) (domain W) :=
    ((contDiff_snd.comp contDiff_snd).contDiffOn.sub contDiffOn_const).mul contDiffOn_const
  have dc : b.IntegralRow W 1 (fun p => fderiv ℝ (comp (b.departure p.1) i)
      (b.path p.2.1 p.2.2) (b.K (b.path p.2.1 p.2.2))) := by
    refine (IntegralRow.sum3 (f := fun j p => b.K (b.path p.2.1 p.2.2) j * b.entry i [j] p)
      fun j => .mul (contDiffOn_euclidean.mp hk j) (.input i [j] le_rfl)).congr ?_
    exact fun _ _ => (fderiv_eq_sum_pd _ _ _).symm
  have hrow := ((IntegralRow.input (b := b) (W := W) i [] (by decide : ([] : List (Fin 3)).length ≤ 1)).add
    (.mul ht dc)).sub (.mul hq hw.weighted_row)
  refine hrow.congr ?_
  rintro ⟨z,x,t⟩ _
  rfl

def averaged (f : Args → ℝ) (z x : E3) := ∫ t in (0 : ℝ)..1, f (z,x,t)

theorem IntegralRow.pd_average {n : ℕ} {f : Args → ℝ}
    (h : b.IntegralRow W n f) (hw : b.Ready W) {z x : E3} (hz : z ∈ W) (hx : x ∈ W)
    (i : Fin 3) : pd i (averaged f z) x = averaged (spatial i f) z x := by
  have hs := h.smooth hw hz
  have hh := hasFDerivAt_paramIntegral hw.open_fit hs hx
  let k := fun p : E3 × ℝ => f (z,p)
  have hc : Continuous (fun t => paramDeriv k (x,t)) :=
    continuousOn_univ.mp ((contDiffOn_paramDeriv hw.open_fit hs).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ _ => ⟨hx, trivial⟩)
  unfold pd averaged
  rw [hh.fderiv, ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hd := (hs.contDiffAt ((hw.open_fit.prod isOpen_univ).mem_nhds
    (show (x,t) ∈ W ×ˢ univ from ⟨hx,trivial⟩))).differentiableAt (by simp)
  have he : HasFDerivAt (fun y => (y,t)) ((ContinuousLinearMap.id ℝ E3).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  exact (DFunLike.congr_fun (hd.hasFDerivAt.comp x he).fderiv (EuclideanSpace.single i 1)).symm

theorem IntegralRow.cont_time {n : ℕ} {f : Args → ℝ}
    (h : b.IntegralRow W n f) (hw : b.Ready W) {z x : E3} (hz : z ∈ W) (hx : x ∈ W) :
    Continuous (fun t => f (z,x,t)) :=
  continuousOn_univ.mp ((h.smooth hw hz).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn fun _ _ => ⟨hx, trivial⟩)

-- The zeroth row includes the integral kernel and two nested spatial projections.
set_option maxHeartbeats 800000 in
/-- All coefficients may depend on the fitted base point z. Only the
second point is differentiated in the row induction. -/
theorem Ready.derivative_row (hw : b.Ready W) (hn : ∀ z ∈ W, ∀ x ∈ W, b.prim z x 1 ≠ 0)
    (i : Fin 3) (l : List (Fin 3)) :
    ∃ f, b.IntegralRow W (l.length + 1) f ∧
      ∀ z ∈ W, EqOn (pds l (comp (b.K - CoreZero.fit b.K z) i)) (averaged f z) W := by
  induction l with
  | nil =>
    let f := extend (fun z => b.kernel z i)
    have hr := hw.kernel_row hn i
    refine ⟨f, hr, ?_⟩
    intro z hz x hx
    have hc := hr.cont_time hw hz hx
    exact (kernel_integral hw hz (hw.within hx).1 (hn z hz x hx)
      (path_mem (hw.within hx)) i hc).symm
  | cons j l ih =>
    obtain ⟨f, hf, he⟩ := ih
    exact ⟨spatial j f, hf.derive hw j, fun z hz x hx =>
      (pd_congr hw.open_fit (he z hz) j hx).trans (hf.pd_average hw hz hx j)⟩

end

end QS.CoreZero.Background
