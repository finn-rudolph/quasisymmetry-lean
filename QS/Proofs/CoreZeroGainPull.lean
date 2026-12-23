module

public import QS.Proofs.CoreZeroKernelRow
import QS.Lib.Vector3
import QS.Lib.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import QS.Proofs.CoreVariationRows
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Integral row calculus for an arbitrary array of spatial functions. The coefficients depend
smoothly on the fit point, the evaluation point and time. No derivatives of the fit point
occur. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set CoreVariation Filter Topology
open scoped ContDiff

noncomputable section

structure ArrayField (b : Background) (ι : Type) where
  val : ι → E3 → E3 → ℝ
  sm : ∀ k z, ContDiffOn ℝ ∞ (val k z) b.region

namespace ArrayField

variable {b : Background} {ι : Type} (F : ArrayField b ι)

def slot (k : ι) (l : List (Fin 3)) (p : Args) :=
  pds l (F.val k p.1) (b.path p.2.1 p.2.2)

inductive Pull (W : Set E3) (n : ℕ) : (Args → ℝ) → Prop
  | input (k : ι) (l : List (Fin 3)) (h : l.length ≤ n) : Pull W n (F.slot k l)
  | add {f g} : Pull W n f → Pull W n g → Pull W n (fun p => f p + g p)
  | mul {a f} : ContDiffOn ℝ ∞ a (domain W) → Pull W n f → Pull W n (fun p => a p * f p)
  | congr {f g} : Pull W n f → EqOn f g (domain W) → Pull W n g

namespace Pull

variable {F} {W T : Set E3} {n : ℕ} {z x : E3}
variable {f g : Args → ℝ}

theorem higher (h : F.Pull W n f) {m : ℕ} (le : n ≤ m) : F.Pull W m f := by
  induction h with
  | input k l h => exact .input _ _ (h.trans le)
  | add _ _ a d => exact .add a d
  | mul a _ d => exact .mul a d
  | congr _ e d => exact .congr d e

theorem sub (h : F.Pull W n f) (k : F.Pull W n g) :
    F.Pull W n (fun p => f p - g p) :=
  (h.add (.mul (contDiffOn_const (c := (-1 : ℝ))) k)).congr fun _ _ => by
    simp [sub_eq_add_neg]

theorem sum3 {f : Fin 3 → Args → ℝ} (h : ∀ i, F.Pull W n (f i)) :
    F.Pull W n (fun p => ∑ i, f i p) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem smooth (h : F.Pull W n f) (hw : b.Ready W) (hz : z ∈ W) :
    ContDiffOn ℝ ∞ (fun p : E3 × ℝ => f (z,p)) (W ×ˢ univ) := by
  induction h with
  | input k l _ =>
    have hc := contDiffOn_pds hw.setting.isOpen (F.sm k z) l
    exact hc.comp (b.smooth_path.mono fun _ hp => ⟨(hw.within hp.1).1, trivial⟩)
      fun _ hp => path_mem (hw.within hp.1) _
  | add _ _ a d => exact a.add d
  | mul a _ d =>
    exact (a.comp (contDiffOn_const.prodMk contDiffOn_id) fun p hp => ⟨hz,hp⟩).mul d
  | congr _ e d => exact d.congr fun _ hp => (e (show (_,_) ∈ domain W from ⟨hz,hp⟩)).symm

theorem diff (h : F.Pull W n f) (hw : b.Ready W) (hz : z ∈ W)
    (hx : x ∈ W) (t : ℝ) : DifferentiableAt ℝ (sectionAt f z t) x := by
  have d : ContDiffOn ℝ ∞ (sectionAt f z t) W :=
    (h.smooth hw hz).comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hy => ⟨hy, trivial⟩
  exact (d.contDiffAt (hw.open_fit.mem_nhds hx)).differentiableAt (by simp)

theorem derive_input (hw : b.Ready W) (i : Fin 3) (k : ι) (l : List (Fin 3)) (le : l.length ≤ n) :
    F.Pull W (n+1) (spatial i (F.slot k l)) := by
  let P : Args → E3 := fun p => b.path p.2.1 p.2.2
  have hp : ContDiffOn ℝ ∞ P (domain W) := hw.smooth_path
  refine (sum3 (f := fun j p => spatial i P p j * F.slot k (j :: l) p)
    (fun j => .mul (contDiffOn_euclidean.mp (spatial_smooth hp hw.open_fit i) j)
      (.input k (j :: l) (Nat.succ_le_succ le)))).congr ?_
  rintro ⟨z,x,t⟩ ⟨hz,hx,_⟩
  let G := pds l (F.val k z)
  have hf : ContDiffOn ℝ ∞ G b.region :=
    contDiffOn_pds hw.setting.isOpen (F.sm k z) l
  have df : DifferentiableAt ℝ G (sectionAt P z t x) :=
    (hf.contDiffAt (hw.setting.isOpen.mem_nhds (path_mem (hw.within hx) t))).differentiableAt (by simp)
  have dg := ((section_smooth hp hz t).contDiffAt
    (hw.open_fit.mem_nhds hx)).differentiableAt (by simp)
  change _ = fderiv ℝ (G ∘ sectionAt P z t) x (EuclideanSpace.single i 1)
  rw [fderiv_comp x df dg, ContinuousLinearMap.comp_apply, fderiv_eq_sum_pd]
  rfl

theorem derive (h : F.Pull W n f) (hw : b.Ready W) (i : Fin 3) :
    F.Pull W (n+1) (spatial i f) := by
  induction h with
  | input k l le => exact derive_input hw i k l le
  | add a d da dd =>
    refine (da.add dd).congr ?_
    rintro ⟨z,x,t⟩ ⟨hz,hx,_⟩
    exact (pd_add (a.diff hw hz hx t) (d.diff hw hz hx t) i).symm
  | @mul c f hc h ih =>
    refine ((mul (spatial_smooth hc hw.open_fit i) (h.higher (Nat.le_succ _))).add
      (mul hc ih)).congr ?_
    rintro ⟨z,x,t⟩ ⟨hz,hx,_⟩
    have dc := ((section_smooth hc hz t).contDiffAt (hw.open_fit.mem_nhds hx)).differentiableAt (by simp)
    exact (pd_mul dc (h.diff hw hz hx t) i).symm
  | congr _ e ih =>
    refine ih.congr ?_
    rintro ⟨z,x,t⟩ ⟨hz,hx,_⟩
    exact pd_congr hw.open_fit (fun y hy => e (show (z,y,t) ∈ domain W from ⟨hz,hy,trivial⟩))
      i hx

theorem pd_average {n : ℕ} {f : Args → ℝ}
    (h : F.Pull W n f) (hw : b.Ready W) {z x : E3} (hz : z ∈ W) (hx : x ∈ W)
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

theorem cont_time {n : ℕ} {f : Args → ℝ}
    (h : F.Pull W n f) (hw : b.Ready W) {z x : E3} (hz : z ∈ W) (hx : x ∈ W) :
    Continuous (fun t => f (z,x,t)) :=
  continuousOn_univ.mp ((h.smooth hw hz).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn fun _ _ => ⟨hx, trivial⟩)


theorem rows (h : F.Pull W n f) (hw : b.Ready W) (l : List (Fin 3)) :
    ∃ g, F.Pull W (n+l.length) g ∧
      ∀ z ∈ W, EqOn (pds l (averaged f z)) (averaged g z) W := by
  induction l with
  | nil => exact ⟨f,h,fun _ _ _ _ => rfl⟩
  | cons j l ih =>
    obtain ⟨g, hg, he⟩ := ih
    exact ⟨spatial j g, hg.derive hw j, fun z hz x hx =>
      (pd_congr hw.open_fit (he z hz) j hx).trans (hg.pd_average hw hz hx j)⟩

end Pull
end ArrayField
end
end QS.CoreZero.Background
