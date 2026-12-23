module

public import QS.Proofs.CoreZeroKernelDomain
import QS.Lib.Vector3
import QS.Lib.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import QS.Proofs.CoreVariationRows
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Linear rows evaluated on the varying orbit. Coefficients are smooth in the three parameters
(fit point z, spatial point x, time t), but the order counts only derivatives of the variation
with fixed fit. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set CoreVariation Filter Topology
open scoped ContDiff

noncomputable section

def entry (b : Background) (k : Fin 3) (l : List (Fin 3)) (p : Args) :=
  pds l (comp (b.departure p.1) k) (b.path p.2.1 p.2.2)

/-- Linear in the array of partials of U through degree n. -/
inductive IntegralRow (b : Background) (W : Set E3) (n : ℕ) : (Args → ℝ) → Prop
  | input (k : Fin 3) (l : List (Fin 3)) (h : l.length ≤ n) : IntegralRow b W n (b.entry k l)
  | add {f g} : IntegralRow b W n f → IntegralRow b W n g →
      IntegralRow b W n (fun p => f p + g p)
  | mul {a f} : ContDiffOn ℝ ∞ a (domain W) → IntegralRow b W n f →
      IntegralRow b W n (fun p => a p * f p)
  | congr {f g} : IntegralRow b W n f → EqOn f g (domain W) → IntegralRow b W n g

def sectionAt {E : Type} (f : Args → E) (z : E3) (t : ℝ) (x : E3) := f (z,x,t)

def spatial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (f : Args → E) (p : Args) :=
  fderiv ℝ (sectionAt f p.1 p.2.2) p.2.1 (EuclideanSpace.single i 1)

variable {b : Background} {W T : Set E3} {n : ℕ} {z x : E3}

theorem section_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Args → E} (hf : ContDiffOn ℝ ∞ f (domain W)) (hz : z ∈ W) (t : ℝ) :
    ContDiffOn ℝ ∞ (sectionAt f z t) W :=
  hf.comp (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const))
    fun _ hx => ⟨hz, hx, trivial⟩

theorem spatial_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Args → E} (hf : ContDiffOn ℝ ∞ f (domain W)) (op : IsOpen W) (i : Fin 3) :
    ContDiffOn ℝ ∞ (spatial i f) (domain W) := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) (domain W) :=
    hf.fderiv_of_isOpen (domain_open op) (by simp)
  refine (hd.clm_apply (contDiffOn_const (c := ((0 : E3),
    (EuclideanSpace.single i 1 : E3), (0 : ℝ))))).congr ?_
  rintro ⟨z,x,t⟩ hp
  have h := (hf.contDiffAt ((domain_open op).mem_nhds hp)).differentiableAt (by simp)
  have g : HasFDerivAt (fun y => (z,y,t))
      ((0 : E3 →L[ℝ] E3).prod ((ContinuousLinearMap.id ℝ E3).prod 0)) x :=
    (hasFDerivAt_const z x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
  exact DFunLike.congr_fun (h.hasFDerivAt.comp x g).fderiv (EuclideanSpace.single i 1)

namespace IntegralRow

variable {f g : Args → ℝ}

theorem higher (h : b.IntegralRow W n f) {m : ℕ} (le : n ≤ m) : b.IntegralRow W m f := by
  induction h with
  | input k l h => exact .input _ _ (h.trans le)
  | add _ _ a d => exact .add a d
  | mul a _ d => exact .mul a d
  | congr _ e d => exact .congr d e

theorem sub (h : b.IntegralRow W n f) (k : b.IntegralRow W n g) :
    b.IntegralRow W n (fun p => f p - g p) :=
  (h.add (.mul (contDiffOn_const (c := (-1 : ℝ))) k)).congr fun _ _ => by
    simp [sub_eq_add_neg]

theorem sum3 {f : Fin 3 → Args → ℝ} (h : ∀ i, b.IntegralRow W n (f i)) :
    b.IntegralRow W n (fun p => ∑ i, f i p) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem smooth (h : b.IntegralRow W n f) (hw : b.Ready W) (hz : z ∈ W) :
    ContDiffOn ℝ ∞ (fun p : E3 × ℝ => f (z,p)) (W ×ˢ univ) := by
  induction h with
  | input k l _ =>
    have hu : ContDiffOn ℝ ∞ (b.departure z) b.region := hw.setting.varU_smooth _ _
    have hc := contDiffOn_pds hw.setting.isOpen (contDiffOn_comp hu k) l
    exact hc.comp (b.smooth_path.mono fun _ hp => ⟨(hw.within hp.1).1, trivial⟩)
      fun _ hp => path_mem (hw.within hp.1) _
  | add _ _ a d => exact a.add d
  | mul a _ d =>
    exact (a.comp (contDiffOn_const.prodMk contDiffOn_id) fun p hp => ⟨hz,hp⟩).mul d
  | congr _ e d => exact d.congr fun _ hp => (e (show (_,_) ∈ domain W from ⟨hz,hp⟩)).symm

theorem diff (h : b.IntegralRow W n f) (hw : b.Ready W) (hz : z ∈ W)
    (hx : x ∈ W) (t : ℝ) : DifferentiableAt ℝ (sectionAt f z t) x := by
  have d : ContDiffOn ℝ ∞ (sectionAt f z t) W :=
    (h.smooth hw hz).comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hy => ⟨hy, trivial⟩
  exact (d.contDiffAt (hw.open_fit.mem_nhds hx)).differentiableAt (by simp)

theorem derive_input (hw : b.Ready W) (i k : Fin 3) (l : List (Fin 3)) (le : l.length ≤ n) :
    b.IntegralRow W (n+1) (spatial i (b.entry k l)) := by
  let P : Args → E3 := fun p => b.path p.2.1 p.2.2
  have hp : ContDiffOn ℝ ∞ P (domain W) := hw.smooth_path
  refine (sum3 (f := fun j p => spatial i P p j * b.entry k (j :: l) p)
    (fun j => .mul (contDiffOn_euclidean.mp (spatial_smooth hp hw.open_fit i) j)
      (.input k (j :: l) (Nat.succ_le_succ le)))).congr ?_
  rintro ⟨z,x,t⟩ ⟨hz,hx,_⟩
  let F := pds l (comp (b.departure z) k)
  have hf : ContDiffOn ℝ ∞ F b.region :=
    contDiffOn_pds hw.setting.isOpen (contDiffOn_comp (hw.setting.varU_smooth _ _) _) l
  have df : DifferentiableAt ℝ F (sectionAt P z t x) := differentiableAt_of_contDiffOn hw.setting.isOpen hf (path_mem (hw.within hx) t)
  have dg := ((section_smooth hp hz t).contDiffAt
    (hw.open_fit.mem_nhds hx)).differentiableAt (by simp)
  change _ = fderiv ℝ (F ∘ sectionAt P z t) x (EuclideanSpace.single i 1)
  rw [fderiv_comp x df dg, ContinuousLinearMap.comp_apply, fderiv_eq_sum_pd]
  rfl

theorem derive (h : b.IntegralRow W n f) (hw : b.Ready W) (i : Fin 3) :
    b.IntegralRow W (n+1) (spatial i f) := by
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
    have dc := differentiableAt_of_contDiffOn hw.open_fit (section_smooth hc hz t) hx
    exact (pd_mul dc (h.diff hw hz hx t) i).symm
  | congr _ e ih =>
    refine ih.congr ?_
    rintro ⟨z,x,t⟩ ⟨hz,hx,_⟩
    exact pd_congr hw.open_fit (fun y hy => e (show (z,y,t) ∈ domain W from ⟨hz,hy,trivial⟩))
      i hx

theorem bound (h : b.IntegralRow W n f) {m : ℕ} (le : n ≤ m)
    (ct : IsCompact T) (sub : T ⊆ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ T, ∀ x ∈ T, ∀ t ∈ Icc (0 : ℝ) 1,
      |f (z,x,t)| ≤ C * b.jets m z (b.path x t) := by
  induction h with
  | input k l h =>
    refine ⟨1, zero_le_one, fun z _ x _ t _ => ?_⟩
    rw [one_mul]
    exact abs_pds_le_jetNorm l (h.trans le) (.inl k) _
  | add _ _ a d =>
    obtain ⟨A,hA,a⟩ := a
    obtain ⟨D,hD,d⟩ := d
    refine ⟨A+D, add_nonneg hA hD, fun z hz x hx t ht => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (a z hz x hx t ht) (d z hz x hx t ht))
  | mul c _ ih =>
    obtain ⟨A,hA,a⟩ := ih
    obtain ⟨D,hD⟩ := (ct.prod (ct.prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))).exists_bound_of_continuousOn
      (c.continuousOn.mono (fun p hp => ⟨sub hp.1, sub hp.2.1, trivial⟩))
    refine ⟨|D| * A, mul_nonneg (abs_nonneg _) hA, fun z hz x hx t ht => ?_⟩
    simp only [abs_mul, mul_assoc]
    exact mul_le_mul ((hD _ ⟨hz,hx,ht⟩).trans (le_abs_self D)) (a z hz x hx t ht)
      (abs_nonneg _) (abs_nonneg _)
  | congr _ e ih =>
    obtain ⟨A,hA,a⟩ := ih
    refine ⟨A,hA, fun z hz x hx t ht => ?_⟩
    rw [← e (show (z,x,t) ∈ domain W from ⟨sub hz,sub hx,trivial⟩)]
    exact a z hz x hx t ht

end IntegralRow

end

end QS.CoreZero.Background
