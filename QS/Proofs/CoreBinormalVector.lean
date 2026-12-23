module

public import QS.Proofs.CoreBinormalTube
import QS.Proofs.CoreVariationRows
import QS.Proofs.CoreVariationLaplace
import QS.Proofs.CoreVariationSixth
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Vector-valued limiting jets. All slots are held constant. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}

@[expose] noncomputable def proj (v : E3) (X : E3 → E3) (y : E3) := inner ℝ v (X y)

theorem proj_smooth (h : ContDiffOn ℝ ∞ X W) (v : E3) : ContDiffOn ℝ ∞ (proj v X) W :=
  contDiffOn_const.inner ℝ h

theorem ds_sub (hW : IsOpen W) (hx : x ∈ W)
    (hf : ContDiffOn ℝ ∞ f W) (hg : ContDiffOn ℝ ∞ g W) (l : List E3) :
    ds l (fun y => f y - g y) =ᶠ[𝓝 x] fun y => ds l f y - ds l g y := by
  induction l with
  | nil => exact .rfl
  | cons v l ih =>
    refine (ds_congr ih [v]).trans ?_
    filter_upwards [hW.mem_nhds hx] with y hy
    have df := differentiableAt_of_contDiffOn hW (smooth_ds_on hW hf l) hy
    have dg := differentiableAt_of_contDiffOn hW (smooth_ds_on hW hg l) hy
    simp only [ds, dd, fderiv_fun_sub df dg, sub_apply]

theorem ds_zero (l : List E3) : ds l (fun _ => 0) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons v l ih => funext y; simp [ds, ih, dd]

namespace Scan

@[expose] noncomputable def vec (P : Scan x) (X : E3 → E3) (l : List E3) : E3 :=
  WithLp.toLp 2 (fun i => P.sym (comp X i) l)

@[expose] def VJet (P : Scan x) (W : Set E3) (d : ℕ) (X : E3 → E3) :=
  ∀ i, P.Jet W d (comp X i)

theorem Jet.congr (h : P.Jet W d f) (hg : ContDiffOn ℝ ∞ g W) (he : f =ᶠ[𝓝 x] g) :
    P.Jet W d g :=
  ⟨h.mem, h.op, hg, fun k hk => (h.lower k hk).congr (ds_congr he _),
    fun k hk => (Reads.congr (h.top k hk) (ds_congr he _)).bd⟩

theorem Jet.sub (h : P.Jet W d f) (h' : P.Jet W d g) : P.Jet W d (fun y => f y - g y) := by
  refine ⟨h.mem, h.op, h.smooth.sub h'.smooth, ?_, ?_⟩
  · intro k hk
    simpa only [sub_zero] using ((h.lower k hk).sub (h'.lower k hk)).congr
      (ds_sub h.op h.mem h.smooth h'.smooth k).symm
  · intro k hk
    exact (((h.read k hk).sub (h'.read k hk)).congr
      (ds_sub h.op h.mem h.smooth h'.smooth k).symm).bd

theorem VJet.inner_read (h : P.VJet W d X) (hZ : ContDiffOn ℝ ∞ Z W) (hl : l.length = d) :
    P.Reads (ds l (fun y => inner ℝ (Z y) (X y))) (inner ℝ (Z x) (P.vec X l)) := by
  rw [inner_sum]
  refine (ds_sum_reads (h 0).mem (h 0).op l (fun i y => comp Z i y * comp X i y)
    Finset.univ (fun i => Z x i * P.vec X l i)
    (fun i _ => (contDiffOn_comp hZ i).mul (h i).smooth)
    (fun i _ => (h i).mul (contDiffOn_comp hZ i) l hl)).congr (ds_congr ?_ l)
  exact .of_forall fun y => (inner_sum _ _).symm

theorem VJet.proj (h : P.VJet W d X) (hX : ContDiffOn ℝ ∞ X W) (v : E3) :
    P.Jet W d (CoreBinormal.proj v X) := by
  refine (Jet.sum (h 0).mem (h 0).op (fun i y => v i * comp X i y)
    (fun i => (h i).coeff contDiffOn_const)).congr (proj_smooth hX v)
    (.of_forall fun y => (inner_sum _ _).symm)

theorem VJet.mat (h : P.VJet W d X) (hB : ContDiffOn ℝ ∞ B W) (hl : l.length = d)
    (i : Fin 3) :
    P.Reads (ds l (fun y => ∑ k, pd k (comp B i) y * comp X k y))
      (fderiv ℝ B x (P.vec X l) i) := by
  have hs := fun k => contDiffOn_pd (h 0).op (contDiffOn_comp hB i) k
  rw [mat_sum]
  refine ds_sum_reads (h 0).mem (h 0).op l (fun k y => pd k (comp B i) y * comp X k y)
    Finset.univ _ (fun k _ => (hs k).mul (h k).smooth) fun k _ => ?_
  rw [mul_comm, show fderiv ℝ B x (unitVec k) i = pd k (comp B i) x from
    (pd_comp ((hB.contDiffAt ((h 0).op.mem_nhds (h 0).mem)).differentiableAt (by simp)) k i).symm]
  exact (h k).mul (hs k) l hl

theorem Jet.proj_dir (h : P.VJet W d X) (hX : ContDiffOn ℝ ∞ X W)
    (B : E3 → E3) (hl : l.length = d) (v a : E3)
    (ha : ∀ i, P.Reads (ds l (dirB B (comp X i))) (a i))
    (hj : ∀ i, P.Jet W d (dirB B (comp X i))) :
    P.Reads (ds l (dirB B (proj v X))) (inner ℝ v a) := by
  have hW := (h 0).op
  have hx := (h 0).mem
  rw [inner_sum]
  refine (ds_sum_reads hx hW l (fun i y => v i * dirB B (comp X i) y)
    Finset.univ _ (fun i _ => contDiffOn_const.mul (hj i).smooth)
    (fun i _ => ds_mul hx hW contDiffOn_const (hj i).smooth l
      (hl.symm ▸ (hj i).lower) (ha i))).congr (ds_congr ?_ _)
  filter_upwards [hW.mem_nhds hx] with y hy
  have hd := (hX.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
  rw [← fderiv_eq_dirB]
  unfold CoreBinormal.proj
  rw [fderiv_inner_apply ℝ (differentiableAt_const _) hd,
    fderiv_const_apply, zero_apply, inner_zero_left, add_zero, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← fderiv_eq_dirB]
  exact congrArg (v i * ·) (fderiv_component hd i (B y))

end Scan
end QS.CoreBinormal
