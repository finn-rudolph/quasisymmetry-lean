module

public import QS.Proofs.CoreBinormalPlanes
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Principal parts of the three scalar operators. -/

public section
namespace QS.CoreBinormal.Scan.Jet
open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x n e : E3} {W : Set E3} {B : E3 → E3} {f g : E3 → ℝ} {d : ℕ} {P : Scan x}

theorem truncate (h : P.Jet W d f) {m : ℕ} (hle : m ≤ d) : P.Jet W m f := by
  refine ⟨h.mem, h.op, h.smooth, fun l hl => h.lower l (hl.trans_le hle), fun l hl => ?_⟩
  rcases hle.eq_or_lt with rfl | lt
  · exact h.top l hl
  · exact (h.lower l (hl.trans_lt lt)).bd

theorem coeff (h : P.Jet W d f) (hg : ContDiffOn ℝ ∞ g W) :
    P.Jet W d (fun y => g y * f y) := by
  refine ⟨h.mem, h.op, hg.mul h.smooth, ?_, fun l hl => (h.mul hg l hl).bd⟩
  intro l hl
  simpa only [mul_zero] using ds_mul h.mem h.op hg h.smooth l
    (fun k hk => h.lower k (hk.trans hl)) (h.lower l hl)

theorem sum {ι : Type*} [Fintype ι] (hx : x ∈ W) (hW : IsOpen W)
    (F : ι → E3 → ℝ) (h : ∀ i, P.Jet W d (F i)) :
    P.Jet W d (fun y => ∑ i, F i y) := by
  refine ⟨hx, hW, ContDiffOn.sum (fun i _ => (h i).smooth), ?_, ?_⟩
  · intro l hl
    simpa only [Finset.sum_const_zero] using ds_sum_reads hx hW l F Finset.univ
      (fun _ => 0) (fun i _ => (h i).smooth) (fun i _ => (h i).lower l hl)
  · intro l hl
    exact (ds_sum_reads hx hW l F Finset.univ (fun i => P.sym (F i) l)
      (fun i _ => (h i).smooth) (fun i _ => (h i).read l hl)).bd

theorem pd_jet (h : P.Jet W (d+1) f) (i : Fin 3) : P.Jet W d (pd i f) :=
  h.dd_jet (unitVec i)

theorem single (h : P.Jet W d f) (l : List E3) (i : Fin 3) :
    P.sym (pd i f) l = P.sym f (unitVec i :: l) := by
  rw [← h.perm (List.perm_append_singleton _ l)]
  unfold sym
  rw [ds_append]
  rfl

theorem dir (h : P.Jet W (d+1) f) (hB : ContDiffOn ℝ ∞ B W) {l : List E3}
    (hl : l.length = d) : P.Reads (ds l (dirB B f)) (P.sym f (B x :: l)) := by
  rw [h.expand _ (by omega)]
  refine ds_sum_reads h.mem h.op l (fun i y => comp B i y * pd i f y) Finset.univ _
    (fun i _ => (contDiffOn_comp hB i).mul (h.pd_jet i).smooth) fun i _ => ?_
  rw [← h.single l i]
  exact (h.pd_jet i).mul (contDiffOn_comp hB i) l hl

theorem lap_read (h : P.Jet W (d+2) f) (hp : Plane n e (B x)) {l : List E3}
    (hl : l.length = d) (hb : ∀ w, P.sym f (B x :: w :: l) = 0) :
    P.Reads (ds l (lap f)) (P.sym f (n :: n :: l) + P.sym f (e :: e :: l)) := by
  have ht := h.trace hp (by omega : l.length + 2 = d + 2) hb (ContinuousLinearMap.id ℝ E3)
  simp only [ContinuousLinearMap.id_apply] at ht
  rw [← ht]
  refine ds_sum_reads h.mem h.op l (fun i => pd i (pd i f)) Finset.univ _
    (fun i _ => ((h.pd_jet i).pd_jet i).smooth) fun i _ => ?_
  have hr := ((h.pd_jet i).pd_jet i).read l hl
  rw [(h.pd_jet i).single, h.single] at hr
  exact hr

theorem strain_jet (h : P.Jet W (d+2) f) (hB : ContDiffOn ℝ ∞ B W) :
    P.Jet W d (strainHess B f) :=
  sum h.mem h.op (fun i y => ∑ j, pd j (comp B i) y * pd i (pd j f) y) fun i =>
    sum h.mem h.op (fun j y => pd j (comp B i) y * pd i (pd j f) y) fun j =>
      ((h.pd_jet j).pd_jet i).coeff (contDiffOn_pd h.op (contDiffOn_comp hB i) j)

theorem strain_read (h : P.Jet W (d+2) f) (hp : Plane n e (B x))
    (hB : ContDiffOn ℝ ∞ B W) {l : List E3} (hl : l.length = d)
    (hb : ∀ w, P.sym f (B x :: w :: l) = 0) :
    P.sym (strainHess B f) l =
      P.sym f (fderiv ℝ B x n :: n :: l) + P.sym f (fderiv ℝ B x e :: e :: l) := by
  let F := fun (i j : Fin 3) y => pd j (comp B i) y * pd i (pd j f) y
  have hM (i j : Fin 3) := contDiffOn_pd h.op (contDiffOn_comp hB i) j
  have hF (i j : Fin 3) : ContDiffOn ℝ ∞ (F i j) W :=
    (hM i j).mul ((h.pd_jet j).pd_jet i).smooth
  let A := fun i j => pd j (comp B i) x * P.sym f (unitVec i :: unitVec j :: l)
  have ha (i j : Fin 3) : P.Reads (ds l (F i j)) (A i j) := by
    have hr := ((h.pd_jet j).pd_jet i).mul (hM i j) l hl
    rw [(h.pd_jet j).single, h.single, h.perm (List.Perm.swap _ _ l)] at hr
    exact hr
  have hr : P.Reads (ds l (strainHess B f)) (∑ i, ∑ j, A i j) :=
    ds_sum_reads h.mem h.op l (fun i y => ∑ j, F i j y) Finset.univ _
      (fun i _ => ContDiffOn.sum fun j _ => hF i j) fun i _ =>
        ds_sum_reads h.mem h.op l (F i) Finset.univ (A i) (fun j _ => hF i j) (fun j _ => ha i j)
  rw [← h.trace hp (by omega : l.length + 2 = d+2) hb]
  unfold sym
  rw [hr.eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = P.sym f _
  rw [h.perm (List.Perm.swap _ _ l), h.expand _ (by simp; omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold A
  rw [pd_comp ((hB.contDiffAt (h.op.mem_nhds h.mem)).differentiableAt (by simp))]
  rfl

end QS.CoreBinormal.Scan.Jet
