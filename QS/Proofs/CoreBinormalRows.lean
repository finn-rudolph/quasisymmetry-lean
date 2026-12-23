module

public import QS.Proofs.CoreBinormalJets
import QS.Proofs.CoreVariationRows
import QS.Proofs.CoreVariationLaplace
import QS.Proofs.CoreVariationSixth
import QS.Proofs.CoreVariationSecond
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Limiting first-order rows, including the pressure term in DV. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}

namespace Jets

theorem X_vertical (h : Jets P W B K p o e) (hS : Setting W B K p)
    (hp : Plane n e (B x)) {a : ℝ} (ha : a ≠ 0)
    (hn : gradient (totalPressure B p) x = a • n) (hl : l.length = 5) :
    P.vec (varU B K o e) l = inner ℝ e (P.vec (varU B K o e) l) • e := by
  apply hp.vertical
  · have he := h.X.inner_read hS.c_smooth hl
    have h0 := h.u.lower l (by omega)
    have heq := he.unique (h0.congr (ds_congr (.of_forall fun y => fderiv_eq_inner_gradient _ _ _) _))
    rw [hn, real_inner_smul_left] at heq
    exact (mul_eq_zero.mp heq).resolve_left ha
  · have he := h.X.inner_read hS.field_smooth hl
    have h0 : P.Reads (ds l (fun _ => 0)) 0 := by rw [ds_zero]; exact P.reads_zero
    exact (he.congr (ds_congr (eventually_of_mem (hS.isOpen.mem_nhds h.u.mem)
      (fun y hy => hS.inner_field_varU o e hy)) l)).unique h0

theorem DX_read (h : Jets P W B K p o e) (hS : Setting W B K p)
    (hM : fderiv ℝ B x e = 0) (hl : l.length = 5)
    (hv : P.vec (varU B K o e) l = inner ℝ e (P.vec (varU B K o e) l) • e)
    (v : E3) :
    P.Reads (ds l (dirB B (proj v (varU B K o e)))) (inner ℝ v (P.vec (varV B o e) l)) := by
  refine Scan.Jet.proj_dir h.X (hS.varU_smooth o e) B hl v _ (fun i => ?_) h.DX
  have hW := hS.isOpen
  have hx := h.u.mem
  have h1 := h.X.mat hS.field_smooth hl i
  rw [hv, map_smul, hM, smul_zero, PiLp.zero_apply] at h1
  have h2 := (h.Y i).read l hl
  have hs : ContDiffOn ℝ ∞ (fun y => comp K i y / angularPairing B K y) W :=
    (contDiffOn_comp hS.generator_smooth i).div (hS.field_smooth.inner ℝ hS.generator_smooth)
      hS.pairing_ne
  have h3 := (h.u.coeff hs).lower l (by omega)
  have hm : ContDiffOn ℝ ∞ (fun y => ∑ k, pd k (comp B i) y * comp (varU B K o e) k y) W :=
    ContDiffOn.sum (fun k _ =>
      (contDiffOn_pd hW (contDiffOn_comp hS.field_smooth i) k).mul (h.X k).smooth)
  have h12 := (h1.add h2).congr (ds_add hW hx hm (h.Y i).smooth l).symm
  have h123 := (h12.sub h3).congr (ds_sub hW hx (hm.add (h.Y i).smooth) (hs.mul h.u.smooth) l).symm
  rw [zero_add, sub_zero] at h123
  exact h123.congr (ds_congr (eventually_of_mem (hW.mem_nhds hx)
    fun y hy => (hS.dirB_compU o e i hy).symm) l)

theorem DY_read (h : Jets P W B K p o e) (hS : Setting W B K p) (hl : l.length = 5)
    (v : E3) :
    P.Reads (ds l (dirB B (proj v (varV B o e))))
      (-inner ℝ v (fderiv ℝ B x (P.vec (varV B o e) l)) - P.sym (varu B K p o e) (v :: l)) := by
  let M := fderiv ℝ B x (P.vec (varV B o e) l)
  let w : E3 := WithLp.toLp 2 fun i => P.sym (varu B K p o e) (unitVec i :: l)
  have hw : P.sym (varu B K p o e) (v :: l) = inner ℝ v w := by
    rw [inner_sum]; exact h.u.expand _ (by omega)
  rw [hw, ← inner_neg_right, ← inner_sub_right]
  refine Scan.Jet.proj_dir h.Y (hS.varV_smooth o e) B hl v _ (fun i => ?_) h.DY
  have hW := hS.isOpen
  have hx := h.u.mem
  have hm : ContDiffOn ℝ ∞ (fun y => ∑ k, pd k (comp B i) y * comp (varV B o e) k y) W :=
    ContDiffOn.sum (fun k _ =>
      (contDiffOn_pd hW (contDiffOn_comp hS.field_smooth i) k).mul (h.Y k).smooth)
  have h0 : P.Reads (ds l (fun _ => 0)) 0 := by rw [ds_zero]; exact P.reads_zero
  have h1 := (h0.sub (h.Y.mat hS.field_smooth hl i)).congr
    (ds_sub hW hx contDiffOn_const hm l).symm
  have h2 := (h.u.pd_jet i).read l hl
  rw [h.u.single] at h2
  have h12 := (h1.sub h2).congr
    (ds_sub hW hx (contDiffOn_const.sub hm) (h.u.pd_jet i).smooth l).symm
  rw [zero_sub] at h12
  refine h12.congr (ds_congr ?_ _)
  filter_upwards [hW.mem_nhds hx] with y hy
  rw [hS.dirB_compV o e i hy, zero_sub]
  simp only [mul_comm]

end Jets
end QS.CoreBinormal
