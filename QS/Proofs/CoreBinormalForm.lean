module

public import QS.Proofs.CoreBinormalVertical
import QS.Proofs.CoreVariationRows
import QS.Proofs.CoreVariationLaplace
import QS.Proofs.CoreVariationSecond
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Basic

/-! The divergence rows remove binormal slots. The two transport rows
remove tangential slots. This leaves only the normal fifth derivative. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}

@[expose] def Principal (P : Scan x) (f : E3 → ℝ) (n : E3) (d : ℕ) :=
  ∀ v : E3, ∀ l : List E3, l.length + 1 = d →
    P.sym f (v :: l) = inner ℝ n v * P.sym f (n :: l)

structure Form (P : Scan x) (X : E3 → E3) (n e : E3) : Prop where
  value : ∀ l : List E3, l.length = 5 → P.vec X l = inner ℝ e (P.vec X l) • e
  slots : ∀ v : E3, Principal P (proj v X) n 5

theorem Scan.VJet.divergence (h : P.VJet W 5 X) (hX : ContDiffOn ℝ ∞ X W)
    (hl : l.length = 4) :
    P.Reads (ds l (QS.divergence X)) (∑ i, P.sym (comp X i) (unitVec i :: l)) := by
  have hW := (h 0).op
  have hx := (h 0).mem
  refine (ds_sum_reads hx hW l (fun i => pd i (comp X i)) Finset.univ _
    (fun i _ => ((h i).pd_jet i).smooth) (fun i _ => ?_)).congr (ds_congr ?_ _)
  · rw [← (h i).single]
    exact ((h i).pd_jet i).read l hl
  · filter_upwards [hW.mem_nhds hx] with y hy
    exact Finset.sum_congr rfl fun i _ =>
      pd_comp ((hX.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)) i i

theorem Scan.VJet.form (h : P.VJet W 5 X) (hX : ContDiffOn ℝ ∞ X W)
    (hB : ContDiffOn ℝ ∞ B W) (hp : Plane n e (B x))
    (hv : ∀ l : List E3, l.length = 5 → P.vec X l = inner ℝ e (P.vec X l) • e)
    (hd : ∀ l : List E3, l.length = 4 → P.Reads (ds l (QS.divergence X)) 0)
    (ht : ∀ i, P.Jet W 5 (dirB B (comp X i))) : Form P X n e := by
  have hproj (v : E3) (k : List E3) (hk : k.length = 5) :
      P.sym (CoreBinormal.proj v X) k = inner ℝ v (P.vec X k) :=
    (h.inner_read (contDiffOn_const (c := v)) hk).eq
  refine ⟨hv, ?_⟩
  intro v u l hl
  have hl4 : l.length = 4 := by omega
  have hb : P.vec X (B x :: l) = 0 := by
    ext i
    exact ((h i).dir hB hl4).unique ((ht i).lower l (by omega))
  have he : P.sym (CoreBinormal.proj e X) (e :: l) = 0 := by
    rw [(h.proj hX e).expand e hl, ← (h.divergence hX hl4).unique (hd l hl4)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hproj e (unitVec i :: l) hl, mul_comm]
    exact (congrArg (fun w : E3 => w i) (hv (unitVec i :: l) hl)).symm
  have he' : P.vec X (e :: l) = 0 := by
    rw [hproj e (e :: l) hl] at he
    exact (hv (e :: l) hl).trans (by rw [he, zero_smul])
  have hb' : P.sym (CoreBinormal.proj v X) (B x :: l) = 0 := by rw [hproj v (B x :: l) hl, hb, inner_zero_right]
  rw [(h.proj hX v).resolve hp hl hb' u, hproj v (e :: l) hl, he', inner_zero_right,
    mul_zero, add_zero]

namespace Regime

variable (H : Regime U Γ s I W B K p Ψ o e r c)

theorem formX (hx : x ∈ Γ) (ht : H.tube.Test P) :
    Form P (varU B K o e) (inward o r x) e := by
  have j := H.jet hx ht
  have hS := H.setting
  exact j.X.form (hS.varU_smooth o e) hS.field_smooth (H.plane hx)
    (fun _ hl => H.verticalX hx ht hl) (fun _ hl => Scan.order_ds_zero j.u.mem hS.isOpen
      (hS.varU_smooth o e) (hS.varV_smooth o e) (div_order hS o e) j.lo (by omega)) j.DX

theorem formY (hx : x ∈ Γ) (ht : H.tube.Test P) :
    Form P (varV B o e) (inward o r x) e := by
  have j := H.jet hx ht
  have hS := H.setting
  refine j.Y.form (hS.varV_smooth o e) hS.field_smooth (H.plane hx)
    (fun _ hl => H.verticalY hx ht hl) ?_ j.DY
  intro l _
  have h0 : P.Reads (ds l (fun _ => 0)) 0 := by rw [ds_zero]; exact P.reads_zero
  exact h0.congr (ds_congr (eventually_of_mem (hS.isOpen.mem_nhds j.u.mem)
    fun y hy => (hS.divergence_varV o e hy).symm) l)

end Regime
end QS.CoreBinormal
