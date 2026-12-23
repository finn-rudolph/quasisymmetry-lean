module

public import QS.Proofs.CoreBinormalBracket
public import QS.Proofs.CoreBinormalEvaluate
import QS.Proofs.CoreVariationRows
import QS.Proofs.CoreVariationLaplace
import QS.Lib.Vector3

/-! The two scalar coefficients E and F in the transport estimate.
Replace F by the same derivative with the skew correction that annihilates
the pressure term. Its correction vanishes in every normalized limit. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}

@[expose] noncomputable def mainCoeff (o e : E3) (r : ℝ) (X : E3 → E3) :=
  op (normals o r 5) (proj e X)

@[expose] noncomputable def mixed (o e : E3) (r : ℝ) (i : Fin 3) (Y : E3 → E3) :=
  op (tilt o e r) (proj (unitVec i) Y)

@[expose] noncomputable def corrected (o e : E3) (r : ℝ) (Y : E3 → E3) (y : E3) :=
  mainCoeff o e r Y y - ∑ i, inward o r y i * mixed o e r i Y y

theorem main_smooth (hW : IsOpen W) (hX : ContDiffOn ℝ ∞ X W) (o e : E3) (r : ℝ) :
    ContDiffOn ℝ ∞ (mainCoeff o e r X) W :=
  op_smooth hW (normal_reg o r 5) (proj_smooth hX e)

theorem mixed_smooth (hW : IsOpen W) (hY : ContDiffOn ℝ ∞ Y W) (o e : E3) (r : ℝ) (i : Fin 3) :
    ContDiffOn ℝ ∞ (mixed o e r i Y) W :=
  op_smooth hW (tilt_reg o e r) (proj_smooth hY (unitVec i))

theorem corrected_smooth (hW : IsOpen W) (hY : ContDiffOn ℝ ∞ Y W) (o e : E3) (r : ℝ) :
    ContDiffOn ℝ ∞ (corrected o e r Y) W :=
  (main_smooth hW hY o e r).sub (ContDiffOn.sum fun i _ =>
    (contDiffOn_comp (inward_smooth o r).contDiffOn i).mul (mixed_smooth hW hY o e r i))

theorem main_read (h : P.VJet W 5 X) (hX : ContDiffOn ℝ ∞ X W) (o e : E3) (r : ℝ) :
    P.Reads (mainCoeff o e r X) (amplitude P X (inward o r x) e) := by
  simpa only [mainCoeff, amplitude, normals, List.map_replicate] using
    (h.proj hX e).word (normal_reg o r 5) (List.length_replicate ..)

theorem mixed_read (h : P.VJet W 5 Y) (hY : ContDiffOn ℝ ∞ Y W)
    (hf : Form P Y (inward o r x) e) (hp : Plane (inward o r x) e (B x)) (i : Fin 3) :
    P.Reads (mixed o e r i Y) 0 := by
  have hh := (h.proj hY (unitVec i)).word (tilt_reg o e r) (by simp [tilt, normals])
  simp only [tilt, normals, List.map_cons, List.map_replicate] at hh
  rw [hf.slots _ _ _ (by simp), hp.ne, zero_mul] at hh
  exact hh

theorem corrected_read (h : P.VJet W 5 Y) (hY : ContDiffOn ℝ ∞ Y W)
    (hf : Form P Y (inward o r x) e) (hp : Plane (inward o r x) e (B x)) :
    P.Reads (corrected o e r Y) (amplitude P Y (inward o r x) e) := by
  have hh := Scan.reads_sum (P := P) Finset.univ (fun i y => inward o r y i * mixed o e r i Y y)
    (fun _ => 0) (fun i _ => by
      simpa only [comp, mul_zero] using (mixed_read h hY hf hp i).mul
        ((contDiffOn_comp (inward_smooth o r).contDiffOn i).continuousOn.continuousAt
          ((h i).op.mem_nhds (h i).mem)))
  rw [Finset.sum_const_zero] at hh
  have hv := (main_read h hY o e r).sub hh
  rw [sub_zero] at hv
  exact hv

namespace Regime

variable (H : Regime U Γ s I W B K p Ψ o e r c)

theorem D_mainX (hx : x ∈ Γ) (ht : H.tube.Test P) :
    P.Reads (dirB B (mainCoeff o e r (varU B K o e))) (amplitude P (varV B o e) (inward o r x) e) := by
  have j := H.jet hx ht
  have hS := H.setting
  have hs := hS.varU_smooth o e
  have fr := H.frame x hx
  refine word_transport (j.X.proj hs e) hS.field_smooth (normal_reg o r 5)
    (List.length_replicate ..) ((H.formX hx ht).slots e)
    (normal_bracket fr (H.plane hx) H.circle.2.1)
    (projected_jet hs hS.field_smooth e j.DX) ?_
  simp only [normals, List.map_replicate]
  have hl : (List.replicate 5 (inward o r x)).length = 5 := by simp
  have he : amplitude P (varV B o e) (inward o r x) e =
      inner ℝ e (P.vec (varV B o e) (List.replicate 5 (inward o r x))) :=
    (j.Y.inner_read (contDiffOn_const (c := e)) hl).eq
  rw [he]
  exact j.DX_read hS fr.strain_binormal hl (H.verticalX hx ht hl) e

theorem D_wordY (hx : x ∈ Γ) (ht : H.tube.Test P) (v : E3)
    {L : List (E3 → E3)} (hL : Regular W L) (hl : L.length = 5)
    (hb : ∀ Z ∈ L, inner ℝ (inward o r x) (bracket Z B x) = 0) :
    P.Reads (dirB B (op L (proj v (varV B o e))))
      (-P.sym (varu B K p o e) (v :: L.map (fun Z => Z x))) := by
  have j := H.jet hx ht
  have hS := H.setting
  have hs := hS.varV_smooth o e
  refine word_transport (j.Y.proj hs v) hS.field_smooth hL hl ((H.formY hx ht).slots v)
    hb (projected_jet hs hS.field_smooth v j.DY) ?_
  have hm : (L.map (fun Z => Z x)).length = 5 := by simp [hl]
  have hh := j.DY_read hS hm v
  rw [H.verticalY hx ht hm, map_smul, (H.frame x hx).strain_binormal, smul_zero,
    inner_zero_right, neg_zero, zero_sub] at hh
  exact hh

end Regime
end QS.CoreBinormal
