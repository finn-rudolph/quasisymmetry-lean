module

public import QS.Proofs.CoreZeroVanishing
public import QS.Proofs.CoreVariationRows
import QS.Proofs.CoreVariationSecond
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Jet recovery on a transverse sheet by the `CoreVariation` transport identities. The first
transport recovers U through one more order, so the gradient in the second transport costs no
regularity. -/

public section

namespace QS.CoreZero

open Set CoreVariation
open scoped ContDiff

variable {S W : Set E3} {B K : E3 → E3} {p : E3 → ℝ} {o e : E3} {n : ℕ}

theorem van_varu (h : Setting W B K p) (inc : S ⊆ W) (hu : Van S n (varU B K o e)) :
    Van S n (varu B K p o e) :=
  Van.with_direction h.isOpen inc (h.varU_smooth o e) h.H_smooth hu

theorem van_varU_transport (h : Setting W B K p) (inc : S ⊆ W)
    (hu : Van S n (varU B K o e)) (hv : Van S n (varV B o e)) :
    Van S n (transport B (varU B K o e)) := by
  have op := h.isOpen
  have d : ContDiffOn ℝ ∞ (fderiv ℝ B) W := h.field_smooth.fderiv_of_isOpen op (by simp)
  have hk := h.generator_smooth
  have ci : ContDiffOn ℝ ∞ (fun x => (angularPairing B K x)⁻¹ • K x) W :=
    ((h.field_smooth.inner ℝ hk).inv h.pairing_ne).smul hk
  have e₁ := Van.apply op inc d (h.varU_smooth o e) hu
  have e₂ := Van.add op inc (d.clm_apply (h.varU_smooth o e)) (h.varV_smooth o e) e₁ hv
  have e₃ := Van.smul op inc (h.varu_smooth o e) ci (van_varu h inc hu)
  refine (Van.sub op inc ((d.clm_apply (h.varU_smooth o e)).add (h.varV_smooth o e))
    ((h.varu_smooth o e).smul ci) e₂ e₃).congr op inc ?_
  intro x hx
  change fderiv ℝ B x (varU B K o e x) + varV B o e x -
    varu B K p o e x • (angularPairing B K x)⁻¹ • K x = fderiv ℝ (varU B K o e) x (B x)
  rw [h.fderiv_varU_field o e hx, div_eq_mul_inv, smul_smul]

theorem van_varV_transport (h : Setting W B K p) (inc : S ⊆ W)
    (hu : Van S (n+1) (varU B K o e)) (hv : Van S n (varV B o e)) :
    Van S n (transport B (varV B o e)) := by
  have op := h.isOpen
  have d : ContDiffOn ℝ ∞ (fderiv ℝ B) W := h.field_smooth.fderiv_of_isOpen op (by simp)
  have he := Van.apply op inc d.neg (h.varV_smooth o e) hv
  have hs := h.varu_smooth o e
  let G : (E3 →L[ℝ] ℝ) →L[ℝ] E3 :=
    (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hg : Van S n (gradient (varu B K p o e)) :=
    Van.apply op inc (M := fun _ => G) contDiffOn_const (hs.fderiv_of_isOpen op (by simp))
      (Van.grad op inc hs (van_varu h inc hu))
  refine (Van.sub op inc (d.neg.clm_apply (h.varV_smooth o e))
    (contDiffOn_gradient hs op) he hg).congr op inc ?_
  intro x hx
  rw [transport, h.fderiv_varV_field o e hx]
  rfl

theorem van_variations (h : Setting W B K p) (inc : S ⊆ W) (tr : Transversal S B)
    (hu : ∀ x ∈ S, varU B K o e x = 0) (hv : ∀ x ∈ S, varV B o e x = 0) (n : ℕ) :
    Van S n (varU B K o e) ∧ Van S n (varV B o e) := by
  induction n with
  | zero => exact ⟨hu, hv⟩
  | succ n ih =>
    have u := Van.extend h.isOpen inc tr h.field_smooth (h.varU_smooth o e) ih.1
      (van_varU_transport h inc ih.1 ih.2)
    exact ⟨u, Van.extend h.isOpen inc tr h.field_smooth (h.varV_smooth o e) ih.2
      (van_varV_transport h inc u ih.2)⟩

theorem van_of_contact (h : Setting W B K p) (inc : S ⊆ W) (tr : Transversal S B)
    (hc : ∀ x ∈ S, K x = rotationField o e x ∧ fderiv ℝ K x = fderiv ℝ (rotationField o e) x)
    (n : ℕ) : Van S n (varV B o e) := by
  have hu : ∀ x ∈ S, varU B K o e x = 0 := by
    intro x hx
    rw [varU, coeff, ← (hc x hx).1]
    change (angularPairing B K x / angularPairing B K x) • K x - K x = 0
    rw [div_self (h.pairing_ne x (inc hx)), one_smul, sub_self]
  have hv : ∀ x ∈ S, varV B o e x = 0 := by
    intro x hx
    rw [varV, VectorField.lieBracket, ← (hc x hx).1, ← (hc x hx).2]
    exact h.commute _ (inc hx)
  exact (van_variations h inc tr hu hv n).2

end QS.CoreZero
