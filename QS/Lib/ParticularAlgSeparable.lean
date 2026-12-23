module

public import QS.Lib.ParticularAlgCollapse
public import QS.Lib.ParticularAlgDependence
import Mathlib.Tactic.Ring

/-! A variable algebraic over B(c) cannot acquire invertible derivative
on the fibre c=0 when the induced derivation kills B. -/

@[expose] public section

namespace QS.ParticularAlg.EndPoint

open Polynomial

noncomputable section

variable {B E : Type} [Field B] [CharZero B] [Field E] [Algebra B E] [Algebra ℂ E]
  {A : Subalgebra ℂ E} {V : ValuationSubring E} {D : E → E}
  {R : Type} [CommRing R] [Algebra ℂ R] {q : Collapse A V D R}
  {c z : E} {u : R}

def Horizontal (B : Type) [Field B] [Algebra B E] (q : Collapse A V D R) :=
  ∀ b : B, ∃ r, Image q (algebraMap B E b) r ∧ q.δ r = 0

omit [CharZero B] in
theorem Horizontal.eval (h : Horizontal B q) (hu : Image q z u) (P : B[X]) :
    ∃ v w, Image q (aeval z P) v ∧ Image q (aeval z (derivative P)) w ∧
      q.δ v = w * q.δ u := by
  induction P using Polynomial.induction_on with
  | C b =>
    obtain ⟨r,hr,he⟩ := h b
    rw [aeval_C, derivative_C, map_zero]
    exact ⟨r,0,hr,Image.zero q, by rw [zero_mul,he]⟩
  | add p t hp ht =>
    obtain ⟨a,b,ha,hb,he⟩ := hp
    obtain ⟨r,s,hr,hs,hg⟩ := ht
    rw [map_add, map_add, map_add]
    exact ⟨_,_,ha.add hr,hb.add hs, by rw [map_add,he,hg,add_mul]⟩
  | monomial n b ih =>
    obtain ⟨a,r,ha,hr,he⟩ := ih
    rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one, map_add,
      map_mul (aeval z) _ X, map_mul (aeval z) _ X, aeval_X]
    refine ⟨_,_,ha.mul hu,(hr.mul hu).add ha, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, he]
    ring

theorem Horizontal.no_unit (h : Horizontal B q) (hu : Image q z u) (hd : IsUnit (q.δ u))
    (P : B[X]) (hp : P ≠ 0) (he : Image q (aeval z P) 0) : False := by
  generalize ht : P.natDegree = t
  induction t using Nat.strong_induction_on generalizing P with
  | ind t ih =>
    by_cases hc : derivative P = 0
    · have hc' := eq_C_of_derivative_eq_zero hc
      have h₀ : P.coeff 0 ≠ 0 := by
        intro hz
        rw [hz,map_zero] at hc'
        exact hp hc'
      rw [hc',aeval_C] at he
      have hi := (h (P.coeff 0)⁻¹).choose_spec.1
      have hz := he.mul hi
      rw [← map_mul,mul_inv_cancel₀ h₀,map_one,zero_mul] at hz
      have := hz.small rfl
      rw [map_one] at this
      exact lt_irrefl _ this
    have h₀ : P.natDegree ≠ 0 := by
      intro hz
      exact hc (by rw [eq_C_of_natDegree_eq_zero hz,derivative_C])
    obtain ⟨a,b,ha,hb,hf⟩ := h.eval hu P
    rw [ha.unique he,map_zero] at hf
    have hb₀ : b = 0 := hd.mul_right_cancel (hf.symm.trans (zero_mul _).symm)
    rw [hb₀] at hb
    exact ih _ (ht ▸ natDegree_derivative_lt h₀) _ hc hb rfl

theorem Horizontal.obstruction (h : Horizontal B q) (hu : Image q z u) (hc : Image q c 0)
    (hn : c ≠ 0) (ha : IsAlgebraic (IntermediateField.adjoin B {c}) z) :
    ¬ IsUnit (q.δ u) := by
  intro hd
  obtain ⟨P,hp,t,ht,he⟩ := specialize (A := A.toSubring)
    (fun b => (h b).choose_spec.1.mem) hc.mem hu.mem hn ha
  apply h.no_unit hu hd P hp
  rw [he]
  have h₁ : Image q t (q.proj ⟨t,ht⟩) := ⟨ht,rfl⟩
  simpa only [zero_mul] using hc.mul h₁

end

end QS.ParticularAlg.EndPoint
