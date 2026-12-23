module

public import QS.Proofs.TransverseInvOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local estimates needed for global regularity. The finite estimates include the signed leading
coefficient at a zero of K. The two types of non-linear ends can have very different speed. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]
variable {z : Jet F} {o : F → ℚ}

def AtZero (z : Jet F) (o : F → ℚ) : Prop :=
  OrdGe o (z.K * z.p) 0 ∧ OrdGe o (z.K * z.T) 0 ∧
  ∃ J : F, J ^ 2 = -1 ∧ OrdGe o (z.K*z.X - J) (o z.K) ∧
    OrdGe o (z.p - J*z.T) 0

def Finite (z : Jet F) : Prop :=
  ∀ o : F → ℚ, Over o → 0 ≤ o z.K →
    (o z.K = 0 ∧ OrdGe o z.X 0 ∧ OrdGe o z.p 0 ∧ OrdGe o z.T 0) ∨
    (0 < o z.K ∧ AtZero z o)

def Slow (z : Jet F) : Prop :=
  ∀ o : F → ℚ, Over o → o z.K < 0 →
    OrdGe o z.T 0 ∧
    ((OrdGe o z.X (-(o z.K)/2) ∧ OrdGe o (z.p-z.X) (-(o z.K)/2)) ∨
     (OrdGe o z.X (-3*(o z.K)/2) ∧ OrdGe o (z.p-z.X) (o z.K/2)))

theorem Over.recip (ho : Over o) (h : Rates z) : o z.r = -o z.K := by
  have e := ho.mul _ _ (left_ne_zero_of_mul_eq_one h.unit) (right_ne_zero_of_mul_eq_one h.unit)
  rw [h.unit,ho.one] at e
  linarith

theorem Over.mul0 {u v : F} (ho : Over o) (a : OrdGe o u 0) (b : OrdGe o v 0) :
    OrdGe o (u*v) 0 := by simpa using ho.ge_mul a b

theorem Over.sq0 {u : F} (ho : Over o) (a : OrdGe o u 0) :
    OrdGe o (u^2) 0 := by simpa using ho.ge_pow a 2

theorem Over.imaginary_order (ho : Over o) {J : F} (hj : J ^ 2 = -1) : o J = 0 := by
  have j0 : J ≠ 0 := fun h => by rw [h] at hj; simp at hj
  have p := ho.pow j0 2
  rw [hj,ho.neg_one] at p
  norm_num at p
  linarith

theorem AtZero.X (hz : AtZero z o) (ho : Over o) (hk : 0 ≤ o z.K) :
    OrdGe o (z.K*z.X) 0 := by
  obtain ⟨J,hj,hx,_⟩ := hz.2.2
  simpa using ho.ge_add (hx.mono hk) (OrdGe.of_eq (ho.imaginary_order hj))

theorem AtZero.bounded (hz : AtZero z o) (ho : Over o) (hk : 0 ≤ o z.K)
    (h : Rates z) : OrdGe o z.rad 0 ∧ OrdGe o z.mom 0 := by
  have X := hz.X ho hk
  obtain ⟨hp,_,J,hj,hx,hp'⟩ := hz
  have j := OrdGe.of_eq (ho.imaginary_order hj)
  have r := OrdGe.of_eq (ho.recip h)
  constructor
  · have eq : z.rad = (z.K*z.X-J)*(z.K*z.X+J)*z.r := by
      rw [Jet.rad]
      linear_combination z.r*hj - z.K*z.X^2 * h.unit
    rw [eq]
    exact (ho.ge_mul (ho.ge_mul hx (ho.ge_add X j)) r).mono (by linarith)
  · have eq : z.mom = (z.K*z.X-J)*(z.K*z.p)*z.r + J*(z.p-J*z.T) := by
      rw [Jet.mom]
      linear_combination z.T*hj - (z.K*z.X-J)*z.p * h.unit
    rw [eq]
    exact ho.ge_add ((ho.ge_mul (ho.ge_mul hx hp) r).mono (by linarith)) (ho.mul0 j hp')

theorem Finite.scaled (hf : Finite z) (ho : Over o) (hk : 0 ≤ o z.K) :
    OrdGe o (z.K*z.X) 0 ∧ OrdGe o (z.K*z.p) 0 ∧ OrdGe o (z.K*z.T) 0 := by
  rcases hf o ho hk with ⟨_,x,p,t⟩|⟨_,hz⟩
  · exact ⟨ho.mul0 (Or.inr hk) x, ho.mul0 (Or.inr hk) p, ho.mul0 (Or.inr hk) t⟩
  · exact ⟨hz.X ho hk,hz.1,hz.2.1⟩

theorem Finite.bounded (hf : Finite z) (ho : Over o) (hk : 0 ≤ o z.K) (h : Rates z) :
    OrdGe o z.rad 0 ∧ OrdGe o z.mom 0 := by
  rcases hf o ho hk with ⟨e,x,p,t⟩|⟨_,hz⟩
  · have r : OrdGe o z.r 0 := OrdGe.of_eq (by rw [ho.recip h, e, neg_zero])
    have k : OrdGe o z.K 0 := Or.inr hk
    exact ⟨ho.ge_add (ho.mul0 k (ho.sq0 x)) r, ho.ge_add (ho.mul0 (ho.mul0 k x) p) t⟩
  · exact hz.bounded ho hk h

theorem Slow.bounded (hs : Slow z) (ho : Over o) (hk : o z.K < 0) (h : Rates z) :
    OrdGe o z.rad 0 ∧ OrdGe o z.mom 0 := by
  have k : OrdGe o z.K (o z.K) := Or.inr le_rfl
  have r : OrdGe o z.r 0 := (OrdGe.of_eq (ho.recip h)).mono (by linarith)
  obtain ⟨t,hx⟩ := hs o ho hk
  suffices hxp : OrdGe o (z.K*z.X^2) 0 ∧ OrdGe o (z.K*z.X*(z.p-z.X)) 0 by
    have eq : z.mom = z.K*z.X*(z.p-z.X) + z.K*z.X^2 + z.T := by rw [Jet.mom]; ring
    rw [eq]
    exact ⟨ho.ge_add hxp.1 r, ho.ge_add (ho.ge_add hxp.2 hxp.1) t⟩
  rcases hx with ⟨x,l⟩|⟨x,l⟩ <;>
    exact ⟨(ho.ge_mul k (ho.ge_pow x 2)).mono (by norm_num; linarith),
      (ho.ge_mul (ho.ge_mul k x) l).mono (by linarith)⟩

theorem Slow.regular (hs : Slow z) (hf : Finite z) (h : Rates z) :
    Regular z.rad ∧ Regular z.mom := by
  have all : ∀ o : F → ℚ, Over o → OrdGe o z.rad 0 ∧ OrdGe o z.mom 0 := by
    intro o ho
    rcases le_or_gt 0 (o z.K) with hk|hk
    · exact hf.bounded ho hk h
    · exact hs.bounded ho hk h
  exact ⟨fun o ho => (all o ho).1, fun o ho => (all o ho).2⟩

end

end QS.RankTransverse.V
