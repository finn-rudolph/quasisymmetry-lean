module

public import QS.Proofs.TransverseInvFalling
public import QS.Proofs.TransverseInvUnit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At an isotropic pole choose the growing signed component. Only one sign ever needs to be used
at a given place. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F : Type*} [Field F] [Algebra ℝ F] [CharZero F]
variable {z : Jet F} {o : F → ℚ} {J u : F} {θ σ : ℚ}

def Jet.plus (z : Jet F) (I : F) := z.p + I*z.T
def Jet.minus (z : Jet F) (I : F) := z.p - I*z.T

theorem Jet.split_G (z : Jet F) {I : F} (h : I^2 = -1) : z.plus I * z.minus I = z.G := by
  rw [Jet.plus,Jet.minus,Jet.G]
  linear_combination -z.T^2*h

structure Signed (z : Jet F) (o : F → ℚ) (J I : F) : Prop where
  imag : I^2 = -1
  mem : I ∈ z.curve J
  pole : o z.p < 0
  p : z.p ≠ 0
  spin : z.G ≠ 0
  regular : 0 ≤ o z.G
  plus : o (z.plus I) = o z.p

variable {I : F}

theorem Signed.a (w : Signed z o J I) : z.plus I ≠ 0 :=
  left_ne_zero_of_mul ((z.split_G w.imag).symm ▸ w.spin)

theorem Signed.b (w : Signed z o J I) : z.minus I ≠ 0 :=
  right_ne_zero_of_mul ((z.split_G w.imag).symm ▸ w.spin)

theorem Signed.minus (w : Signed z o J I) (v : Over o) : o (z.minus I) = o z.G - o z.p := by
  rw [← z.split_G w.imag,v.mul _ _ w.a w.b,w.plus]
  ring

theorem Signed.small (w : Signed z o J I) (v : Over o) : 0 < o (z.minus I) := by
  rw [w.minus v]
  linarith [w.regular,w.pole]

namespace PlaceData

variable (h : PlaceData z o J u θ σ)
include h

theorem signed (hg : OrdGe o z.G 0) (n : z.p ≠ 0) (hp : o z.p < 0) : ∃ I, Signed z o J I := by
  have v := h.over
  have reg := hg.resolve_left h.spin
  have p : OrdGe o z.p (o z.p) := Or.inr le_rfl
  have t := v.components (hg.mono (by linarith : 2*o z.p ≤ 0)) p le_rfl
  have j := v.times (OrdGe.of_eq (v.imaginary_order h.imag)) t
  have nz : z.plus J*z.minus J ≠ 0 := (z.split_G h.imag).symm ▸ h.spin
  have a : o z.p ≤ o (z.plus J) := (v.ge_add p j).resolve_left (left_ne_zero_of_mul nz)
  have b : o z.p ≤ o (z.minus J) := (v.ge_sub p j).resolve_left (right_ne_zero_of_mul nz)
  rcases a.eq_or_lt with e|e
  · exact ⟨J,h.imag,h.i,hp,n,h.spin,reg,e.symm⟩
  rcases b.eq_or_lt with f|f
  · refine ⟨-J,by rw [neg_sq,h.imag],neg_mem h.i,hp,n,h.spin,reg,?_⟩
    rw [Jet.plus,neg_mul,← sub_eq_add_neg]
    exact f.symm
  have x : Higher o (z.plus J) (o z.p) := ⟨_,e,Or.inr le_rfl⟩
  have y : Higher o (z.minus J) (o z.p) := ⟨_,f,Or.inr le_rfl⟩
  have c := x.add v y
  rw [show z.plus J+z.minus J = 2*z.p by rw [Jet.plus,Jet.minus]; ring] at c
  have q := c.lt (mul_ne_zero two_ne_zero n)
  rw [v.mul _ _ two_ne_zero n,v.numOrd 2,zero_add] at q
  exact (lt_irrefl _ q).elim

theorem jet_minus (w : Signed z o J I) (i : ℕ) :
    Higher o (z.jet u⁻¹ (z.minus I) i - (falling (o z.G - o z.p) θ i : F)) 0 := by
  simpa only [w.minus h.over] using h.jet_initial (x := z.minus I) (sub_mem h.p (mul_mem w.mem h.T)) w.b i

end PlaceData

end

end QS.RankTransverse.V
