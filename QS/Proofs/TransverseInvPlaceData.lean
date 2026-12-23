module

public import QS.Proofs.TransverseInvCurve
public import QS.Proofs.TransverseInvBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At a place where the seven generators have nonzero order, retain the uniform power rule and
derive the logarithmic speed and the signed angular bound. No embedding of a completion is
assumed. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F : Type*} [Field F] [Algebra ℝ F] [CharZero F]
variable {z : Jet F} {o : F → ℚ} {J u : F} {θ σ : ℚ}

structure PlaceData (z : Jet F) (o : F → ℚ) (J u : F) (θ σ : ℚ) : Prop
    extends IsPowerRule o z.D (z.curve J) u θ σ where
  over : Over o
  imag : J^2 = -1
  flow : Flow z
  moving : z.D z.K ≠ 0
  spin : z.G ≠ 0

def Jet.cross (z : Jet F) : F := z.T*z.D z.p - z.p*z.D z.T

theorem Over.num (ho : Over o) (n : ℕ) [n.AtLeastTwo] :
    OrdGe o (OfNat.ofNat n : F) 0 := by simpa only [map_ofNat] using ho.ge (OfNat.ofNat n : ℝ)

theorem Over.numOrd (ho : Over o) (n : ℕ) [n.AtLeastTwo] :
    o (OfNat.ofNat n : F) = 0 := by
  simpa only [map_ofNat] using ho.base (OfNat.ofNat n : ℝ) (OfNat.ofNat_ne_zero _)

theorem Over.sqrt {x : F} {q : ℚ} (ho : Over o) (hx : OrdGe o (x^2) (2*q)) :
    OrdGe o x q := by
  by_cases hz : x = 0
  · exact Or.inl hz
  have h := hx.resolve_left (pow_ne_zero _ hz)
  rw [ho.pow hz] at h
  norm_num at h
  exact Or.inr (by linarith)

namespace PlaceData

variable (h : PlaceData z o J u θ σ)
include h

theorem lower {x : F} {q : ℚ} (hx : x ∈ z.curve J) (hb : OrdGe o x q) :
    OrdGe o (z.D x) (q-θ) :=
  h.toIsPowerRule.ordGe_deriv h.over.toIsOrder (h.over.complex h.imag) h.flow.der.zero hx hb

theorem leading {x : F} (hx : x ∈ z.curve J) (hn : x ≠ 0) (ho : o x ≠ 0) :
    z.D x ≠ 0 ∧ o (z.D x) = o x - θ :=
  h.toIsPowerRule.ord_deriv h.over.toIsOrder (h.over.complex h.imag) hx hn ho

theorem K : z.K ∈ z.curve J := IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states])
theorem X : z.X ∈ z.curve J := IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states])
theorem p : z.p ∈ z.curve J := IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states])
theorem T : z.T ∈ z.curve J := IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states])
theorem i : J ∈ z.curve J := IntermediateField.subset_adjoin ℝ _ (by simp)
theorem G : z.G ∈ z.curve J := add_mem (pow_mem h.p 2) (pow_mem h.T 2)

theorem speed : z.p-z.X ≠ 0 ∧ o (z.D z.K) = o z.K + o (z.p-z.X) := by
  have e := h.flow.dK
  have l : z.p-z.X ≠ 0 := fun hl => h.moving (by rw [e,hl,mul_zero])
  have k := left_ne_zero_of_mul_eq_one h.flow.unit
  refine ⟨l,?_⟩
  rw [e,h.over.mul _ _ (mul_ne_zero two_ne_zero k) l,h.over.mul _ _ two_ne_zero k,
    h.over.numOrd 2,zero_add]

theorem speed_order (hk : o z.K ≠ 0) : o (z.p-z.X) = -θ := by
  have q := (h.leading h.K (left_ne_zero_of_mul_eq_one h.flow.unit) hk).2
  linarith [h.speed.2]

theorem speed_unit (hk : o z.K = 0) : OrdGe o (z.p-z.X) (-θ+σ) := by
  have q := (h.toIsPowerRule.ordGe_deriv_unit h.K
    (left_ne_zero_of_mul_eq_one h.flow.unit) hk).resolve_left h.moving
  exact Or.inr (by linarith [h.speed.2])

theorem angular : OrdGe o z.cross (o z.G - θ) := by
  let a := z.p+J*z.T
  let b := z.p-J*z.T
  have j := h.imag
  have g : a*b = z.G := by dsimp [a,b,Jet.G]; linear_combination -z.T^2*j
  have nz : a*b ≠ 0 := g.symm ▸ h.spin
  have a0 := left_ne_zero_of_mul nz
  have b0 := right_ne_zero_of_mul nz
  have ha : a ∈ z.curve J := add_mem h.p (mul_mem h.i h.T)
  have hb : b ∈ z.curve J := sub_mem h.p (mul_mem h.i h.T)
  have va : OrdGe o a (o a) := Or.inr le_rfl
  have vb : OrdGe o b (o b) := Or.inr le_rfl
  have eq : z.cross = (a*z.D b - b*z.D a) * (-J) / 2 := by
    dsimp [a,b,Jet.cross]
    rw [h.flow.der.add,h.flow.der.sub,h.flow.der.mul J,
        h.flow.der.deriv_eq_zero_of_sq_eq_neg_one j]
    linear_combination (z.T*z.D z.p - z.p*z.D z.T)*j
  rw [eq,← g,h.over.mul a b a0 b0]
  have x := h.over.ge_mul va (h.lower hb vb)
  have y := h.over.ge_mul vb (h.lower ha va)
  have m := h.over.ge_sub x (y.mono (by linarith))
  have v := h.over.ge_mul m (h.over.ge_neg (OrdGe.of_eq (h.over.imaginary_order j)))
  exact (h.over.ge_div v two_ne_zero).mono (by rw [h.over.numOrd 2]; linarith)

end PlaceData

end

end QS.RankTransverse.V
