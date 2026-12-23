module

public import QS.Proofs.TransverseInvPlaceData
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Leading terms of arbitrary derivatives. The power rule need only hold on the function field.
In particular the logarithmic factor u need not belong to that field. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F : Type*} [Field F] [Algebra ℝ F] [CharZero F]
variable {z : Jet F} {o : F → ℚ} {J u : F} {θ σ : ℚ}

def Higher (o : F → ℚ) (x : F) (q : ℚ) : Prop := ∃ r : ℚ, q < r ∧ OrdGe o x r

theorem Higher.zero (o : F → ℚ) (q : ℚ) : Higher o 0 q :=
  ⟨q+1,by linarith,OrdGe.zero _⟩

variable {x y : F} {a b : ℚ}

theorem Higher.ge (h : Higher o x a) : OrdGe o x a := by
  obtain ⟨_,p,w⟩ := h
  exact w.mono p.le

theorem Higher.lt (h : Higher o x a) (hn : x ≠ 0) : a < o x := by
  obtain ⟨_,p,w⟩ := h
  exact p.trans_le (w.resolve_left hn)

theorem Higher.add (h : Higher o x a) (v : Over o) (g : Higher o y a) : Higher o (x+y) a := by
  obtain ⟨q,p,w⟩ := h
  obtain ⟨r,s,t⟩ := g
  exact ⟨min q r,lt_min p s,v.ge_add (w.mono (min_le_left _ _)) (t.mono (min_le_right _ _))⟩

theorem Higher.mul (h : Higher o x a) (v : Over o) (g : OrdGe o y b) :
    Higher o (x*y) (a+b) := by
  obtain ⟨q,p,w⟩ := h
  exact ⟨q+b,by linarith,v.ge_mul w g⟩

theorem Higher.divide (h : Higher o x a) (v : Over o) (n : y ≠ 0) :
    Higher o (x/y) (a-o y) := by
  obtain ⟨q,p,w⟩ := h
  exact ⟨q-o y,by linarith,v.ge_div w n⟩

theorem Over.rational (v : Over o) (a : ℚ) : OrdGe o (a:F) 0 := by
  simpa using v.ge (a:ℝ)

/-- Coefficient after i applications of the place power rule. -/
def falling (a θ : ℚ) : ℕ → ℚ
  | 0 => 1
  | i+1 => (a-i*θ)*falling a θ i

def Jet.jet (z : Jet F) (H x : F) (i : ℕ) : F := H^i * z.D^[i] x / x

namespace PlaceData

variable (p : PlaceData z o J u θ σ)
include p

theorem tilt_ord : o u⁻¹ = θ := by rw [p.over.inv p.u_ne,p.u_ord,neg_neg]

theorem first (hx : x ∈ z.curve J) (ha : OrdGe o x a) :
    Higher o (u⁻¹*z.D x - (a:F)*x) a := by
  have v := p.over
  by_cases n : x = 0
  · rw [n,p.flow.der.zero,mul_zero,mul_zero,sub_zero]
    exact Higher.zero _ _
  have w : OrdGe o u⁻¹ θ := OrdGe.of_eq p.tilt_ord
  rcases (ha.resolve_left n).eq_or_lt with e|e
  · subst a
    have d := v.ge_mul w (p.rule x hx n)
    rw [mul_sub,← mul_assoc,mul_comm (u⁻¹) ((o x:F)*u),mul_assoc (o x:F) u u⁻¹,mul_inv_cancel₀ p.u_ne,mul_one] at d
    exact ⟨_,by linarith [p.sigma_pos],d⟩
  · have g : OrdGe o x (o x) := Or.inr le_rfl
    exact ⟨_,e,v.ge_sub ((v.ge_mul w (p.lower hx g)).mono (by linarith))
      ((v.ge_mul (v.rational a) g).mono (by linarith))⟩

theorem jet_lead (hx : x ∈ z.curve J) (ha : OrdGe o x a) (i : ℕ) :
    z.D^[i] x ∈ z.curve J ∧ OrdGe o (z.D^[i] x) (a-i*θ) ∧
    Higher o ((u⁻¹)^i*z.D^[i] x - (falling a θ i : F)*x) a := by
  induction i with
  | zero =>
    simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,sub_zero,pow_zero,
      falling,Rat.cast_one,one_mul,sub_self]
    exact ⟨hx,ha,Higher.zero _ _⟩
  | succ i ih =>
    obtain ⟨hm,hg,hi⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨p.closed _ hm,(p.lower hm hg).mono (by push_cast; linarith),?_⟩
    have one := (p.first hm hg).mul p.over (p.over.ge_pow (OrdGe.of_eq p.tilt_ord) i)
    have two := hi.mul p.over (p.over.rational (a-i*θ))
    rw [show a-(i:ℚ)*θ+i*θ = a by ring] at one
    rw [add_zero] at two
    have sum := one.add p.over two
    convert sum using 1
    rw [falling,Rat.cast_mul]
    ring

theorem jet_initial (hx : x ∈ z.curve J) (n : x ≠ 0) (i : ℕ) :
    Higher o (z.jet u⁻¹ x i - (falling (o x) θ i : F)) 0 := by
  have w := ((p.jet_lead hx (Or.inr le_rfl) i).2.2).divide p.over n
  rw [sub_div,mul_div_cancel_right₀ _ n,sub_self] at w
  exact w

end PlaceData

end

end QS.RankTransverse.V
