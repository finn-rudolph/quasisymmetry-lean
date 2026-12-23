module

public import QS.Proofs.TransverseAlgImage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Compute a first variation by multiplying two differences. The reference polynomial need only
agree modulo W. No coefficient field in the valuation ring is needed. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Conic

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {R : Type} [Field R] [CharZero R] [Algebra ℝ R]
variable {P : QS.MixedArc.Germ F} {E : R → R} {ψ : regular P →ₐ[ℝ] R} {σ : Reduction ψ E}

structure Scale (σ : Reduction ψ E) where
  p : F
  W : F
  c : R
  pn : p ≠ 0
  wn : W ≠ 0
  small : Image σ W 0
  inv : Image σ (1/p/W) c

/-- For a of degree n record the residue b of the reference u and
the first variation x of a/pⁿ around u. -/
structure Slice (l : Scale σ) (n : ℕ) (a u : F) (b x : R) : Prop where
  ref : Image σ u b
  diff : Image σ ((a/l.p^n-u)/l.W) x

namespace Slice

variable {l : Scale σ} {n m : ℕ} {a d u v : F} {b e x y : R}

theorem zero (σ : Reduction ψ E) : Image σ 0 0 := Image.small σ (P.zero _)

theorem val (h : Slice l n a u b x) : Image σ (a/l.p^n) b := by
  refine (h.ref.add (l.small.mul h.diff)).replace ?_ (by simp)
  rw [mul_div_cancel₀ _ l.wn,add_sub_cancel]

theorem const (l : Scale σ) (h : Image σ a x) : Slice l 0 a a x 0 := by
  refine ⟨h,?_⟩
  simp only [pow_zero,div_one,sub_self,zero_div]
  exact zero σ

theorem num (l : Scale σ) (i : ℕ) [i.AtLeastTwo] :
    Slice l 0 (OfNat.ofNat i) (OfNat.ofNat i) (OfNat.ofNat i) 0 := const l (Image.num σ i)

theorem one (l : Scale σ) : Slice l 0 1 1 1 0 := const l (Image.one σ)

theorem real (l : Scale σ) (r : ℝ) :
    Slice l 0 (algebraMap ℝ F r) (algebraMap ℝ F r) (algebraMap ℝ R r) 0 :=
  const l (Image.real σ r)

theorem replace (h : Slice l n a u b x) (ha : a = d) (hu : u = v) (hb : b = e) (hx : x = y) :
    Slice l n d v e y := ha ▸ hu ▸ hb ▸ hx ▸ h

theorem neg (h : Slice l n a u b x) : Slice l n (-a) (-u) (-b) (-x) := by
  refine ⟨h.ref.neg,h.diff.neg.replace ?_ rfl⟩
  ring

theorem frac (h : Slice l n a u b x) (i : ℕ) [i.AtLeastTwo] :
    Slice l n (a/OfNat.ofNat i) (u/OfNat.ofNat i) (b/OfNat.ofNat i) (x/OfNat.ofNat i) := by
  refine ⟨h.ref.frac i,(h.diff.frac i).replace ?_ rfl⟩
  ring

theorem add (h : Slice l n a u b x) (f : Slice l n d v e y) :
    Slice l n (a+d) (u+v) (b+e) (x+y) := by
  refine ⟨h.ref.add f.ref,(h.diff.add f.diff).replace ?_ rfl⟩
  ring

theorem mul (h : Slice l n a u b x) (f : Slice l m d v e y) :
    Slice l (n+m) (a*d) (u*v) (b*e) (x*e+b*y) := by
  refine ⟨h.ref.mul f.ref,((h.diff.mul f.val).add (h.ref.mul f.diff)).replace ?_ rfl⟩
  rw [pow_add]
  <;> simp only [div_eq_mul_inv,mul_inv_rev]
  <;> ring

theorem power (h : Slice l n a u b x) (i : ℕ) :
    Slice l (n*(i+1)) (a^(i+1)) (u^(i+1)) (b^(i+1)) (((i:R)+1)*b^i*x) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [Nat.mul_succ]
    exact (ih.mul h).replace (pow_succ _ _).symm (pow_succ _ _).symm (pow_succ _ _).symm
      (by rw [pow_succ,Nat.cast_succ]; ring)

theorem pad (h : Slice l n a u b x) : Slice l (n+1) a 0 0 (b*l.c) := by
  refine ⟨zero σ,(h.val.mul l.inv).replace ?_ rfl⟩
  rw [pow_succ]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem drop (h : Slice l n a u b x) (i : ℕ) : Slice l (n+2+i) a 0 0 0 := by
  induction i with
  | zero => simpa only [zero_mul] using h.pad.pad
  | succ i ih => simpa only [zero_mul,Nat.add_assoc] using ih.pad

theorem left (h : Slice l n a 0 0 0) (f : Slice l n d v e y) :
    Slice l n (a+d) v e y := by simpa only [zero_add] using h.add f

theorem right (h : Slice l n a u b x) (f : Slice l n d 0 0 0) :
    Slice l n (a+d) u b x := by simpa only [add_zero] using h.add f

end Slice

end Fast.Conic

end

end QS.RankTransverse.V
