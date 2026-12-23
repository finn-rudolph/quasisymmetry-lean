module

public import QS.Proofs.TransverseAlgLaws
public import QS.Proofs.TransverseAlgImage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Transport a polynomial of given weight across a second residue map. Its coefficients have a
common extra scale B. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

namespace Boundary

open QS.MixedArc QS.RankMixed.MixedArc Specialize Tilt Equal

universe u
variable {F : Type u} [Field F] [CharZero F] [Algebra ℝ F]
variable {R : Type u} [Field R] [CharZero R] [Algebra ℝ R]
variable {P : QS.MixedArc.Germ F} {E : R → R} {ψ : regular P →ₐ[ℝ] R}
variable {σ : Reduction ψ E}

def Term (σ : Reduction ψ E) (L : F) (n : ℕ) (a : F) (b : R) :=
  Image σ (a/L^n) b

def Block (σ : Reduction ψ E) (L B : F) (n : ℕ) (a : F) (b : R) :=
  Term σ L n (a/B) b

variable {a b L B : F} {c d : R} {m n : ℕ}

namespace Term

theorem one (σ : Reduction ψ E) (L : F) : Term σ L 0 1 1 := by
  simpa only [Term,pow_zero,div_one] using Image.one σ

theorem num (σ : Reduction ψ E) (L : F) (i : ℕ) [i.AtLeastTwo] :
    Term σ L 0 (OfNat.ofNat i) (OfNat.ofNat i) := by
  simpa only [Term,pow_zero,div_one] using Image.num σ i

theorem neg (h : Term σ L m a c) : Term σ L m (-a) (-c) :=
  (Image.neg h).replace (by rw [neg_div]) rfl

theorem frac (h : Term σ L m a c) (i : ℕ) [i.AtLeastTwo] :
    Term σ L m (a/OfNat.ofNat i) (c/OfNat.ofNat i) :=
  (Image.frac h i).replace (by rw [div_right_comm]) rfl

theorem add (h : Term σ L m a c) (q : Term σ L m b d) : Term σ L m (a+b) (c+d) :=
  (Image.add h q).replace (by rw [add_div]) rfl

theorem mul (h : Term σ L m a c) (q : Term σ L n b d) : Term σ L (m+n) (a*b) (c*d) :=
  (Image.mul h q).replace (by rw [pow_add,div_mul_div_comm]) rfl

theorem pow (h : Term σ L m a c) (i : ℕ) : Term σ L (m*i) (a^i) (c^i) := by
  induction i with
  | zero => simpa using (one σ L)
  | succ i ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul h

end Term

namespace Block

theorem add (h : Block σ L B m a c) (q : Block σ L B m b d) : Block σ L B m (a+b) (c+d) := by
  unfold Block
  rw [add_div]
  exact Term.add h q

theorem mul (h : Block σ L B m a c) (q : Term σ L n b d) : Block σ L B (m+n) (a*b) (c*d) := by
  unfold Block
  rw [mul_div_right_comm]
  exact Term.mul h q

theorem zero (h : Block σ L B m a c) (e : a = 0) : c = 0 := by
  have t : Image σ (a/B/L^m) c := h
  rw [e,zero_div,zero_div] at t
  exact t.val.symm.trans σ.zero

end Block

end Boundary

end

end QS.RankTransverse.V
