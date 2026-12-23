module

public import QS.Proofs.TransverseAlgImage
public import QS.Proofs.TransverseAlgProjective
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Leading homogeneous weights in a projective chart. The residue has no differential structure
imposed by the disk. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Projective

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {R : Type} [Field R] [CharZero R] [Algebra ℝ R]
variable {v : QS.MixedArc.Place F} {z : Jet F} {J : F}

def passive (v : QS.MixedArc.Place F) : QS.MixedArc.Germ F :=
  ⟨v,⊤,fun _ => 0,⟨by simp,by simp,by simp⟩,by simp,fun _ _ => v.zero _⟩

variable {E : R → R} {ψ : regular (passive v) →ₐ[ℝ] R} {σ : Reduction ψ E}

theorem vanish {u : F} {x : R} (h : Image σ u x) (e : x = 0) : v.Small u 0 :=
  h.reg.bd.cases.resolve_right fun p => h.ne p e

theorem unit {u : F} {x : R} (h : Image σ u x) (e : x ≠ 0) : v.Exact u 0 :=
  h.reg.bd.cases.resolve_left fun p => e (h.vanish p)

structure Top (σ : Reduction ψ E) (p : F) (n : ℕ) (x : F) (y : R) : Prop where
  value : Image σ (x/p^n) y

namespace Top

variable {p a b : F} {n m : ℕ} {x y : R}

theorem const (p : F) (h : Image σ a x) : Top σ p 0 a x :=
  ⟨by rw [pow_zero,div_one]; exact h⟩

theorem real (σ : Reduction ψ E) (p : F) (c : ℝ) :
    Top σ p 0 (algebraMap ℝ F c) (algebraMap ℝ R c) := const p (Image.real σ c)

theorem one (σ : Reduction ψ E) (p : F) : Top σ p 0 1 1 := const p (Image.one σ)

theorem num (σ : Reduction ψ E) (p : F) (k : ℕ) [k.AtLeastTwo] :
    Top σ p 0 (OfNat.ofNat k) (OfNat.ofNat k) := const p (Image.num σ k)

theorem replace (f : Top σ p n a x) (ha : a = b) (hx : x = y) : Top σ p n b y :=
  ha ▸ hx ▸ f

theorem add (h : Top σ p n a x) (g : Top σ p n b y) :
    Top σ p n (a+b) (x+y) :=
  ⟨(h.value.add g.value).replace (add_div _ _ _).symm rfl⟩

theorem neg (h : Top σ p n a x) : Top σ p n (-a) (-x) :=
  ⟨h.value.neg.replace (neg_div _ _).symm rfl⟩

theorem frac (h : Top σ p n a x) (k : ℕ) [k.AtLeastTwo] :
    Top σ p n (a/OfNat.ofNat k) (x/OfNat.ofNat k) :=
  ⟨(h.value.frac k).replace (by ring) rfl⟩

theorem mul (h : Top σ p n a x) (g : Top σ p m b y) :
    Top σ p (n+m) (a*b) (x*y) :=
  ⟨(h.value.mul g.value).replace (by rw [div_mul_div_comm,pow_add]) rfl⟩

theorem pow (h : Top σ p n a x) (i : ℕ) : Top σ p (n*i) (a^i) (x^i) := by
  induction i with
  | zero => simp only [pow_zero,Nat.mul_zero]; exact one _ _
  | succ i ih =>
    rw [Nat.mul_succ,pow_succ,pow_succ]
    exact ih.mul h

theorem up (h : Top σ p n a x) (d : Image σ (1/p) 0) :
    Top σ p (n+1) a 0 :=
  ⟨(h.value.mul d).replace (by rw [div_mul_div_comm,pow_succ,mul_one]) (mul_zero _)⟩

theorem drop (h : Top σ p n a x) (d : Image σ (1/p) 0) (k : ℕ) :
    Top σ p (n+1+k) a 0 := by
  induction k with
  | zero => exact h.up d
  | succ k ih => simpa only [Nat.add_assoc] using ih.up d

theorem left (h : Top σ p n a 0) (g : Top σ p n b y) : Top σ p n (a+b) y := by
  simpa only [zero_add] using h.add g

theorem right (h : Top σ p n a x) (g : Top σ p n b 0) : Top σ p n (a+b) x := by
  simpa only [add_zero] using h.add g

end Top

end Fast.Projective

end

end QS.RankTransverse.V
