module

public import QS.Proofs.PlaceSpinLiftExpansion
public import QS.Lib.ParticularPlaceReduce
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Symbolic forms for the four columns. We use the integer formulae and packed polynomial checker
of `ParticularPlaceReduce`. Zeros in the off-diagonal columns are common, so drop products by
a literal zero. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet

open Formula Cert Face
open scoped LaurentSeries WithZero

abbrev J := Four Formula

namespace J

def sum : Formula → Formula → Formula
  | .c 0, e => e
  | e, .c 0 => e
  | e, f => .add e f

def prod : Formula → Formula → Formula
  | .c 0, _ | _, .c 0 => .c 0
  | .c 1, e | e, .c 1 => e
  | e, f => .mul e f

def const (a : Formula) : J := ⟨a,.c 0,.c 0,.c 0⟩
def plus (X Y : J) : J :=
  ⟨sum X.a Y.a,sum X.b Y.b,sum X.c Y.c,sum X.d Y.d⟩
def times (M N : Formula) (X Y : J) : J :=
  ⟨prod X.a Y.a,sum (prod X.a Y.b) (prod X.b Y.a),
   sum (sum (prod X.a Y.c) (prod X.b Y.b)) (prod X.c Y.a),
   sum (sum (sum (prod X.a Y.d) (prod X.d Y.a)) (prod M (prod X.b Y.b)))
     (prod N (sum (prod X.b Y.c) (prod X.c Y.b)))⟩
def eul (R : Formula) (X : J) : J :=
  ⟨.c 0,X.b,prod (.c 2) X.c,prod R X.d⟩

noncomputable section

def atC (p : ℕ → ℂ) (X : J) : Four ℂ :=
  ⟨X.a.val p,X.b.val p,X.c.val p,X.d.val p⟩

theorem val_sum (p : ℕ → ℂ) (a b : Formula) : (sum a b).val p = a.val p + b.val p := by
  unfold sum; split <;> simp [val]

theorem val_prod (p : ℕ → ℂ) (a b : Formula) : (prod a b).val p = a.val p * b.val p := by
  unfold prod; split <;> simp [val]

theorem val_const (p : ℕ → ℂ) (a : Formula) : atC p (const a) = Four.scalar (a.val p) := by
  simp [atC,const,Four.scalar,val]

theorem val_plus (p : ℕ → ℂ) (X Y : J) :
    atC p (plus X Y) = Four.plus (atC p X) (atC p Y) := by
  simp only [atC,plus,Four.plus,val_sum]

theorem val_times (p : ℕ → ℂ) (M N : Formula) (X Y : J) :
    atC p (times M N X Y) = Four.times (M.val p) (N.val p) (atC p X) (atC p Y) := by
  simp only [atC,times,Four.times,val_sum,val_prod]

theorem val_eul (p : ℕ → ℂ) (R : Formula) (X : J) :
    atC p (eul R X) = Four.eul (R.val p) (atC p X) := by
  norm_num [atC,eul,Four.eul,val_prod,val]

end
end J

structure Spec where
  M : Formula
  N : Formula
  R : Formula
  Z : J

namespace Spec

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k z f u w : F} {h : Curve F k} {p : ℕ → ℂ}
  {S : Spec} {a b : F} {X Y : J}

noncomputable section

/-- Only these rules for the column map are used in transferring rows. -/
structure Action (h : Curve F k) (z : F) (S : Spec) (p : ℕ → ℂ)
    (A : F → Four ℂ → Prop) : Prop where
  const : ∀ a : ℂ, A (algebraMap ℂ F a) (Four.scalar a)
  plus : ∀ {a b X Y}, A a X → A b Y → A (a+b) (X.plus Y)
  times : ∀ {a b X Y}, A a X → A b Y →
    A (a*b) (Four.times (S.M.val p) (S.N.val p) X Y)
  eul : ∀ {a X}, A a X → A (E h z a) (Four.eul (S.R.val p) X)
  last : ∀ {X : Four ℂ}, A 0 X → X.d = 0
  param : A z (J.atC p S.Z)

theorem action (l : Frame h v z u w f (S.M.val p) (S.N.val p) (S.R.val p))
    (hz : Rep v u w f z (J.atC p S.Z)) : Action h z S p (Rep v u w f) where
  const := l.const
  plus := Rep.add
  times := Rep.mul l
  eul := Rep.euler l
  last := fun he => he.last l (by rw [map_zero]; exact l.fp)
  param := hz

def mul (S : Spec) := J.times S.M S.N

def pow (S : Spec) (X : J) : ℕ → J
  | 0 => J.const (.c 1)
  | j+1 => S.mul (S.pow X j) X

def mon (S : Spec) (σ : ℕ → J) (m : ℕ) : ℕ → J
  | 0 => J.const (.c 1)
  | i+1 => if digit m i = 0 then S.mon σ m i else
      S.mul (S.mon σ m i) (S.pow (σ i) (digit m i))

/-- The extra power of z accounts for terms of lower weight. -/
def term (S : Spec) (σ : ℕ → J) (W : ℕ → ℤ) (D : ℤ) (e : ℤ × ℕ) : J :=
  let j := (D - deg W e.2).toNat
  if 3 < j then J.const (.c 0) else
    S.mul (J.const (.c e.1)) (S.mul (S.pow S.Z j) (S.mon σ e.2 48))

def row (S : Spec) (σ : ℕ → J) (W : ℕ → ℤ) (D : ℤ) : CPoly → Formula
  | [] => .c 0
  | e :: l => J.sum (S.term σ W D e).d (S.row σ W D l)

def goodRow (W : ℕ → ℤ) (D : ℤ) (P : CPoly) :=
  P.all (fun e => decide (e.2 < 256 ^ 48 ∧ deg W e.2 ≤ D))

namespace Action

variable {A : F → Four ℂ → Prop}
variable (l : Action h z S p A)

include l

theorem num (n : ℤ) : A (n : F) (J.atC p (J.const (.c n))) := by
  rw [J.val_const,val]
  simpa only [map_intCast] using l.const (n : ℂ)

theorem add (ha : A a (J.atC p X)) (hb : A b (J.atC p Y)) :
    A (a+b) (J.atC p (J.plus X Y)) := by
  rw [J.val_plus]; exact l.plus ha hb

theorem mul (ha : A a (J.atC p X)) (hb : A b (J.atC p Y)) :
    A (a*b) (J.atC p (S.mul X Y)) := by
  rw [Spec.mul,J.val_times]; exact l.times ha hb

theorem pow (ha : A a (J.atC p X)) (j : ℕ) :
    A (a^j) (J.atC p (S.pow X j)) := by
  induction j with
  | zero => rw [pow_zero,Spec.pow]; simpa only [Int.cast_one] using l.num 1
  | succ j ih => rw [pow_succ,Spec.pow]; exact l.mul ih ha

theorem mon {σ : ℕ → J} {y : ℕ → F} (hs : ∀ i, A (y i) (J.atC p (σ i)))
    {m : ℕ} (hm : m < 256 ^ 48) : A (mono y m) (J.atC p (S.mon σ m 48)) := by
  have he (j : ℕ) :
      A (∏ i ∈ Finset.range j, y i ^ digit m i) (J.atC p (S.mon σ m j)) := by
    induction j with
    | zero => rw [Spec.mon,Finset.prod_range_zero]; simpa only [Int.cast_one] using l.num 1
    | succ i ih =>
      rw [Finset.prod_range_succ,Spec.mon]
      split
      · rename_i hi; rw [hi,pow_zero,mul_one]; exact ih
      · exact l.mul ih (l.pow (hs i) _)
  convert he 48 using 1
  rw [mono_eq_prod _ (le_max_left m 48)]
  symm
  apply Finset.prod_subset (Finset.range_subset_range.mpr (le_max_right m 48))
  intro i _ hi
  have h1 := le_of_not_gt (mt Finset.mem_range.mpr hi)
  have h2 := hm.trans_le (Nat.pow_le_pow_right (by decide) h1)
  rw [digit, Nat.div_eq_of_lt h2, Nat.zero_mod, pow_zero]

end Action
end
end Spec

end QS.PressurePlace.LiftJet
