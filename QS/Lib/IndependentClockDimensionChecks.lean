module

public import QS.Lib.IndependentClockDimensionLayers

/-! Compact pivot and derivative formulas. The checks compare the
expressions, before any cancellation of the norm guard, with the
corresponding two layers of the original rows at scaled p = 1. -/

@[expose] public section

namespace QS.IndependentClock.Pole.Formula

open ActiveClock ActiveClock.Polar

noncomputable section

inductive Term
  | c (n : ℤ)
  | v (i : ℕ)
  | plus (p q : Term)
  | times (p q : Term)
  | sq (p : Term)

open Term

def add : List Term → Term
  | [] => c 0
  | [p] => p
  | p :: q :: ps => plus p (add (q :: ps))

def mul : List Term → Term
  | [] => c 1
  | [p] => p
  | p :: q :: ps => times p (mul (q :: ps))

def pack : Term → Packed
  | c n => Packed.const n
  | v i => Packed.v i
  | plus p q => Packed.plus (pack p) (pack q)
  | times p q => Packed.times (pack p) (pack q)
  | Term.sq p => Packed.sq (pack p)

variable {R : Type*} [CommRing R]

def value (y : ℕ → R) : Term → R
  | c n => n
  | v i => y i
  | plus p q => value y p + value y q
  | times p q => value y p * value y q
  | Term.sq p => value y p ^ 2

theorem sound (y : ℕ → R) (p : Term) : Packed.Gives y (pack p) (value y p) := by
  induction p with
  | c n => exact Packed.num y n
  | v i => exact Packed.var y i
  | plus _ _ h₁ h₂ => exact h₁.add h₂
  | times _ _ h₁ h₂ => exact h₁.mul h₂
  | sq _ h => exact h.square

def test (n : ℕ) (p : Packed) (d : ℕ) (q : Term) :=
  Packed.check (Packed.times (Packed.const n) ((layer p d).subst 5 (Packed.const 1))) (pack q)

theorem verified {n d : ℕ} {p : Packed} {q : Term} {y : ℕ → R}
    (hy : y 5 = 1) (h : test n p d q = true) :
    (n:R)*Packed.val y (layer p d) = value y q := by
  have h₅ : Packed.Gives y (Packed.const 1) (y 5) := by
    rw [hy]
    simpa using Packed.num y 1
  unfold test at h
  have he := Packed.check_eq y h
  simp only [Packed.check,Bool.and_eq_true] at h
  rw [((Packed.num y n).mul (Packed.subst_val (layer p d) h₅)) h.1.1,sound y q h.1.2] at he
  simpa using he

def t := v 12
def a := v 40
def b := v 41
def s := v 42
def x := v 4
def n := times (sq (v 1)) (v 2)
def g := plus (c 1) (sq t)
def gz := times g (v 43)
def guard := times (c 24) gz
def err := times gz (plus guard (c (-1)))

def l₀ := times (c 2) a
def l₁ := plus (times (plus a (c 1)) x) (times (plus (times (c 3) t) b) n)
def b₀ := add [mul [c 2,t,sq b],mul [c (-10),a,b],times (c (-2)) s]
def b₁ := plus
  (times (add [mul [c (-13),t,a],mul [c (-12),a,b],times (c (-9)) b,times (c (-5)) s]) x)
  (times (add [c 26,times (c (-10)) (sq t),mul [c (-9),t,b],times (c (-2)) (sq a),
    times (c (-21)) a,times (c (-4)) (sq b)]) n)

def q₀ := plus (mul [c 192,t,a]) (mul [c (-96),a,b])
def q₁ := add [
  times (add [times (c 144) (sq t),mul [c (-24),t,b],times (c 232) a,
    times (c (-24)) (sq b)]) n,
  mul [plus (times (c 96) (v 27)) (times (c 48) (v 37)),v 3,a],
  mul [plus (times (c 48) t) (times (c (-24)) b),plus a (c 1),x],
  mul [c 96,v 35,a]]

def u₀ (w : Term) := add [times (c (-2)) (sq a),mul [c (-2),t,a,b],times (c 2) w]
def u₁ (w : Term) := plus
  (times (add [mul [c 5,t,a],times (c (-4)) t,b,s]) n)
  (times (add [mul [c (-1),t,b],times (c (-2)) (sq a),a,w]) x)

theorem l_checks :
    test 1 L 2 (times guard l₀) = true ∧ test 2 L 1 (times guard l₁) = true := by
  decide +kernel

theorem b_checks : test 1 B 3 (plus (times guard b₀) (times err q₀)) = true ∧
    test 2 B 2 (plus (times guard b₁) (mul [c 2,err,q₁])) = true := by
  decide +kernel

theorem u_checks :
    test 1 DL 3 (times guard (u₀ (v 44))) = true ∧
    test 2 DL 2 (times guard (u₁ (v 44))) = true := by
  decide +kernel

end
end QS.IndependentClock.Pole.Formula
