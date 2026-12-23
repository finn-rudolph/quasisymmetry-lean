module

public import QS.Lib.ClockProfileSparse
public import QS.Lib.ClockMixedJetEight
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A series is a function of its requested order. The coefficient identities
are valid for all orders. Evaluating through order six thus never requires
an assumption on a truncated derivative. -/

@[expose] public section

namespace QS.ClockProfile

open ClockCurve.Curve.Mixed.Jet
open Polynomial (C X)

abbrev J (s : Kind) := ℕ → P s

namespace J

variable {s : Kind} {z : ℂ}

def scalar (a : P s) : J s := fun i => if i = 0 then a else []
def indet : J s := fun i => if i = 1 then P.con 1 else []
def add (f g : J s) : J s := fun i => P.add (f i) (g i)
def neg (f : J s) : J s := fun i => P.neg (f i)
def sub (f g : J s) : J s := fun i => P.sub (f i) (g i)
def mul (f g : J s) : J s := fun i =>
  P.sum ((List.range (i+1)).map fun j => P.mul (f j) (g (i-j)))
def pow (f : J s) : ℕ → J s
  | 0 => scalar (P.con 1)
  | n+1 => mul (pow f n) f
def D (f : J s) : J s := fun i => P.mul (P.num (-(i : ℤ))) (f i)
def bump (n : ℕ) (f : J s) (a : P s) : J s :=
  fun i => if i = n then P.add (f i) a else f i

def prod (v : ℕ → J s) : List ℕ → J s
  | [] => scalar (P.con 1)
  | i :: l => mul (v i) (prod v l)

def read (v : ℕ → J s) : List ClockCurve.Curve.Mixed.Jet.Term → J s
  | [] => scalar []
  | (a,l)::r => add (mul (scalar (P.num a)) (prod v l)) (read v r)

def Rep (hz : s.Root z) (x : Point) (f : J s) (p : Polynomial ℂ) : Prop :=
  ∀ i, P.val hz x (f i) = p.coeff i

namespace Rep

variable {hz : s.Root z} {x : Point} {f g : J s} {p q : Polynomial ℂ}

theorem scalar {a : P s} {b : ℂ} (ha : P.val hz x a = b) :
    Rep hz x (J.scalar a) (C b) := by
  intro i
  simp only [J.scalar,Polynomial.coeff_C]
  split <;> simp [ha]

theorem one : Rep hz x (J.scalar (P.con 1)) 1 := by
  rw [← map_one (C : ℂ →+* Polynomial ℂ)]
  apply scalar; simp

theorem indet : Rep hz x J.indet X := by
  intro i
  simp only [J.indet,Polynomial.coeff_X]
  split <;> simp_all [eq_comm]

theorem add (h : Rep hz x f p) (e : Rep hz x g q) :
    Rep hz x (J.add f g) (p+q) := by
  intro i
  rw [J.add,P.val_add,h,e,Polynomial.coeff_add]

theorem neg (h : Rep hz x f p) : Rep hz x (J.neg f) (-p) := by
  intro i
  rw [J.neg,P.val_neg,h,Polynomial.coeff_neg]

theorem sub (h : Rep hz x f p) (e : Rep hz x g q) :
    Rep hz x (J.sub f g) (p-q) := by
  intro i
  rw [J.sub,P.val_sub,h,e,Polynomial.coeff_sub]

theorem mul (h : Rep hz x f p) (e : Rep hz x g q) :
    Rep hz x (J.mul f g) (p*q) := by
  intro i
  rw [J.mul,P.val_sum,List.map_map,Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => p.coeff j * q.coeff k),
    ← List.sum_toFinset _ (show (List.range (i+1)).Nodup from List.nodup_range),
    List.toFinset_range]
  unfold Rep at h e
  simp only [Function.comp_def,P.val_mul,h,e]

theorem pow (h : Rep hz x f p) (n : ℕ) : Rep hz x (J.pow f n) (p^n) := by
  induction n with
  | zero => rw [J.pow,pow_zero]; exact one
  | succ n ih => rw [J.pow,pow_succ]; exact ih.mul h

theorem D (h : Rep hz x f p) : Rep hz x (J.D f) (flow p) := by
  intro i
  rw [J.D,P.val_mul,P.val_num,h,coeff_flow,Int.cast_neg,Int.cast_natCast]

theorem bump (h : Rep hz x f p) (n : ℕ) {a : P s} {b : ℂ} (ha : P.val hz x a = b) :
    Rep hz x (J.bump n f a) (ClockCurve.Curve.Mixed.Jet.bump n p b) := by
  intro i
  rw [J.bump,ClockCurve.Curve.Mixed.Jet.bump,Polynomial.coeff_add,
    Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  split <;> simp_all [Rep]

variable {v : ℕ → J s} {u : ℕ → Polynomial ℂ}

theorem prod (h : ∀ i, Rep hz x (v i) (u i)) (l : List ℕ) :
    Rep hz x (J.prod v l) (l.map u).prod := by
  induction l with
  | nil => rw [J.prod,List.map_nil,List.prod_nil]; exact one
  | cons i l ih => rw [J.prod,List.map_cons,List.prod_cons]; exact (h i).mul ih

theorem read (h : ∀ i, Rep hz x (v i) (u i)) (l : List ClockCurve.Curve.Mixed.Jet.Term) :
    Rep hz x (J.read v l) (readRow u l) := by
  induction l with
  | nil =>
    simp only [J.read,readRow,List.map_nil,List.sum_nil]
    rw [← map_zero (C : ℂ →+* Polynomial ℂ)]
    exact scalar rfl
  | cons t l ih =>
    rcases t with ⟨a,t⟩
    rw [J.read,readRow,List.map_cons,List.sum_cons]
    refine add (mul ?_ (prod h t)) ih
    rw [← map_intCast (C : ℂ →+* Polynomial ℂ)]
    exact scalar (P.val_num hz x a)

end Rep
end J
end QS.ClockProfile
