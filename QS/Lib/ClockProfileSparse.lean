module

public import QS.Lib.ClockProfileOrder
import Mathlib.Tactic.Ring

/-! Sparse polynomials in the six free parameters. Ordering the terms
speeds up addition. Correctness requires no ordering invariant, degree
limit, or range condition on the exponents. -/

@[expose] public section

namespace QS.ClockProfile

structure Point where
  D : ℂ
  W : ℂ
  E : ℂ
  F : ℂ
  R : ℂ
  c : ℂ

structure Mon where
  D : ℕ := 0
  W : ℕ := 0
  E : ℕ := 0
  F : ℕ := 0
  R : ℕ := 0
  c : ℕ := 0
  deriving DecidableEq

namespace Mon

def key (m : Mon) :=
  (((((m.D*32 + m.W)*32 + m.E)*32 + m.F)*32 + m.R)*32 + m.c)

def join (m n : Mon) : Mon :=
  ⟨m.D+n.D,m.W+n.W,m.E+n.E,m.F+n.F,m.R+n.R,m.c+n.c⟩

noncomputable def val (x : Point) (m : Mon) :=
  x.D^m.D * x.W^m.W * x.E^m.E * x.F^m.F * x.R^m.R * x.c^m.c

@[simp] theorem val_join (x : Point) (m n : Mon) :
    (m.join n).val x = m.val x * n.val x := by
  simp only [val,join,pow_add]
  ring

@[simp] theorem val_nil (x : Point) : val x {} = 1 := by simp [val]

end Mon

abbrev Term (s : Kind) := Mon × s.K
abbrev P (s : Kind) := List (Term s)

namespace P

variable {s : Kind} {z : ℂ}

def push (m : Mon) (a : s.K) (l : P s) : P s :=
  if a = 0 then l else (m,a) :: l

def merge : ℕ → P s → P s → P s
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | i+1, (m,a)::l, (n,b)::r =>
    if m.key < n.key then (m,a) :: merge i l ((n,b)::r) else
    if m = n then push m (a+b) (merge i l r) else
    (n,b) :: merge i ((m,a)::l) r

def add (l r : P s) := merge (l.length+r.length) l r

def neg (p : P s) : P s := p.map fun t => (t.1,-t.2)
def sub (p q : P s) := add p (neg q)

def shift (m : Mon) (a : s.K) (p : P s) : P s :=
  p.map fun t => (m.join t.1, a*t.2)

def mulAux (q : P s) : P s → P s
  | [] => []
  | (m,a)::l => add (shift m a q) (mulAux q l)

def mul (p q : P s) : P s :=
  if p.length ≤ q.length then mulAux q p else mulAux p q

def con (a : s.K) : P s := push {} a []
def num (i : ℤ) : P s := con ↑i
def var (m : Mon) : P s := [(m,1)]

def pow (p : P s) : ℕ → P s
  | 0 => con 1
  | i+1 => mul (pow p i) p

def sum : List (P s) → P s
  | [] => []
  | p :: l => add p (sum l)

variable (hz : s.Root z) (x : Point)

noncomputable def val : P s → ℂ
  | [] => 0
  | (m,a) :: l => m.val x * hz.rat a + val l

@[simp] theorem val_zero : val hz x [] = 0 := rfl
@[simp] theorem val_cons (m : Mon) (a : s.K) (p : P s) :
    val hz x ((m,a)::p) = m.val x * hz.rat a + val hz x p := rfl

theorem val_push (m : Mon) (a : s.K) (l : P s) :
    val hz x (push m a l) = m.val x * hz.rat a + val hz x l := by
  by_cases h : a = 0 <;> simp [push,h]

theorem val_merge (i : ℕ) (p q : P s) :
    val hz x (merge i p q) = val hz x p + val hz x q := by
  induction i generalizing p q with
  | zero =>
    simp only [merge]
    induction p with
    | nil => simp
    | cons t l ih => rcases t with ⟨m,a⟩; simp [ih,add_assoc]
  | succ i ih =>
    match p,q with
    | [],_ => simp [merge]
    | (_,_)::_,[] => simp [merge]
    | (m,a)::l,(n,b)::r =>
      rw [merge]
      split
      · simp only [val_cons,ih,add_assoc]
      split
      · next h => subst n; rw [val_push,map_add,ih,val_cons,val_cons]; ring
      · simp only [val_cons,ih]; ring

@[simp] theorem val_add (p q : P s) :
    val hz x (add p q) = val hz x p + val hz x q := val_merge hz x _ p q

@[simp] theorem val_neg (p : P s) : val hz x (neg p) = -val hz x p := by
  induction p with
  | nil => simp [neg]
  | cons t l ih =>
    rcases t with ⟨m,a⟩
    change val hz x ((m,-a)::neg l) = _
    rw [val_cons, val_cons, ih, map_neg]; ring

@[simp] theorem val_sub (p q : P s) :
    val hz x (sub p q) = val hz x p - val hz x q := by simp [sub,sub_eq_add_neg]

theorem val_shift (m : Mon) (a : s.K) (p : P s) :
    val hz x (shift m a p) = m.val x * hz.rat a * val hz x p := by
  induction p with
  | nil => simp [shift]
  | cons t l ih =>
    rcases t with ⟨n,b⟩
    change val hz x ((m.join n,a*b)::shift m a l) = _
    rw [val_cons, val_cons, ih, map_mul, Mon.val_join]; ring

theorem val_mulAux (q p : P s) : val hz x (mulAux q p) = val hz x p * val hz x q := by
  induction p with
  | nil => simp [mulAux]
  | cons t l ih =>
    rcases t with ⟨m,a⟩
    rw [mulAux,val_add,val_shift,ih,val_cons,add_mul]

@[simp] theorem val_mul (p q : P s) :
    val hz x (mul p q) = val hz x p * val hz x q := by
  unfold mul
  split <;> rw [val_mulAux]
  exact mul_comm _ _

@[simp] theorem val_con (a : s.K) : val hz x (con a) = hz.rat a := by
  simp [con,val_push]

@[simp] theorem val_num (i : ℤ) : val hz x (num i) = i := by simp [num]

@[simp] theorem val_var (m : Mon) : val hz x (var m) = m.val x := by simp [var]

@[simp] theorem val_pow (p : P s) (i : ℕ) : val hz x (pow p i) = val hz x p ^ i := by
  induction i with
  | zero => simp [pow]
  | succ i ih => rw [pow,val_mul,ih,pow_succ]

@[simp] theorem val_sum (l : List (P s)) :
    val hz x (sum l) = (l.map (val hz x)).sum := by
  induction l with
  | nil => simp [sum]
  | cons p l ih => rw [sum,val_add,ih,List.map_cons,List.sum_cons]

end P
end QS.ClockProfile
