module

public import QS.Lib.ClockProfileReduction
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Ring

/-! Integral matrix entries. For α, β use numerators in the integral
order and positive integer denominators. For each polynomial p use a
common integer multiplier on every term. The row test below checks
the entire polynomial identity, including integrality, the allowed
columns and the exceptional linear factor in the F³ column. -/

@[expose] public section

namespace QS.ClockProfile
open Polynomial (C X)

namespace Kind

def αnum : (s : Kind) → s.O
  | fast => ⟨-1914,59⟩
  | linear => ⟨105849138945,10345⟩

def αden : Kind → ℕ
  | fast => 1560
  | linear => 695630353

def βnum : (s : Kind) → s.O
  | fast => ⟨196,-115⟩
  | linear => ⟨1949403713950,-834726⟩

def βden : Kind → ℕ
  | fast => 7194
  | linear => 6378557820415

variable (s : Kind)

abbrev Biv := Polynomial (Polynomial s.O)

/-- Use the variable d D, with d clearing both exceptional values.
This keeps *both* linear factors monic over the integral order. -/
def d := s.αden * s.βden
def aRoot := s.αnum * (s.βden : s.O)
def bRoot := s.βnum * (s.αden : s.O)

noncomputable def factor : Polynomial s.O := (X-C s.aRoot)*(X-C s.bRoot)

theorem distinct : s.aRoot ≠ s.bRoot := by cases s <;> decide +kernel

theorem d_unit : (s.d : ZMod s.prime) ≠ 0 := by cases s <;> decide +kernel

variable {s}

def lift (a : s.O) : s.K := ⟨a.re,a.im⟩

/-- Identify the two exceptional values in the basis (1,G). -/
theorem alpha :
    lift s.αnum * (2*s.g+1) = (s.αden : s.K) * (2*s.D₀ + 9*s.g + 1) := by
  cases s <;> decide +kernel

theorem beta :
    lift s.βnum * (match s with | fast => 3597 | linear => 2188184501 : ℕ) =
    (s.βden : s.K) * (match s with
    | fast => 98-70610*fast.g
    | linear => 668749130-2433226290*linear.g) := by
  cases s <;> decide +kernel

namespace Root
variable {z : ℂ} (hz : s.Root z) (x : Point)

noncomputable def eval : s.Biv →+* ℂ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom hz.emb ((s.d : ℂ)*x.D)) x.W

theorem lift_eq (a : s.O) : hz.rat (lift a) = hz.emb a := by
  change ((a.re : ℚ) : ℂ) + ((a.im : ℚ) : ℂ)*z = (a.re : ℂ) + (a.im : ℂ)*z
  simp

end Root
end Kind

/-- Exponents in D and W, followed by the coefficient. -/
abbrev Cell (s : Kind) := List (ℕ × ℕ × s.O)

namespace Cell
variable {s : Kind}

noncomputable def poly : Cell s → s.Biv
  | [] => 0
  | (i,j,a)::l => C (C a * X^i)*X^j + poly l

def sparse : Cell s → P s
  | [] => []
  | (i,j,a)::l => P.push {D := i,W := j} (Kind.lift (a*(s.d : s.O)^i)) (sparse l)

theorem val {z : ℂ} (hz : s.Root z) (x : Point) (l : Cell s) :
    P.val hz x (sparse l) = hz.eval x (poly l) := by
  induction l with
  | nil => rw [sparse,poly,P.val_zero,map_zero]
  | cons t l ih =>
    rcases t with ⟨i,j,a⟩
    rw [sparse,P.val_push,ih,poly,map_add,hz.lift_eq]
    congr 1
    simp [Mon.val,Kind.Root.eval,Polynomial.eval₂_pow,mul_pow]
    ring

end Cell

/-- Column order for the common profile calculation, using E for τ. -/
def basis (j : Fin 20) : Mon :=
  match j.val with
  | 0 => {}
  | 1 => { F := 1 }
  | 2 => { F := 2 }
  | 3 => { F := 3 }
  | 4 => { c := 1 }
  | 5 => { c := 1, F := 1 }
  | 6 => { c := 1, F := 2 }
  | 7 => { c := 2 }
  | 8 => { c := 2, F := 1 }
  | 9 => { c := 3 }
  | 10 => { E := 1 }
  | 11 => { E := 1, F := 1 }
  | 12 => { E := 1, F := 2 }
  | 13 => { E := 1, c := 1 }
  | 14 => { E := 1, c := 1, F := 1 }
  | 15 => { E := 1, c := 2 }
  | 16 => { E := 2 }
  | 17 => { E := 2, F := 1 }
  | 18 => { E := 2, c := 1 }
  | _ => { E := 3 }

namespace P

variable {s : Kind}

def denom : P s → ℕ
  | [] => 1
  | (_,a)::p => Nat.lcm (Nat.lcm a.re.den a.im.den) (denom p)

def scale (p : P s) := denom p * s.d^6

def integer (n : ℕ) (a : s.K) : s.O :=
  ⟨a.re.num * (n / a.re.den : ℕ), a.im.num * (n / a.im.den : ℕ)⟩

def collect (m : Mon) (n : ℕ) : P s → Cell s
  | [] => []
  | (t,a)::l =>
    if {t with D := 0, W := 0} = m then
      (t.D,t.W,integer (n * s.d^(6-t.D)) a)::collect m n l
    else collect m n l

/-- The factor on the vector is d D - d β. After clearing
denominators, only the coefficient of D is needed in column 3. -/
def cell (p : P s) (j : Fin 20) : Cell s :=
  if j = 3 then [(0,0,integer (denom p * s.d^5) (coeff {D := 1, F := 3} p))]
  else collect (basis j) (denom p) p

def beta (s : Kind) : P s :=
  sub (mul (num s.d) s.D) (con (Kind.lift s.bRoot))

def recombine (p : P s) (j : Fin 20) : P s :=
  mul (mul (Cell.sparse (cell p j)) (if j = 3 then beta s else con 1)) (var (basis j))

def test (p : P s) :=
  sub (sum (List.ofFn (recombine p))) (mul (num (scale p)) p) = []

theorem annihilate {z : ℂ} {hz : s.Root z} {x : Point} {p : P s}
    (ht : test p) (hp : val hz x p = 0) :
    (∑ j : Fin 20, (hz.eval x (Cell.poly (cell p j)) *
      (if j = 3 then val hz x (beta s) else 1)) * (basis j).val x) = 0 := by
  have h := eq_of_sub (hz := hz) (x := x) ht
  rw [val_sum,List.map_ofFn,List.sum_ofFn,val_mul,hp,mul_zero] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
  simp [recombine,Cell.val,apply_ite (val hz x)]

end P
end QS.ClockProfile
