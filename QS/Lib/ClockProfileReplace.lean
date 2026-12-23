module

public import QS.Lib.ClockProfileCells
public import QS.Lib.ClockProfileDegree
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.Ring

/-! A short certificate for an outer degree bound. Reconstruct the
specified columns and test only coefficients above the final entry bounds.
No assumption on sortedness or on the support of a list is required. -/

@[expose] public section

namespace QS.ClockProfile
open Polynomial (C X)

namespace Cell
variable {s : Kind}

def get (i j : ℕ) : Cell s → s.O
  | [] => 0
  | (u,v,a)::l => if i = u ∧ j = v then a + get i j l else get i j l

theorem get_eq (i j : ℕ) (l : Cell s) :
    get i j l = ((poly l).coeff j).coeff i := by
  induction l with
  | nil => simp [get,poly]
  | cons t l ih =>
    rcases t with ⟨u,v,a⟩
    rw [get,ih,poly,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_add]
    by_cases h : j = v
    · rw [ite_eq_left h,Polynomial.coeff_C_mul_X_pow]
      by_cases k : i = u <;> simp [h,k]
    · simp [h]

theorem get_mem {i j : ℕ} (l : Cell s) (h : get i j l ≠ 0) : ∃ a, (i,j,a) ∈ l := by
  induction l with
  | nil => exact (h rfl).elim
  | cons t l ih =>
    rcases t with ⟨u,v,a⟩
    rw [get] at h
    split at h
    · next he =>
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨a,List.mem_cons_self⟩
    · obtain ⟨b,hb⟩ := ih h
      exact ⟨b,List.mem_cons_of_mem _ hb⟩

def check (r c : ℕ) (l : Cell s) : Bool :=
  l.all fun t => Nat.ble (t.2.1+c) r || decide (get t.1 t.2.1 l = 0)

theorem check_bound {r c : ℕ} {l : Cell s} (h : check r c l = true) (hn : poly l ≠ 0) :
    (poly l).natDegree + c ≤ r := by
  let j := (poly l).natDegree
  have ht : (poly l).coeff j ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hn
  let i := ((poly l).coeff j).natDegree
  have he : get i j l ≠ 0 := by
    rw [get_eq]
    exact Polynomial.leadingCoeff_ne_zero.mpr ht
  obtain ⟨a,ha⟩ := get_mem l he
  have hh := List.all_eq_true.mp h (i,j,a) ha
  exact Nat.ble_eq.mp ((Bool.or_eq_true_iff.mp hh).resolve_right
    (fun hx => he (of_decide_eq_true hx)))

def times (i j : ℕ) (a : s.O) (l : Cell s) : Cell s :=
  l.map fun t => (i+t.1,j+t.2.1,a*t.2.2)

def mul (p q : Cell s) : Cell s :=
  p.flatMap fun t => times t.1 t.2.1 t.2.2 q

theorem poly_append (p q : Cell s) : poly (p ++ q) = poly p + poly q := by
  induction p with
  | nil => simp [poly]
  | cons a p ih => rcases a with ⟨i,j,t⟩; rw [List.cons_append,poly,ih,poly,add_assoc]

theorem poly_times (i j : ℕ) (a : s.O) (p : Cell s) :
    poly (times i j a p) = C (C a * X^i) * X^j * poly p := by
  induction p with
  | nil => simp [times,poly]
  | cons t l ih =>
    rcases t with ⟨u,v,b⟩
    change poly ((i+u,j+v,a*b)::times i j a l) = _
    rw [poly,ih,poly]
    simp only [map_mul,map_pow,pow_add]
    ring

theorem poly_mul (p q : Cell s) : poly (mul p q) = poly p * poly q := by
  induction p with
  | nil => simp [mul,poly]
  | cons t p ih =>
    rcases t with ⟨i,j,a⟩
    change poly (times i j a q ++ mul p q) = _
    rw [poly_append,poly_times,ih,poly,add_mul]

theorem poly_flat (l : List (Cell s)) : poly l.flatten = (l.map poly).sum := by
  induction l with
  | nil => simp [poly]
  | cons p l ih => rw [List.flatten_cons,poly_append,ih,List.map_cons,List.sum_cons]

end Cell

abbrev Square (s : Kind) := Matrix (Fin 20) (Fin 20) (Cell s)

/-- Replace column j by the combination with coefficients v. The
(i,k) coefficient of v j in the two variables must be nonzero. -/
structure Op (s : Kind) where
  j : Fin 20
  i : ℕ
  k : ℕ
  v : Fin 20 → Cell s

namespace Op
variable {s : Kind}

def act (op : Op s) (A : Square s) : Square s :=
  A.updateCol op.j (fun i => (List.ofFn fun l => Cell.mul (op.v l) (A i l)).flatten)

def ok (op : Op s) := decide (Cell.get op.i op.k (op.v op.j) ≠ 0)

theorem sound [IsDomain s.O] (op : Op s) (A : Square s) {n : ℕ}
    (ho : op.ok = true)
    (h : ((op.act A).map Cell.poly).det.natDegree ≤ n+op.k) :
    (A.map Cell.poly).det.natDegree ≤ n := by
  have hp := of_decide_eq_true ho
  rw [Cell.get_eq] at hp
  have hq : (Cell.poly (op.v op.j)).coeff op.k ≠ 0 := by
    intro he
    rw [he,Polynomial.coeff_zero] at hp
    exact hp rfl
  refine replace_bound (A.map Cell.poly) op.j (fun l => Cell.poly (op.v l))
    (k := op.k) (fun he => hq (by rw [he,Polynomial.coeff_zero]))
    (Polynomial.le_natDegree_of_ne_zero hq) ?_
  simpa only [act,Matrix.map_updateCol,Cell.poly_flat,List.map_ofFn,List.sum_ofFn,
    Function.comp_def,Cell.poly_mul,smul_eq_mul,Matrix.map_apply] using h

end Op

structure Plan (s : Kind) where
  transpose : Bool
  steps : List (Op s)
  r : Fin 20 → ℕ
  c : Fin 20 → ℕ

namespace Plan
variable {s : Kind}

def run (A : Square s) : List (Op s) → Square s
  | [] => A
  | op :: t => run (op.act A) t

def cost : List (Op s) → ℕ
  | [] => 0
  | op :: t => op.k + cost t

theorem undo [IsDomain s.O] (A : Square s) (l : List (Op s)) {n : ℕ}
    (ho : l.all Op.ok = true)
    (h : ((run A l).map Cell.poly).det.natDegree ≤ n + cost l) :
    (A.map Cell.poly).det.natDegree ≤ n := by
  induction l generalizing A n with
  | nil => simpa [run,cost] using h
  | cons op t ih =>
    rw [List.all_cons,Bool.and_eq_true] at ho
    apply op.sound A ho.1
    rw [run,cost,← add_assoc] at h
    exact ih _ ho.2 h

def valid (p : Plan s) (n : ℕ) (A : Square s) : Bool :=
  let B := run (if p.transpose then A.transpose else A) p.steps
  p.steps.all Op.ok &&
    Nat.ble (List.ofFn p.r).sum (n + cost p.steps + (List.ofFn p.c).sum) &&
    (List.ofFn fun i => (List.ofFn fun j => Cell.check (p.r i) (p.c j) (B i j)).all id).all id

theorem all_fin {f : Fin 20 → Bool} (h : (List.ofFn f).all id = true) (i : Fin 20) :
    f i = true := List.all_eq_true.mp h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem sound [IsDomain s.O] {p : Plan s} {n : ℕ} {A : Square s} (h : p.valid n A = true) :
    (A.map Cell.poly).det.natDegree ≤ n := by
  let B := if p.transpose then A.transpose else A
  have he : (A.map Cell.poly).det = (B.map Cell.poly).det := by
    dsimp [B]
    split
    · exact (Matrix.det_transpose _).symm
    · rfl
  unfold valid at h
  simp only [Bool.and_eq_true,Nat.ble_eq,List.sum_ofFn] at h
  rw [he]
  refine undo B p.steps h.1.1 (weighted _ p.r p.c ?_ h.1.2)
  intro i j
  exact Cell.check_bound (all_fin (all_fin h.2 i) j)

end Plan
end QS.ClockProfile
