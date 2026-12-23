module

public import QS.Proofs.PlaceAffineReplace
import QS.Lib.RowLiftAltLaurent
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Cancel common powers of known units and integer content in the
profile equations. Both divisions are checked by multiplication back.
The choice of factors affects only the size of the identities. -/

@[expose] public section

namespace QS.PressurePlace.Affine.Poly

open Cert

noncomputable section

def common (p : CPoly) (j : ℕ) :=
  p.foldr (fun t r => min r (digit t.2 j)) 255

def strip (p : Poly) (j : ℕ) : Poly :=
  let r := common p.tab j
  let q := raw (p.tab.map fun t => (t.1, t.2 - r * 256 ^ j))
  q.guard (p.same (q.mul ((var j).pow r)))

def content (p : CPoly) : ℤ :=
  let n := p.foldr (fun t r => Nat.gcd t.1.natAbs r) 0
  match p with
  | [] => 1
  | t :: _ => if t.1 < 0 then -(n : ℤ) else n

def primitive (p : Poly) : Poly :=
  let z := content p.tab
  let q := raw (p.tab.map fun t => (t.1 / z, t.2))
  q.guard (decide (z ≠ 0) && p.same (q.times z))

def bound (p : Poly) (j : ℕ) : ℕ :=
  p.tab.foldr (fun t r => max r (digit t.2 j)) 0

def insert (p : Poly) (j : ℕ) (A B : Poly) : Poly := p.replace j 1 (p.bound j) A B

def solve (p : Poly) (j : ℕ) (f : Poly) : Poly := p.pivot j (p.bound j) f

variable {u : ℕ → ℂ} {p q A B : Poly} {a b : ℂ}

theorem rep (p : Poly) (u : ℕ → ℂ) : p.Represents u (eval u p.tab) := fun _ => rfl

theorem Represents.strip (hp : p.Represents u 0) (j : ℕ) (hj : u j ≠ 0) :
    (p.strip j).Represents u 0 := by
  intro h
  let r := common p.tab j
  let q := raw (p.tab.map fun t => (t.1, t.2 - r * 256 ^ j))
  have he : p.same (q.mul ((var j).pow r)) = true := (Bool.and_eq_true _ _ |>.mp h).1
  have hh := hp.eq ((q.rep u).mul ((var_rep u j).pow r)) he
  exact (mul_eq_zero.mp hh.symm).resolve_right (pow_ne_zero _ hj)

theorem Represents.primitive (hp : p.Represents u 0) : p.primitive.Represents u 0 := by
  intro h
  let z := content p.tab
  let q := raw (p.tab.map fun t => (t.1 / z, t.2))
  have he : z ≠ 0 ∧ p.same (q.times z) = true :=
    by simpa only [q, z, Poly.primitive, guard, raw, Bool.and_eq_true, decide_eq_true_eq, and_true] using h
  have hh := hp.eq ((q.rep u).times z) he.2
  exact (mul_eq_zero.mp hh.symm).resolve_left (Int.cast_ne_zero.mpr he.1)

theorem Represents.insert (hp : p.Represents u 0) (j : ℕ)
    (hA : A.Represents u a) (hB : B.Represents u b) (he : a * u j = b) :
    (p.insert j A B).Represents u 0 :=
  hp.elim _ _ _ hA hB (by rw [pow_one]; exact he)

theorem Represents.solve (hp : p.Represents u 0) (j : ℕ) (hf : q.Represents u 0) :
    (p.solve j q).Represents u 0 := hp.pivot j _ hf

/-- Eliminate X² by a relation with only the constant and quadratic terms. -/
def solveSq (p : Poly) (j : ℕ) (f : Poly) : Poly :=
  let A := f.slice j 2
  let B := (f.slice j 0).neg
  let rhs := sum [A.mul ((var j).pow 2), B.neg]
  (p.replace j 2 (p.bound j / 2) A B).guard (f.same rhs)

theorem Represents.solveSq (hp : p.Represents u 0) (j : ℕ) (hf : q.Represents u 0) :
    (p.solveSq j q).Represents u 0 := by
  intro h
  let A := q.slice j 2
  let B := (q.slice j 0).neg
  let rhs := sum [A.mul ((var j).pow 2), B.neg]
  obtain ⟨he, ho⟩ : q.same rhs = true ∧
      (p.replace j 2 (p.bound j / 2) A B).ok = true := Bool.and_eq_true _ _ |>.mp h
  have hr : rhs.Represents u (eval u A.tab * u j ^ 2 + -eval u B.tab) := by
    intro hs
    simp only [rhs, sum, List.all_cons, Bool.and_eq_true, List.all_nil, and_true] at hs
    simp only [rhs, sum, List.map_cons, List.map_nil, eval_sumAll, sumEval_cons,
      sumEval_nil, add_zero, ((A.rep u).mul ((var_rep u j).pow 2)) hs.1, (B.rep u).neg hs.2]
  exact hp.elim j 2 _ (A.rep u) (B.rep u)
    (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact (hf.eq hr he).symm)) ho

end

end QS.PressurePlace.Affine.Poly
