module

public import QS.Proofs.PlaceZeroSignedChange
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact elimination in the slow case. The term with W₁ in k² n⁻² (3 Q₂) has coefficient 24.
Use it and its derivatives to clear successively lower reciprocal powers of k.
The multipliers are found by division on the indicated slice only. The subtraction
uses the whole polynomial, so it preserves all lower terms. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero.Slow

open scoped LaurentSeries WithZero
open Face Cert Rows

noncomputable section

open Formula

def multiplier := mul K (power (x 3) 2)
def pivot := reduce (mulP multiplier.poly (raw rowQ))
def piv (j : ℕ) := delta^[j] pivot

/-- (m,j) asks to clear the j-th derivative of W at degree m in 1/k. -/
def part (m j : ℕ) (P : CPoly) : CPoly :=
  (P.filter fun t => decide
    (digit t.2 1 = m ∧ digit t.2 0 = 0 ∧ 0 < digit t.2 (12+j))).map
    fun t => (t.1, t.2 - 256 ^ (12+j))

def step (P H : CPoly) (m j : ℕ) :=
  addP (shiftP 24 0 P) (negP (reduce (mulP (part m j P) H)))

def eliminate (H : ℕ → CPoly) (P : CPoly) : List (ℕ × ℕ) → CPoly
  | [] => P
  | (m,j) :: xs => eliminate H (step P (H (j-1)) m j) xs

def elimOk (H : ℕ → CPoly) (P : CPoly) : List (ℕ × ℕ) → Bool
  | [] => true
  | (m,j) :: xs =>
    decide (j ≤ 4) && noCarry (orAll (part m j P)) (orAll (H (j-1))) &&
      elimOk H (step P (H (j-1)) m j) xs

def cSteps := [(2,2),(2,1),(0,3),(0,2),(0,1)]
def qSteps := [(4,3),(4,2),(4,1),(2,4),(2,3),(2,2),(2,1),(2,1)]

def C := eliminate piv (raw rowC32) cSteps
def H := eliminate (fun j => cut (piv j)) (cut (raw rowQ3)) qSteps

theorem eliminate_zero {E : Type*} [Field E] {z : ℕ → E} (hv : Valid z)
    {P : CPoly} {M : ℕ → CPoly} {l : List (ℕ × ℕ)}
    (hp : eval z P = 0) (hm : ∀ j ≤ 3, eval z (M j) = 0)
    (hc : elimOk M P l = true) : eval z (eliminate M P l) = 0 := by
  induction l generalizing P with
  | nil => exact hp
  | cons a l ih =>
    rcases a with ⟨m,j⟩
    simp only [elimOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [eliminate]
    apply ih _ hc.2
    rw [step, eval_addP, eval_negP, reduce_field _ hv.first hv.second hv.sign,
      eval_mulP _ _ _ hc.1.2, hm _ (by omega), mul_zero, neg_zero, add_zero,
      eval_shiftP, hp, mul_zero]
    intro t _ i
    simpa [digit] using digit_lt t.2 i

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y R q t s g : F} {h : Curve F k}
  {u : ℕ → ℂ} {v : Valuation F ℤᵐ⁰} {J : ℂ}
variable {L W : F}

theorem Data.pivot_zero (d : Data h u J s L W)
    (hq : eval (inputs h u J s L W) (raw rowQ) = 0)
    (hc : noCarry (orAll multiplier.poly) (orAll (raw rowQ)) = true)
    (hd : jetsOk pivot 3 = true)
    (j : ℕ) (hj : j ≤ 3) : eval (inputs h u J s L W) (piv j) = 0 := by
  have hv := d.valid
  rw [piv, d.iterate_eval hd hj, pivot, reduce_field _ hv.first hv.second hv.sign,
    eval_mulP _ _ _ hc, hq, mul_zero]
  exact Function.iterate_fixed h.diff_zero j

end
end QS.PressurePlace.SignedZero.Slow
