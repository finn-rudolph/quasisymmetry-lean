module

public import QS.Lib.LargeTiltSeriesFinite
import Mathlib.Tactic.Ring

/-!
The finite classification of the large-tilt arcs by direct ideal membership.
The rows are the pressure coefficients themselves. Polynomial division
and matrix operations in the generator serve only to find multipliers.
-/

@[expose] public section

namespace QS.LargeTilt.Series.Elim

open Cert ActiveClock
open ActiveClock.Packed

noncomputable section

/-- Slot order A, B, W, J, Y, C, d, h. A list of indices records the
coordinates known to vanish in the current branch. -/
def restrict (s : List ℕ) (p : CPoly) : CPoly :=
  p.filter fun t => s.all fun i => Nat.beq (digit t.2 i) 0

def normPoly := plus (sq (v 0)) (sq (v 1))

/-- The extra equation in the isotropic case is A²+B² = 0. -/
def row (r : Table) (s : List ℕ) (iso : Bool) (n : ℕ) : CPoly :=
  bif Nat.blt n 23 then restrict s (r n).2 else bif iso then normPoly.terms else []

abbrev Witness := ℕ × List (ℕ × CPoly)

def test (r : Table) (s : List ℕ) (iso : Bool) (p : Packed) (a : Witness) : Bool :=
  Nat.blt 0 a.1 && p.ok &&
    checkSum (([(Int.neg (Int.ofNat a.1),0)], p.terms) ::
      a.2.map fun t => (t.2, row r s iso t.1))

def Consequence (r : Table) (s : List ℕ) (iso : Bool) (p : Packed) : Prop :=
  ∃ a : Witness, test r s iso p a = true

variable {K : Type} [Field K] (x : ℕ → K)

theorem eval_restrict {s : List ℕ} (h : ∀ i ∈ s, x i = 0) (p : CPoly) :
    eval x (restrict s p) = eval x p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [restrict, List.filter_cons, List.all_eq_true, Nat.beq_eq] at ih ⊢
    split
    · rw [eval_cons, eval_cons, ih]
    · rename_i hne
      push Not at hne
      obtain ⟨i,hi,hd⟩ := hne
      have hm : mono x t.2 = 0 := by
        rw [mono_eq_prod x (show t.2 ≤ t.2+i+1 by omega)]
        apply Finset.prod_eq_zero (Finset.mem_range.mpr (show i < t.2+i+1 by omega))
        rw [h i hi, zero_pow hd]
      rw [eval_cons, hm, mul_zero, zero_add, ih]

theorem norm_value : Gives x normPoly (x 0 ^ 2 + x 1 ^ 2) :=
  (Packed.var x 0).square.add (Packed.var x 1).square

variable [CharZero K] {r : Table} {s : List ℕ} {iso : Bool} {p : Packed} {a : K}

theorem apply_test (rows : ∀ n ≤ 22, eval x (r n).2 = 0)
    (hz : ∀ i ∈ s, x i = 0) (hg : iso = true → x 0 ^ 2 + x 1 ^ 2 = 0)
    (hp : Gives x p a) (hc : Consequence r s iso p) : a = 0 := by
  obtain ⟨w, hw⟩ := hc
  have erow (n : ℕ) : eval x (row r s iso n) = 0 := by
    unfold row
    cases h : Nat.blt n 23
    · cases iso
      · exact eval_nil _
      · exact (norm_value x (by decide +kernel)).trans (hg rfl)
    · exact (eval_restrict x hz _).trans (rows n (Nat.le_of_lt_succ (Nat.blt_eq.mp h)))
  simp only [test, Bool.and_eq_true, Nat.blt_eq] at hw
  have he := checkSum_sound x _ hw.2
  rw [List.map_cons, List.sum_cons] at he
  simp only [List.map_map, Function.comp_def, erow, mul_zero, List.sum_map_zero, add_zero] at he
  change eval x [(Int.neg (Int.ofNat w.1),0)] * val x p = 0 at he
  rw [eval_cons, mono_zero, mul_one, eval_nil, add_zero, hp hw.1.2] at he
  exact (mul_eq_zero.mp he).resolve_left (Int.cast_ne_zero.mpr
    (neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr hw.1.1.ne')))

def power (p : Packed) : ℕ → Packed
  | 0 => const 1
  | k+1 => times p (power p k)

omit [CharZero K] in
theorem power_value (h : Gives x p a) (k : ℕ) : Gives x (power p k) (a^k) := by
  induction k with
  | zero => simpa only [power, pow_zero, Int.cast_one] using Packed.num x 1
  | succ k ih => rw [pow_succ']; exact h.mul ih

def horizontalB := times (power (v 0) 5)
  (plus (v 2) (times (times (const 6) (v 0)) (v 1)))

def verticalB := plus (times (const 144) (sq (v 2))) (sq (times (v 6) (v 4)))

/-- Small equations and the five weighted ideal identities. Each
multiplier list refers to the same unnormalized input coefficients. -/
structure Tests (r : Table) : Prop where
  oddB : Consequence r [] false (times (v 1) (v 3))
  oddW : Consequence r [] false (times (v 2) (v 3))
  face : Consequence r [4] false (power normPoly 6)
  odd : Consequence r [1,2,5] false (power (v 0) 10)
  mixed : Consequence r [3,5] false (power normPoly 8)
  iso : Consequence r [3] true (times (power (v 0) 7) (sq (v 4)))
  horiz : Consequence r [4] true horizontalB
  vert : Consequence r [0,1] false verticalB
  vertJ : Consequence r [0,1] false (sq (v 3))

end
end QS.LargeTilt.Series.Elim
