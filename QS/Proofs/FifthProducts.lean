module

public import QS.Proofs.FifthArithmetic
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! The integer checker accepts the actual signed summands of one lower slot.
A factor is an unscaled coefficient when evaluated by Factor.atPoint.
Piece.mult and Piece.byA are the small signed multiplier and one optional
factor of A from reducing b². Denominators are cleared at the selected slot. The kernel checks the exact
cross-multiplication identity, including divisibility and sign. -/

@[expose] public section

namespace QS.Fifth.Arithmetic

open Cert QS.Products

noncomputable section

structure Factor where
  den : ℕ
  p : CPoly

def Factor.atPoint (y : ℕ → ℝ) (t : Factor) : ℝ := eval y t.p / t.den

structure Piece where
  mult : ℤ
  byA : Bool
  fs : List Factor

namespace Piece

def den (t : Piece) : ℕ := (t.fs.map Factor.den).prod

def cleared (D e : ℕ) (t : Piece) : ℤ := t.mult * (D : ℤ) / ((e * t.den : ℕ) : ℤ)

def ok (D e : ℕ) (t : Piece) : Bool :=
  !(t.den == 0) && (t.cleared D e * ((e * t.den : ℕ) : ℤ) == t.mult * (D : ℤ))

def line (D e : ℕ) (t : Piece) : List CPoly :=
  [(t.cleared D e, if t.byA then 1 else 0)] :: t.fs.map Factor.p

def actual (y : ℕ → ℝ) (t : Piece) : ℝ :=
  (t.mult : ℝ) * (if t.byA then y 0 else 1) * (t.fs.map (Factor.atPoint y)).prod

def evaluated (D e : ℕ) (y : ℕ → ℝ) (t : Piece) : ℝ :=
  ((t.line D e).map (eval y)).prod

theorem factored (y : ℕ → ℝ) (fs : List Factor) (hn : (fs.map Factor.den).prod ≠ 0) :
    ((fs.map Factor.p).map (eval y)).prod =
      ((fs.map Factor.den).prod : ℝ) * (fs.map (Factor.atPoint y)).prod := by
  induction fs with
  | nil => simp
  | cons t fs ih =>
    simp only [List.map_cons, List.prod_cons] at hn ⊢
    have hh := mul_ne_zero_iff.mp hn
    rw [ih hh.2, Nat.cast_mul, Factor.atPoint]
    have hn' : (t.den : ℝ) ≠ 0 := by exact_mod_cast hh.1
    rw [mul_mul_mul_comm (t.den : ℝ) _ (eval y t.p / t.den), mul_div_cancel₀ _ hn']

theorem line_ok (y : ℕ → ℝ) (D e : ℕ) (t : Piece) (ho : t.ok D e = true) :
    (e : ℝ) * t.evaluated D e y = (D : ℝ) * t.actual y := by
  simp only [ok, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    beq_eq_false_iff_ne] at ho
  have he : (t.cleared D e : ℝ) * ((e : ℝ) * t.den) = t.mult * (D : ℝ) := by
    exact_mod_cast ho.2
  have h : eval y [(t.cleared D e, if t.byA then 1 else 0)] =
      (t.cleared D e : ℝ) * (if t.byA then y 0 else 1) := by
    cases t.byA <;> simp [mono, digit]
  simp only [evaluated, line, List.map_cons, List.prod_cons, h, factored y t.fs ho.1, actual]
  unfold den at he
  rw [show (e : ℝ) * ((t.cleared D e * (if t.byA then y 0 else 1)) *
        (((t.fs.map Factor.den).prod : ℝ) * (t.fs.map (Factor.atPoint y)).prod)) =
      (t.cleared D e * ((e : ℝ) * (t.fs.map Factor.den).prod)) *
        ((if t.byA then y 0 else 1) * (t.fs.map (Factor.atPoint y)).prod) by ring, he]
  ring

end Piece

def sourceSum (y : ℕ → ℝ) (ts : List Piece) : ℝ := (ts.map (Piece.actual y)).sum

def checkSlot (D e : ℕ) (ts : List Piece) (p : CPoly) : Bool :=
  ts.all (Piece.ok D e) && checkProducts (ts.map (Piece.line D e)) p

theorem sum_ok (y : ℕ → ℝ) (D e : ℕ) (ts : List Piece) (ho : ts.all (Piece.ok D e) = true) :
    (e : ℝ) * (ts.map (Piece.evaluated D e y)).sum = (D : ℝ) * sourceSum y ts := by
  unfold sourceSum
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.all_cons, Bool.and_eq_true] at ho
    simp only [List.map_cons, List.sum_cons, mul_add, t.line_ok y D e ho.1, ih ho.2]

/-- e is six for terminal and one for the other three residuals.
The input eq uses the original signed products before clearing denominators. -/
theorem slot_ok (y : ℕ → ℝ) (h01 : y 0 * y 1 = 1) (h23 : y 2 * y 3 = 1)
    (D e : ℕ) (ts : List Piece) (p : CPoly) (h : checkSlot D e ts p = true)
    (he : e ≠ 0) (z : ℝ) (eq : sourceSum y ts = (e : ℝ) * z) :
    eval y p = (D : ℝ) * z := by
  rw [checkSlot, Bool.and_eq_true] at h
  obtain ⟨hok,hp⟩ := h
  have hs := sum_ok y D e ts hok
  have hv := checkProducts_sound y (ts.map (Piece.line D e)) p hp h01 h23
  rw [List.map_map] at hv
  change (ts.map (Piece.evaluated D e y)).sum = eval y p at hv
  rw [hv, eq, mul_left_comm] at hs
  exact mul_left_cancel₀ (by exact_mod_cast he : (e : ℝ) ≠ 0) hs

end

end QS.Fifth.Arithmetic
