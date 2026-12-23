module

public import QS.Lib.ParticularPlaceOpenBounds
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Signed tests on the nominal jet. Extend the redCode reduction
(PressureInputTable.mono_cancelCode) to complex residues. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Cert PressureInput

theorem cancel_complex (y : ℕ → ℂ) {i j : ℕ} (hij : i ≠ j) (hy : y i * y j = 1) (m : ℕ) :
    mono y (cancelCode i j m) = mono y m := by
  have hc : cancelCode i j m = m - minD i j m * 256 ^ j - minD i j m * 256 ^ i := rfl
  rw [hc, minD_eq]
  set e := min (digit m i) (digit m j)
  obtain ⟨h1, h2⟩ := RowLiftAlt.mono_sub_units y (j := j) e m (min_le_right _ _)
  obtain ⟨h3, _⟩ := RowLiftAlt.mono_sub_units y (j := i) e (m - e * 256 ^ j)
    (by rw [h2 i hij]; exact min_le_left _ _)
  rw [h1, h3, mul_assoc, ← mul_pow, hy, one_pow, mul_one]

noncomputable def reduce (p : CPoly) :=
  sumAll (p.map fun t => [lower 8 (t.1, redCode t.2)])

theorem reduce_eval (y : ℕ → ℂ) (hk : y 0 * y 1 = 1) (hn : y 2 * y 3 = 1)
    (hj : y 19 ^ 2 = -1) (p : CPoly) : eval y (reduce p) = eval y p := by
  rw [reduce, eval_sumAll]
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [List.map_cons, sumEval_cons, lower_eval y hj, ih]
    simp [redCode, cancel_complex y (by decide) hn, cancel_complex y (by decide) hk]

noncomputable def checked (σ : ℕ → Formula) (p : CPoly) (e : Formula) : Bool :=
  let q := substitute σ 39 p
  p.all (fun a => decide (a.2 < 256 ^ 39)) && q.safe && e.safe &&
    decide (reduce q.poly = reduce e.poly)

theorem checked_ok {σ : ℕ → Formula} {p : CPoly} {e : Formula}
    (h : checked σ p e = true) (y : ℕ → ℂ) (hk : y 0 * y 1 = 1) (hn : y 2 * y 3 = 1)
    (hj : y 19 ^ 2 = -1) : eval (fun i => (σ i).val y) p = e.val y := by
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← val_substitute y σ h.1.1.1, ← Formula.eval_poly _ h.1.1.2,
    ← Formula.eval_poly _ h.1.2, ← reduce_eval y hk hn hj, h.2, reduce_eval y hk hn hj]

end QS.PressurePlace.Face
