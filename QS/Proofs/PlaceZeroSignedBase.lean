module

public import QS.Lib.ParticularPlacePairFinal
public import QS.Lib.ParticularPlaceSecondRoot
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Substitution in the germ field before taking residues. We use the Laurent
reduction of ParticularPlaceReduce with arbitrary field arguments. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero

open scoped LaurentSeries WithZero
open Face Cert Rows

open PressureInput (cancelCode minD minD_eq redCode)

theorem cancel_field {E : Type*} [Field E] (y : ℕ → E) {i j : ℕ} (hij : i ≠ j) (hy : y i * y j = 1) (m : ℕ) :
    mono y (cancelCode i j m) = mono y m := by
  have hc : cancelCode i j m = m - minD i j m * 256 ^ j - minD i j m * 256 ^ i := rfl
  rw [hc, minD_eq]
  set e := min (digit m i) (digit m j)
  obtain ⟨h1, h2⟩ := RowLiftAlt.mono_sub_units y (j := j) e m (min_le_right _ _)
  obtain ⟨h3, _⟩ := RowLiftAlt.mono_sub_units y (j := i) e (m - e * 256 ^ j)
    (by rw [h2 i hij]; exact min_le_left _ _)
  rw [h1, h3, mul_assoc, ← mul_pow, hy, one_pow, mul_one]

theorem reduce_field {E : Type*} [Field E] (y : ℕ → E) (hk : y 0 * y 1 = 1) (hn : y 2 * y 3 = 1)
    (hj : y 19 ^ 2 = -1) (p : CPoly) : eval y (reduce p) = eval y p := by
  rw [reduce, eval_sumAll]
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [List.map_cons, sumEval_cons, lower_eval y hj, ih]
    simp [redCode, cancel_field y (by decide) hn, cancel_field y (by decide) hk]

open Formula

structure Valid {E : Type*} [Field E] (z : ℕ → E) : Prop where
  first : z 0 * z 1 = 1
  second : z 2 * z 3 = 1
  sign : z 19 ^ 2 = -1

noncomputable def subOk (σ : ℕ → Formula) (P : CPoly) :=
  P.all (fun e => decide (e.2 < 256 ^ 39)) && (substitute σ 39 P).safe

noncomputable def subRow (σ : ℕ → Formula) (P : CPoly) :=
  reduce (substitute σ 39 P).poly

theorem sub_eval {E : Type*} [Field E] {z : ℕ → E} {σ : ℕ → Formula} {P : CPoly}
    (hz : Valid z) (hc : subOk σ P = true) :
    eval z (subRow σ P) = eval (fun i => (σ i).val z) P := by
  rw [subOk, Bool.and_eq_true] at hc
  rw [subRow, reduce_field z hz.first hz.second hz.sign, eval_poly z hc.2, val_substitute z σ hc.1]

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y R q t s g : F} {h : Curve F k}
  {u : ℕ → ℂ} {v : Valuation F ℤᵐ⁰} {J : ℂ}

noncomputable def inputs (h : Curve F k) (u : ℕ → ℂ) (J : ℂ) (t R q : F) :=
  putSign (algebraMap ℂ F J) (jet h t R q u)

theorem valid_inputs (nk : k ≠ 0) (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1) :
    Valid (inputs h u J t R q) := by
  constructor
  · exact mul_inv_cancel₀ nk
  · change algebraMap ℂ F (u 2) * algebraMap ℂ F (u 3) = 1
    rw [← map_mul, hn, map_one]
  · change (algebraMap ℂ F J) ^ 2 = -1
    rw [← map_pow, hj, map_neg, map_one]

def jn := mul (Formula.x 19) (Formula.x 2)
def pole := mul jn (power (Formula.x 1) 2)

def move (e : ℤ) (i : ℕ) :=
  if i = 4 then add (Formula.x 4) (mul (c e) pole) else bothVar i

noncomputable def moved (e : ℤ) (P : CPoly) := subRow (move e) (signPoly P)

theorem move_eval {e : ℤ} (ht : t = x - e * algebraMap ℂ F (J * u 2) / k ^ 2) :
    (fun i => (move e i).val (inputs h u J t R q)) =
      inputs h u J x (R + q) (q + q) := by
  unfold inputs
  rw [← both_jet]
  funext i
  by_cases hi : i = 4
  · subst i
    norm_num [move, pole, jn, Formula.val, val_power, putSign, jet, bothVar, ht, map_mul,
      inv_pow, div_eq_mul_inv]
    ring
  simp only [move, hi, ↓reduceIte]
  match i with
  | 4 => contradiction
  | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
  | 19 | 20 | 21 | 22 | 23 | 24 => rfl
  | i + 25 =>
    simp only [bothVar, show ¬i + 25 < 5 by omega, show ¬i + 25 < 12 by omega,
      show ¬i + 25 < 19 by omega, ↓reduceIte, val]
    rfl

theorem moved_zero {P : CPoly} {e : ℤ} (nk : k ≠ 0) (hn : u 2 * u 3 = 1)
    (hj : J ^ 2 = -1) (ht : t = x - e * algebraMap ℂ F (J * u 2) / k ^ 2)
    (hp : R + q = p) (hq : q + q = p - algebraMap ℂ F J * Y)
    (hs : checkSign P = true) (hc : subOk (move e) (signPoly P) = true)
    (hz : eval (jet h x p Y u) P = 0) : eval (inputs h u J t R q) (moved e P) = 0 := by
  rw [moved, sub_eval (valid_inputs nk hn hj) hc, move_eval ht, hp, hq]
  exact signed_zero hs hj hz

theorem cut_inputs (hb : u 26 = 0) (hi : u 35 = 0) (P : CPoly) :
    eval (inputs h u J t R q) (cut P) = eval (inputs h u J t R q) P := by
  apply eval_cut
  · change algebraMap ℂ F (u 26) = 0; rw [hb, map_zero]
  · change algebraMap ℂ F (u 35) = 0; rw [hi, map_zero]

end QS.PressurePlace.SignedZero
