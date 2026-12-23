module

public import QS.Proofs.PlaceZeroSignedQuarticMove
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The exponent-one candidate has a nonzero leading C₄₂ coefficient.
Slot 4 carries A = lim kR and slot 12 carries Z = lim q/k⁴. The factor
five clears the terminal denominator. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero.Quartic

open scoped LaurentSeries WithZero
open Cert Rows Face

noncomputable section

open Formula

theorem scaled_val (y : ℕ → ℂ) (z : ℕ → Formula) (a b : Formula) :
    (fun i => (scaled z a b i).val y) = scaled (fun i => (z i).val y) (a.val y) (b.val y) := by
  funext i
  simp only [scaled]
  split <;> first | rfl | split <;> rfl

def baseEdge (u : ℕ → ℂ) (J A Z : ℂ) :=
  values u J (4*A) A Z (-2*(J*u 2)) (-(J*u 2)) (4*(J*u 2))

def edgeE (u : ℕ → ℂ) (J A Z : ℂ) :=
  scaled (baseEdge u J A Z) (rise (-2*(J*u 2)) (-(J*u 2)) A 7)
    (rise (-2*(J*u 2)) (4*(J*u 2)) Z 7)

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y R q t : F} {h : Curve F k}
  {u : ℕ → ℂ} {v : Valuation F ℤᵐ⁰} {J A : ℂ}

theorem nominal_value {N : ℕ} {P : CPoly} (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (hc : initialE N P = true) (A Z : ℂ) :
    eval (edgeE u J A Z) (shiftP 5 0 (top weightE neutral 9 0 P)) =
      (answer N).val (args u 1 J A 0 Z) := by
  rw [← sparse_ok hc (args u 1 J A 0 Z) (by simp [args]) hn hj, nominal, scaled_val,
    nominalBase, model_eval, jetF_val, jetF_val]
  norm_num [edgeE, baseEdge, jn, val, args]

theorem answer_ne {N : ℕ} (hN : N ≠ 0) (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (ha : A ≠ 0) : (answer N).val (args u 1 J A 0 (-J * u 3 / 168)) ≠ 0 := by
  have nz : 12984 * ((-J * u 3 / 168) * u 2) + 43 * J ≠ 0 := by
    intro hh
    apply sign_ne hj
    linear_combination -(7/240) * hh - (541/240) * J * hn
  apply mul_ne_zero
  · norm_num [val, args, val_power, hN, ha, left_ne_zero_of_mul_eq_one hn]
  · norm_num [val, args]
    simpa only [neg_mul] using nz

-- The chart proof specializes the scaled jet limits at every input through order seven.
set_option maxHeartbeats 650000 in
theorem candidate_chart (nk : k ≠ 0) (hv : IsPlace v) (hk : v k < 1)
    (hs : HasLimit v (k ^ 2 * (h.diff k / k)) (J * u 2))
    (ht : HasLimit v (k * t) (4 * A)) (hr : HasLimit v (k * R) A)
    (hq : HasLimit v ((k ^ 4)⁻¹ * q) (-J * u 3 / 168)) :
    Chart v k k weightE neutral (inputs7 h u J t R q) (edgeE u J A (-J * u 3 / 168)) := by
  have H := h.scale hv (pow_ne_zero 2 nk) (sq_zero hk) nk ((ord_pos nk).mpr hk).ne' (hs.reg hv)
  have h2 := Scale.log_mul nk nk hs hs
  rw [← sq, ← two_mul] at h2
  have h4 := Scale.log_mul H.ne H.ne h2 h2
  rw [show k ^ 2 * k ^ 2 = k ^ 4 by ring,
    show 2 * (J * u 2) + 2 * (J * u 2) = 4 * (J * u 2) by ring] at h4
  have hi := h.log_inv (pow_ne_zero 4 nk) h4
  have chart : Chart v k k weightE neutral (inputs h u J t R q)
      (baseEdge u J A (-J * u 3 / 168)) := by
    refine jet_chart₂ u J (D := k ^ 2) (W := k) (V := (k ^ 4)⁻¹)
      nk nk hk hk ?_ ?_ ?_ H ?_ ?_ hi ?_ hr hq
    · simp
    · simp
    · simp
    · simpa using h2
    · simpa using hs
    · simpa using ht
  refine ⟨hv, nk, nk, hk, hk, fun i => ?_⟩
  by_cases h20 : i = 20
  · subst i
    have hr7 := jet3 (d := 2) (e := 0) (j := 0) (l := 1) (m := 0) (n := 0)
      (a := -2 * (J * u 2)) (b := -(J * u 2)) nk nk nk (by simp) (by simp) H
      (by simpa using h2) (by simpa using hs) hr 7
    rw [show (1 : ℤ) + (↑(7 : ℕ) : ℤ) * 2 = ↑(15 : ℕ) by decide, zpow_natCast] at hr7
    simpa only [inputs7, edgeE, scaled, cap, Nat.reduceLT, ↓reduceIte,
      mul_zero, add_zero, zpow_zero, one_mul] using hr7
  by_cases h21 : i = 21
  · subst i
    have hq7 := jet3 (d := 2) (e := 0) (j := 0) (l := -4) (m := 0) (n := 0)
      (a := -2 * (J * u 2)) (b := 4 * (J * u 2)) nk nk nk (by simp) (by simp) H
      (by simpa using h2) hi hq 7
    rw [show (-4 : ℤ) + (↑(7 : ℕ) : ℤ) * 2 = ↑(10 : ℕ) by decide, zpow_natCast] at hq7
    simpa only [inputs7, edgeE, scaled, cap, h20, Nat.reduceLT, ↓reduceIte,
      mul_zero, add_zero, zpow_zero, one_mul] using hq7
  simp only [inputs7, edgeE, scaled, h20, h21, ↓reduceIte]
  exact chart.limits i

theorem candidate_false {N : ℕ} {P : CPoly} (hN : N ≠ 0)
    (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1) (ha : A ≠ 0)
    (hb : good weightE neutral 9 0 P = true) (hc : initialE N P = true)
    (l : Chart v k k weightE neutral (inputs7 h u J t R q) (edgeE u J A (-J * u 3 / 168)))
    (hz : eval (inputs7 h u J t R q) P = 0) : False := by
  have ht := l.vanish hb hz
  apply answer_ne hN hn hj ha
  rw [← nominal_value hn hj hc, eval_shiftP, ht, mul_zero]
  intro s _ i
  simpa [digit] using digit_lt s.2 i

end

end QS.PressurePlace.SignedZero.Quartic
