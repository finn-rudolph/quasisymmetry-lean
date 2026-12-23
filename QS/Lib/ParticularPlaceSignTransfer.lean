module

public import QS.Lib.ParticularPlaceSignC
public import QS.Lib.ParticularPlaceMotion
import Mathlib.Tactic.Ring

/-! Transfer the signed substitution to the germ field. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Rows Cert
open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k} {J : ℂ}
    {c : ℕ → ℂ} {v : Valuation F ℤᵐ⁰}

def putSign {R : Type*} (j : R) (u : ℕ → R) (i : ℕ) := if i = 19 then j else u i

theorem signed_iter (h : Curve F k) (p Y : F) (hj : J ^ 2 = -1) (j : ℕ) :
    algebraMap ℂ F J * (h.diff^[j] (p - algebraMap ℂ F J * Y) - h.diff^[j] p) =
    h.diff^[j] Y := by
  induction j with
  | zero =>
    have hJ : (algebraMap ℂ F J) ^ 2 = -1 := by rw [← map_pow, hj, map_neg, map_one]
    simp only [Function.iterate_zero_apply, sub_right_comm p, sub_self, zero_sub, mul_neg,
      ← mul_assoc, ← sq, hJ, neg_one_mul, neg_neg]
  | succ j ih =>
    have he := congrArg h.diff ih
    rw [h.diff_mul, h.diff_const, zero_mul, zero_add, h.diff_sub] at he
    simp only [Function.iterate_succ_apply']
    exact he

theorem signed_jet (h : Curve F k) (x p Y : F) (hj : J ^ 2 = -1) (c : ℕ → ℂ) :
    (fun i => (signedVar i).val (putSign (algebraMap ℂ F J)
      (jet h x p (p - algebraMap ℂ F J * Y) c))) = jet h x p Y c := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
  | 12 =>
    norm_num [signedVar, Formula.val, putSign, sub_eq_add_neg]
    exact signed_iter h p Y hj 0
  | 13 =>
    norm_num [signedVar, Formula.val, putSign, sub_eq_add_neg]
    exact signed_iter h p Y hj 1
  | 14 =>
    norm_num [signedVar, Formula.val, putSign, sub_eq_add_neg]
    exact signed_iter h p Y hj 2
  | 15 =>
    norm_num [signedVar, Formula.val, putSign, sub_eq_add_neg]
    exact signed_iter h p Y hj 3
  | 16 =>
    norm_num [signedVar, Formula.val, putSign, sub_eq_add_neg]
    exact signed_iter h p Y hj 4
  | 17 =>
    norm_num [signedVar, Formula.val, putSign, sub_eq_add_neg]
    exact signed_iter h p Y hj 5
  | 18 =>
    norm_num [signedVar, Formula.val, putSign, sub_eq_add_neg]
    exact signed_iter h p Y hj 6
  | 19 | 20 | 21 | 22 | 23 | 24 => norm_num [signedVar, zeroF, Formula.val, jet]
  | i + 25 =>
    simp only [signedVar, show ¬i + 25 < 12 by omega, show ¬i + 25 < 19 by omega,
      show ¬i + 25 < 25 by omega, ↓reduceIte, Formula.val, putSign, show i + 25 ≠ 19 by omega]
    rfl

theorem signed_zero {P : CPoly} (hc : checkSign P = true) (hj : J ^ 2 = -1)
    (hp : eval (jet h x p Y c) P = 0) :
    eval (putSign (algebraMap ℂ F J) (jet h x p (p - algebraMap ℂ F J * Y) c)) (signPoly P) = 0 := by
  rw [signPoly_eval hc _ (by simp only [putSign, ↓reduceIte, ← map_pow, hj, map_neg, map_one]),
    signed_jet h x p Y hj c]
  exact hp

theorem Chart.sign {t s : F} {w u : ℕ → ℤ} {z : ℕ → F}
    (l : Chart v t s w u z c) (j : ℂ) :
    Chart v t s w u (putSign (algebraMap ℂ F j) z) (putSign j c) := by
  refine ⟨l.place, l.nt, l.ns, l.st, l.ss, fun i => ?_⟩
  by_cases hi : i = 19
  · subst i
    simp [cap, putSign, HasLimit]
  · simpa only [putSign, hi, ↓reduceIte] using l.limits i

end QS.PressurePlace.Face
