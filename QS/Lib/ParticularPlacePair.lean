module

public import QS.Lib.ParticularPlacePairFace
public import QS.Lib.ParticularPlaceWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two rate inputs now stand for (p+JY)/2 and (p−JY)/2.
The change of variables in the jet polynomials is integral. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Cert Formula Rows
open scoped LaurentSeries WithZero

def bothVar (i : ℕ) : Formula :=
  if i < 5 then x i else if i < 12 then add (x i) (x (i + 7))
  else if i < 19 then add (x i) (x i) else x i

noncomputable def bothCheck (P : CPoly) :=
  (signPoly P).all (fun e => decide (e.2 < 256 ^ 39)) &&
    (substitute bothVar 39 (signPoly P)).safe

noncomputable def both (P : CPoly) := (substitute bothVar 39 (signPoly P)).poly

def firstJet := wt 0 0 0 (-1) 0
def lastJet := wt 0 0 0 0 (-1)
def bothJet := wt (-1) 2 2 2 2

noncomputable def bothTop (G : ℤ) (P : CPoly) := top3 firstJet lastJet bothJet (-1) (-1) G (both P)

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y R q : F} {h : Curve F k} {J : ℂ}
  {u : ℕ → ℂ}

theorem add_iter (h : Curve F k) (R q : F) (i : ℕ) :
    h.diff^[i] R + h.diff^[i] q = h.diff^[i] (R + q) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ← ih, h.diff_add]

theorem both_jet (h : Curve F k) (x R q : F) (J : ℂ) (u : ℕ → ℂ) :
    (fun i => (bothVar i).val (putSign (algebraMap ℂ F J) (jet h x R q u))) =
    putSign (algebraMap ℂ F J) (jet h x (R + q) (q + q) u) := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | 19 | 20 | 21 | 22 | 23 | 24 => rfl
  | i + 25 =>
    simp only [bothVar, show ¬i + 25 < 5 by omega, show ¬i + 25 < 12 by omega,
      show ¬i + 25 < 19 by omega, ↓reduceIte, val, putSign, show i + 25 ≠ 19 by omega]
    rfl
  | 5 => exact add_iter h R q 0
  | 6 => exact add_iter h R q 1
  | 7 => exact add_iter h R q 2
  | 8 => exact add_iter h R q 3
  | 9 => exact add_iter h R q 4
  | 10 => exact add_iter h R q 5
  | 11 => exact add_iter h R q 6
  | 12 => exact add_iter h q q 0
  | 13 => exact add_iter h q q 1
  | 14 => exact add_iter h q q 2
  | 15 => exact add_iter h q q 3
  | 16 => exact add_iter h q q 4
  | 17 => exact add_iter h q q 5
  | 18 => exact add_iter h q q 6

theorem both_zero {P : CPoly} (hs : checkSign P = true) (hc : bothCheck P = true)
    (hj : J ^ 2 = -1) (hp : R + q = p) (hq : q + q = p - algebraMap ℂ F J * Y)
    (hz : eval (jet h x p Y u) P = 0) :
    eval (putSign (algebraMap ℂ F J) (jet h x R q u)) (both P) = 0 := by
  rw [bothCheck, Bool.and_eq_true] at hc
  rw [both, eval_poly _ hc.2, val_substitute _ _ hc.1, both_jet, hp, hq]
  exact signed_zero hs hj hz

end QS.PressurePlace.Face
