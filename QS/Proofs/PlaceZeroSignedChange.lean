module

public import QS.Proofs.PlaceZeroSignedDeriv
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Changing all derivatives of p and q simultaneously. At order j we insert the
j-th derivative of s + Jn/k² + L and k² W, respectively. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero.Slow

open scoped LaurentSeries WithZero
open Face Cert Rows

open Formula
noncomputable section

def startX := add (x 4) pole
def startP := add startX (x 5)
def startQ := mul K (x 12)

def asFormula (P : CPoly) := substitute Formula.x 39 P

def changeVar (i : ℕ) :=
  if i = 4 then startX
  else if 5 ≤ i ∧ i < 12 then asFormula (delta^[i - 5] startP.poly)
  else if 12 ≤ i ∧ i < 19 then asFormula (delta^[i - 12] startQ.poly)
  else x i

def raw (P : CPoly) := subRow changeVar (signPoly P)

def generated (p : CPoly) :=
  jetsOk p 6 && (List.range 7).all (fun i => (delta^[i] p).all fun t => decide (t.2 < 256^39))

theorem p_generated : generated startP.poly = true := by decide +kernel
theorem q_generated : generated startQ.poly = true := by decide +kernel

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y R q t s g : F} {h : Curve F k}
  {u : ℕ → ℂ} {v : Valuation F ℤᵐ⁰} {J : ℂ}
variable {L W : F}

namespace Data

variable (d : Data h u J s L W)
include d

theorem represent {A : Formula} {j : ℕ} (hp : generated A.poly = true)
    (ha : A.safe = true) (hj : j ≤ 6) :
    (asFormula (delta^[j] A.poly)).val (inputs h u J s L W) =
      h.diff^[j] (A.val (inputs h u J s L W)) := by
  rw [generated, Bool.and_eq_true, List.all_eq_true] at hp
  rw [asFormula, val_substitute _ _ (hp.2 j (List.mem_range.mpr (by omega)))]
  change eval (inputs h u J s L W) _ = _
  rw [d.iterate_eval hp.1 hj, eval_poly _ ha]

theorem change_eval (hx : s = x - algebraMap ℂ F (J * u 2) / k ^ 2)
    (hl : L = p - x) (hw : W = (p - algebraMap ℂ F J * Y) / k ^ 2) :
    (fun i => (changeVar i).val (inputs h u J s L W)) =
      inputs h u J x p (p - algebraMap ℂ F J * Y) := by
  have he : startX.val (inputs h u J s L W) = x := by
    norm_num [startX, inputs, putSign, jet, val, jn, pole, val_power, hx, map_mul,
      inv_pow, div_eq_mul_inv]
  have hp (j : ℕ) (hj : j ≤ 6) :
      (asFormula (delta^[j] startP.poly)).val (inputs h u J s L W) = h.diff^[j] p := by
    rw [d.represent p_generated (by decide +kernel) hj]
    congr 1
    change startX.val (inputs h u J s L W) + L = p
    rw [he,hl,add_sub_cancel]
  have hq (j : ℕ) (hj : j ≤ 6) :
      (asFormula (delta^[j] startQ.poly)).val (inputs h u J s L W) =
        h.diff^[j] (p - algebraMap ℂ F J * Y) := by
    rw [d.represent q_generated (by decide +kernel) hj]
    congr 1
    rw [startQ, val, K, val_power]
    change k ^ 2 * W = _
    rw [hw, mul_div_cancel₀ _ (pow_ne_zero 2 d.nk)]
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 19 | 20 | 21 | 22 | 23 | 24 => rfl
  | 4 => exact he
  | 5 => exact hp 0 (by decide)
  | 6 => exact hp 1 (by decide)
  | 7 => exact hp 2 (by decide)
  | 8 => exact hp 3 (by decide)
  | 9 => exact hp 4 (by decide)
  | 10 => exact hp 5 (by decide)
  | 11 => exact hp 6 (by decide)
  | 12 => exact hq 0 (by decide)
  | 13 => exact hq 1 (by decide)
  | 14 => exact hq 2 (by decide)
  | 15 => exact hq 3 (by decide)
  | 16 => exact hq 4 (by decide)
  | 17 => exact hq 5 (by decide)
  | 18 => exact hq 6 (by decide)
  | i + 25 =>
    simp only [changeVar, show i + 25 ≠ 4 by omega, show ¬i+25 < 12 by omega,
      show ¬i+25 < 19 by omega, and_false, ↓reduceIte, val]
    rfl

theorem raw_zero {P : CPoly} (hx : s = x - algebraMap ℂ F (J * u 2) / k ^ 2)
    (hl : L = p - x) (hw : W = (p - algebraMap ℂ F J * Y) / k ^ 2)
    (hc : subOk changeVar (signPoly P) = true) (hs : checkSign P = true)
    (hz : eval (jet h x p Y u) P = 0) :
    eval (inputs h u J s L W) (raw P) = 0 := by
  rw [raw, sub_eval d.valid hc, d.change_eval hx hl hw]
  exact signed_zero hs d.hj hz

end Data
end

end QS.PressurePlace.SignedZero.Slow
