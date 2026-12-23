module

public import QS.Proofs.PlaceZeroSignedQuarticFace
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Substitute the two signed jets and the three profile restrictions
before computing the upper weight of C₄₂. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero.Quartic

open scoped LaurentSeries WithZero
open Cert Rows Face

noncomputable section

open Formula

theorem plug_val {E : Type*} [Field E] (z : ℕ → E) (σ : ℕ → Formula) (f : Formula) :
    (plug σ f).val z = f.val (fun i => (σ i).val z) := by
  induction f <;> simp_all only [val, plug]

theorem move_scaled {E : Type*} [Field E] (z : ℕ → E) (r q : E) :
    (fun i => (move (-1) i).val (scaled z r q)) = scaled (fun i => (move (-1) i).val z) r q := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 => rfl
  | i + 22 =>
    simp only [move, bothVar, show i + 22 ≠ 4 by omega, show ¬i + 22 < 5 by omega,
      show ¬i + 22 < 12 by omega, show ¬i + 22 < 19 by omega, ↓reduceIte, val]
    rfl

theorem signed_scaled {E : Type*} [Field E] (z : ℕ → E) (r q : E) :
    (fun i => (signedVar i).val (scaled z r q)) = (fun i => (signedVar i).val z) := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 => rfl
  | i + 25 =>
    simp only [signedVar, show ¬i + 25 < 12 by omega, show ¬i + 25 < 19 by omega,
      show ¬i + 25 < 25 by omega, ↓reduceIte, val, scaled, show i + 25 ≠ 20 by omega,
      show i + 25 ≠ 21 by omega]

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y R q t : F} {h : Curve F k}
  {u : ℕ → ℂ} {v : Valuation F ℤᵐ⁰} {J A : ℂ}

def jet7 (h : Curve F k) (x p Y : F) (u : ℕ → ℂ) :=
  put7 (jet h x p Y u) (h.diff^[7] p) (h.diff^[7] Y)

def inputs7 (h : Curve F k) (u : ℕ → ℂ) (J : ℂ) (t R q : F) :=
  scaled (inputs h u J t R q) (k ^ 15 * h.diff^[7] R) (k ^ 10 * h.diff^[7] q)

theorem special_eval (hb : u 26 = 0) (hi : u 35 = 0) (ha : 2*u 27-4*u 25-u 37 = 0)
    (hc : u 40 = 0) (hd : u 41 = 0) :
    (fun i => (special i).val (jet h x p Y u)) = jet h x p Y u := by
  funext i
  unfold special
  split
  · rename_i hh
    rcases hh with rfl | rfl | rfl | rfl <;> norm_num [zeroF, val, jet, hb, hi, hc, hd]
  split
  · subst i
    norm_num [val, jet, ← sub_eq_zero.mp ha, map_sub, map_mul, map_ofNat, sub_eq_add_neg]
  rfl

theorem low_eval (h : Curve F k) (hj : J ^ 2 = -1)
    (hp : R + q = p) (hq : q + q = p - algebraMap ℂ F J * Y)
    (hb : u 26 = 0) (hi : u 35 = 0) (ha : 2*u 27-4*u 25-u 37 = 0)
    (hc : u 40 = 0) (hd : u 41 = 0)
    (ht : t = x - algebraMap ℂ F (-J * u 2) / k ^ 2) :
    (fun i => (lowProject i).val (inputs7 h u J t R q)) = jet h x p Y u := by
  have he : t = x - ((-1 : ℤ) : F) * algebraMap ℂ F (J * u 2) / k ^ 2 := by
    simp [ht, neg_mul]
  simp only [lowProject, plug_val, inputs7]
  rw [move_scaled, move_eval he, hp, hq, signed_scaled]
  unfold inputs
  rw [signed_jet h x p Y hj u, special_eval hb hi ha hc hd]

-- The substitution proof expands the projected jet and both seventh derivatives.
set_option maxHeartbeats 600000 in
theorem project_zero {P : CPoly} (nk : k ≠ 0) (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (hp : R + q = p) (hq : q + q = p - algebraMap ℂ F J * Y)
    (hb : u 26 = 0) (hi : u 35 = 0) (ha : 2*u 27-4*u 25-u 37 = 0)
    (hc : u 40 = 0) (hd : u 41 = 0)
    (ht : t = x - algebraMap ℂ F (-J * u 2) / k ^ 2)
    (hs : validE P = true) (hz : eval (jet7 h x p Y u) P = 0) :
    eval (inputs7 h u J t R q) (movedE P) = 0 := by
  have hv := valid_inputs (h := h) (t := t) (R := R) (q := q) nk hn hj
  have hv7 : Valid (inputs7 h u J t R q) := ⟨hv.first, hv.second, hv.sign⟩
  have e1 : inputs7 h u J t R q 1 = k⁻¹ := rfl
  have e20 : inputs7 h u J t R q 20 = k ^ 15 * h.diff^[7] R := rfl
  have e21 : inputs7 h u J t R q 21 = k ^ 10 * h.diff^[7] q := rfl
  have er : R7.val (inputs7 h u J t R q) = h.diff^[7] R := by
    rw [R7, val, val_power, val, val, e1, e20]
    rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ nk)]
  have eq : Q7.val (inputs7 h u J t R q) = h.diff^[7] q := by
    rw [Q7, val, val_power, val, val, e1, e21]
    rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ nk)]
  rw [validE, Bool.and_eq_true] at hs
  rw [movedE, reduce_field _ hv7.first hv7.second hv7.sign, eval_poly _ hs.2,
    val_substitute _ _ hs.1, ← hz]
  congr 1
  funext i
  simp only [project, jet7, put7]
  split
  · rw [val, er, eq, add_iter, hp]
  split
  · simp only [val, eq, er]
    change algebraMap ℂ F J * _ = _
    have hy := signed_iter h p Y hj 7
    rw [← hq, ← hp, ← add_iter, ← add_iter] at hy
    push_cast
    linear_combination hy
  exact congrFun (low_eval h hj hp hq hb hi ha hc hd ht) i

end

end QS.PressurePlace.SignedZero.Quartic
