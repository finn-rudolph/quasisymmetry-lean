module

public import QS.Proofs.PlaceZeroSignedBase
public import QS.Lib.CertDeriv
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The slow coordinates are s = x - Jn/k², L = p - x and W = (p - JY)/k².
Thus V = 2JnW. Differentiate in the existing polynomial calculus,
with no assumption on the derivatives of the last slots of a truncated jet. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero.Slow

open scoped LaurentSeries WithZero
open Face Cert Rows

open Formula

noncomputable section

def K := power (x 0) 2
def V := mul (c 2) (mul jn (x 12))
def ds := add (add (power (x 4) 2) (power (x 2) 2)) V
def dk := mul (x 0) (x 5)
def dinv := mul (c (-1)) (mul (x 1) (x 5))

def rates : List (ℕ × CPoly) :=
  [(0, dk.poly), (1, dinv.poly), (4, ds.poly),
    (5, (x 6).poly), (6, (x 7).poly), (7, (x 8).poly), (8, (x 9).poly),
    (9, (x 10).poly), (10, (x 11).poly), (12, (x 13).poly), (13, (x 14).poly),
    (14, (x 15).poly), (15, (x 16).poly), (16, (x 17).poly), (17, (x 18).poly)]

def delta (p : CPoly) := reduce (derivD 0 0 rates p)

def derivOk (p : CPoly) :=
  decide (digit (orAll p) 11 = 0 ∧ digit (orAll p) 18 = 0) &&
    checkDeriv 0 0 rates p (derivD 0 0 rates p)

def jetsOk (p : CPoly) : ℕ → Bool
  | 0 => true
  | j+1 => derivOk p && jetsOk (delta p) j

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y R q t s g : F} {h : Curve F k}
  {u : ℕ → ℂ} {v : Valuation F ℤᵐ⁰} {J : ℂ}
variable {L W : F}

structure Data (h : Curve F k) (u : ℕ → ℂ) (J : ℂ) (s L W : F) : Prop where
  nk : k ≠ 0
  hn : u 2 * u 3 = 1
  hj : J ^ 2 = -1
  speed : h.diff k = k * L
  tilt : h.diff s = s ^ 2 + (algebraMap ℂ F (u 2)) ^ 2 + 2 * algebraMap ℂ F (J * u 2) * W

def arclength (h : Curve F k) : Derivation ℤ F F :=
  let f : F →+ F := ⟨⟨h.diff, h.diff_zero⟩, h.diff_add⟩
  Derivation.mk' f.toIntLinearMap fun a b => by
    change h.diff (a * b) = a * h.diff b + b * h.diff a
    rw [h.diff_mul]
    ring

namespace Data

variable (d : Data h u J s L W)

include d

theorem valid : Valid (inputs h u J s L W) := valid_inputs d.nk d.hn d.hj

theorem model (c : ℕ × CPoly) (hc : c ∈ rates) :
    eval (inputs h u J s L W) c.2 = mono (inputs h u J s L W) (dropVar 0 c.1) *
      arclength h (inputs h u J s L W c.1) := by
  simp only [dropVar, digit, Nat.zero_div, Nat.zero_mod, ↓reduceIte, mono_zero, one_mul]
  simp only [rates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · rw [eval_poly _ (show dk.safe = true by decide +kernel)]
    exact d.speed.symm
  · rw [eval_poly _ (show dinv.safe = true by decide +kernel)]
    change ((-1 : ℤ) : F) * (k⁻¹ * L) = h.diff k⁻¹
    rw [h.diff_inv k d.nk, d.speed, mul_div_cancel_left₀ _ d.nk]
    push_cast
    ring
  · rw [eval_poly _ (show ds.safe = true by decide +kernel)]
    change (Formula.val (inputs h u J s L W) ds) = h.diff s
    norm_num [d.tilt, ds, V, jn, val, val_power, inputs, jet, putSign, map_mul]
    ring
  all_goals
    rw [eval_poly _ (by decide +kernel)]
    rfl

omit d in
theorem fixed {p : CPoly} (ho : digit (orAll p) 11 = 0 ∧ digit (orAll p) 18 = 0)
    (i : ℕ) (hi : i ∉ rates.map Prod.fst)
    (hi' : digit (orAll p) i ≠ 0 ∨ digit 0 i ≠ 0) :
    arclength h (inputs h u J s L W i) = 0 := by
  have hn : digit (orAll p) i ≠ 0 := hi'.resolve_right (by simp [digit])
  change h.diff _ = 0
  have h11 : i ≠ 11 := fun he => hn (he.symm ▸ ho.1)
  have h18 : i ≠ 18 := fun he => hn (he.symm ▸ ho.2)
  have hl : rates.map Prod.fst = [0,1,4,5,6,7,8,9,10,12,13,14,15,16,17] := rfl
  rw [hl] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  have his : i = 2 ∨ i = 3 ∨ 19 ≤ i := by omega
  rcases his with rfl | rfl | his
  · exact h.diff_const _
  · exact h.diff_const _
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le his
  rw [Nat.add_comm]
  match j with
  | 0 => exact h.diff_const _
  | 1 | 2 | 3 | 4 | 5 => exact h.diff_zero
  | l+6 =>
    rw [show l + 6 + 19 = l + 25 by omega]
    unfold inputs putSign
    rw [ite_eq_right (by omega)]
    exact h.diff_const _

theorem delta_eval {p : CPoly} (hp : derivOk p = true) :
    eval (inputs h u J s L W) (delta p) = h.diff (eval (inputs h u J s L W) p) := by
  simp only [derivOk, Bool.and_eq_true, decide_eq_true_eq] at hp
  have hv := d.valid
  rw [delta, reduce_field _ hv.first hv.second hv.sign,
    checkDeriv_sound_supp _ _ _ _ _ hp.2 _ (arclength h) d.model (fixed hp.1)]
  simp only [mono_zero, one_mul, Nat.cast_zero, zero_mul, sub_zero]
  rfl

theorem iterate_eval {p : CPoly} {n i : ℕ} (hp : jetsOk p n = true) (hi : i ≤ n) :
    eval (inputs h u J s L W) (delta^[i] p) = h.diff^[i] (eval (inputs h u J s L W) p) := by
  induction i generalizing p n with
  | zero => rfl
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [jetsOk, Bool.and_eq_true] at hp
      rw [Function.iterate_succ_apply, ih hp.2 (by omega), d.delta_eval hp.1,
        Function.iterate_succ_apply h.diff]

end Data

end

end QS.PressurePlace.SignedZero.Slow
