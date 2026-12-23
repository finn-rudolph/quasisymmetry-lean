module

public import QS.Data.AlgStarInputs
public import QS.Lib.ParticularPlaceSubstitute
import QS.Lib.CertSum

/-! A direct integer ideal-membership test for the two mixed products in the signed pressure
equation. Coefficients multiply the original rows in the order X,Y,B,V,A,d,h.
The two cases differ only in which additional equation holds. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.StarSeries.Mixed

open Cert PressurePlace Formula

noncomputable section

/-- Positive scale and multipliers indexed by the residual row, with the
extra index 24 reserved for W₀ in the pole case. -/
abbrev Witness := ℕ × List (ℕ × CPoly)

def atZeroV (p : CPoly) : CPoly :=
  p.filter fun t => Nat.beq (digit t.2 3) 0

def row (zero : Bool) (i : ℕ) : CPoly :=
  bif zero then (bif Nat.blt i 24 then atZeroV (residualRow i) else [])
  else bif Nat.blt i 24 then residualRow i else wRow

def pairs (zero : Bool) (ms : List (ℕ × CPoly)) : List (CPoly × CPoly) :=
  ms.map fun t => (t.2, row zero t.1)

def target (a b : ℕ) : Formula :=
  mul (Face.power (x 0) a) (Face.power (x 1) b)

def check (zero : Bool) (a b : ℕ) (s : Witness) : Bool :=
  Nat.blt 0 s.1 && (target a b).safe &&
    checkSum (([(Int.neg (Int.ofNat s.1),0)], (target a b).poly) :: pairs zero s.2)

variable {K : Type} [Field K] (u : ℕ → K)

theorem atZeroV_eval (hv : u 3 = 0) (p : CPoly) :
    eval u (atZeroV p) = eval u p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : digit t.2 3 = 0
    · simp only [atZeroV] at ih ⊢
      simp only [List.filter_cons, Nat.beq_eq, h, ↓reduceIte, eval_cons, ih]
    have hm : mono u t.2 = 0 := by
      rw [mono_eq_prod u (show t.2 ≤ t.2 + 4 by omega)]
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (show 3 < t.2 + 4 by omega))
      rw [hv, zero_pow h]
    simp only [atZeroV] at ih ⊢
    simp only [List.filter_cons, Nat.beq_eq, h, ↓reduceIte, eval_cons, hm, mul_zero, zero_add, ih]

theorem gives [CharZero K] {zero : Bool} {a b : ℕ} {s : Witness}
    (rows : ∀ i, eval u (row zero i) = 0) (hc : check zero a b s = true) :
    u 0 ^ a * u 1 ^ b = 0 := by
  simp only [check, Bool.and_eq_true, Nat.blt_eq] at hc
  have he := checkSum_sound u _ hc.2
  rw [List.map_cons, List.sum_cons] at he
  have hz : ((pairs zero s.2).map fun t => eval u t.1 * eval u t.2).sum = 0 := by
    simp [pairs, Function.comp_def, rows]
  rw [hz, add_zero] at he
  dsimp only at he
  rw [eval_cons, mono_zero, mul_one, eval_nil, add_zero, eval_poly u hc.1.2] at he
  have hn : (↑(Int.neg (Int.ofNat s.1)) : K) ≠ 0 := by
    exact Int.cast_ne_zero.mpr (neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr hc.1.1.ne'))
  have h := (mul_eq_zero.mp he).resolve_left hn
  simpa only [target, val, Face.val_power] using h

end

end QS.ParticularAlg.Fast.Branch.Signed.StarSeries.Mixed
