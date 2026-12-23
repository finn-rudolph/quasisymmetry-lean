module

public import QS.Proofs.AlgFastRowsSource
public import QS.Lib.ParticularPlacePair
import QS.Lib.CertSum

/-! Regularity of the seventh-weight row in the signed chart.

Keep the ordinary jets unless the weight exceeds five and there is no
positive k power. Only there do we need the two half jets of `ParticularPlaces`.
After collection *each* of the latter monomials contains both signs.
This will supply a factor (1+t)(1-t) without any localization at 1+t.
All checks here start at the full residual. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.NRow

open Cert PressurePlace PressurePlace.Face

noncomputable section

/-- On the particular data this evaluates to 360 times the residual. -/
def full : CPoly := rowN ++ negP Lift.remainder

/-- Nonnegative weight, leaving inverse curvature for a power of ℓ. -/
def cost : ℕ → ℕ
  | 0 | 4 | 5 | 12 => 1
  | 6 | 13 => 2
  | 7 | 14 => 3
  | 8 | 15 => 4
  | 9 | 16 => 5
  | 10 | 17 => 6
  | 11 | 18 => 7
  | _ => 0

def leftSlot (i : ℕ) := if 5 ≤ i ∧ i < 12 then 1 else 0
def rightSlot (i : ℕ) := if 12 ≤ i ∧ i < 19 then 1 else 0

def degree (m : ℕ) := Weight.total cost m 19
def plusCount (m : ℕ) := Weight.total leftSlot m 19
def minusCount (m : ℕ) := Weight.total rightSlot m 19

def high (m : ℕ) : Bool := Nat.blt 5 (degree m) && Nat.beq (digit m 0) 0

def ordinary := full.filter fun e => !high e.2
def exceptional := full.filter fun e => high e.2
def paired := both exceptional

def fits (pair : Bool) (p : CPoly) : Bool :=
  p.all fun e =>
    let m := e.2
    Nat.beq (digit m 0 % 2) 0 && Nat.beq (digit m 1 % 2) 0 && Nat.ble (degree m) 7 &&
      (bif pair then Nat.beq (digit m 0) 0 && Nat.blt 0 (plusCount m) && Nat.blt 0 (minusCount m)
       else Nat.blt 0 (digit m 0) || Nat.ble (degree m) 5)

/-- The only finite check required for the lift. The two substitution
guards include the input range and all no-carry conditions. -/
theorem bands : (fits false ordinary && checkSign exceptional &&
    bothCheck exceptional && fits true paired) = true := by decide +kernel

theorem plain : fits false ordinary = true := by
  have h := bands
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

theorem mixed : fits true paired = true := by
  have h := bands
  rw [Bool.and_eq_true] at h
  exact h.2

theorem split (z : ℕ → Germ) :
    eval z full = eval z ordinary + eval z exceptional := by
  unfold ordinary exceptional
  generalize full = p
  induction p with
  | nil => simp
  | cons t p ih =>
    cases h : high t.2 <;> simp only [List.filter_cons,h,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,eval_cons,ih] <;> ac_rfl

/-- Use the checked integral change of input twice, first from T to
p−jT and then to the two half jets. -/
theorem change_jet (z : ℕ → Germ) (hj : z 19 ^ 2 = -1) :
    eval z paired = eval (fun i => (signedVar i).val (fun r => (bothVar r).val z)) exceptional := by
  have h := bands
  simp only [Bool.and_eq_true] at h
  have hb := h.1.2
  rw [bothCheck,Bool.and_eq_true] at hb
  rw [paired,both,Formula.eval_poly _ hb.2,val_substitute _ _ hb.1]
  exact signPoly_eval h.1.1.2 (fun r => (bothVar r).val z) hj

end

end QS.ParticularAlg.Fast.Branch.Signed.NRow
