module

public import QS.Lib.ActiveClockFieldPolar

/-! Weighted layers of the two polar constraints. -/

@[expose] public section

namespace QS.ActiveClock.Polar

open Packed Cert RowLift

noncomputable section

def weight (m : ℕ) := digit m 40 + digit m 41 + 2 * digit m 42 + digit m 44 + 2 * (digit m 45 + digit m 46) + 3 * (digit m 47 + digit m 48)

def piece (p : Packed) (n : ℕ) : Packed :=
  raw (p.terms.filter fun a => Nat.beq (weight a.2) n)

def above (p : Packed) (n : ℕ) : Packed :=
  raw (p.terms.filter fun a => Nat.ble n (weight a.2))

def allowed := [0,1,2,3,4,5,12,19,20,21,22,25,26,27,28,29,30,35,36,37,40,41,42,43,44,45,46,47,48]

def limit (p : Packed) (n : ℕ) : Bool :=
  suppOk allowed 49 (orAll p.terms) && p.terms.all (fun a => Nat.ble (weight a.2) n)

def principal := prod [const 48, sq (v 1), G,
  plus (times (const 4) (sq (sq A))) (sq H)]

theorem polar_limits : limit L 1 = true ∧ limit B 2 = true := by decide +kernel

theorem principal_check : limit M 4 = true ∧ check (piece M 4) principal = true := by
  decide +kernel

def topM := above M 2
def topB := above B 1
def V := plus (topM.diff frame consts) (prod [const 6, A, topM])

end

end QS.ActiveClock.Polar
