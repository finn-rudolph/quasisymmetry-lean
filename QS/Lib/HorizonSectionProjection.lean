module

public import QS.Lib.HorizonSectionSeed

/-! Fraction-free elimination of the five old columns. The last column
is tracked by the coefficient of W times the inverse frequency and
profile slot 29. Only the integer coefficients are used as pivots.
In particular the profile itself need not be a unit or even nonzero.
The last tests compare the *whole* projected rows with the expected
quadratics, including all of their linear terms. -/

@[expose] public section

namespace QS.IndependentClock.Horizon.Fiber.Test

open ActiveClock Packed Cert Pole.Formula

noncomputable section

def pick (m : ℕ) (p : Packed) : ℤ :=
  List.rec (motive := fun _ => ℤ) 0 (fun x _ r => bif Nat.beq x.2 m then x.1 else r) p.terms

def eliminate (m : ℕ) (p q : Packed) : Packed :=
  plus (times (const (pick m p)) q) (times (const (-(pick m q))) p)

def column : ℕ → ℕ
  | 0 => 256^1
  | 1 => 256^2
  | 2 => 256^3
  | 3 => 256^4
  | _ => 256^6 + 256^11 + 256^29

def sweep : ℕ → ℕ → Packed
  | 0, i => residual i
  | k+1, i => bif Nat.beq i k then sweep k i
              else eliminate (column k) (sweep k k) (sweep k i)

def linearDrop (m : ℕ) : Bool :=
  Nat.blt 0 (digit m 5) || Nat.blt 0 (digit m 6) ||
    (Nat.blt 0 (digit m 7) && (Nat.ble 2 (digit m 7) ||
      Nat.blt 0 (digit m 8) || Nat.blt 0 (digit m 9)))

/-- The selected entry of p is nonzero and the indicated linear
combination of p and q vanishes modulo the chosen error terms. -/
def test (drop : ℕ → Bool) (m : ℕ) (p q : Packed) : Bool :=
  let r := eliminate m p q
  (!intIsZero (pick m p)) && r.ok && r.terms.all (fun t => drop t.2)

def linear (i : ℕ) := test linearDrop (column i) (sweep 5 i) (Packed.v (i+1))

def quadratic (a b c : ℤ) : Term :=
  .times (.sq (.v 7)) (.plus (.times (.c a) (.sq profile)) (slope b c profile))

def targetP := quadratic 168096940864 480201974100 235197037281
def targetQ := quadratic 227240713397184 649687482039196 318167615745387

def projected (i : ℕ) (p : Term) :=
  test (fun _ => false) (2*256^7+2*256^37) (sweep 5 i) (pack p)

/-- The four linear solutions and the two projected equations used at H1.
The five pivots use rows 0 through 4, so P and Q need jets only through order 6. -/
def verify := (List.range 4).all linear && projected 5 targetP && projected 6 targetQ

end
end QS.IndependentClock.Horizon.Fiber.Test
