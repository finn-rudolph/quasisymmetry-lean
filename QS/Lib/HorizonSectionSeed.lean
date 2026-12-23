module

public import QS.Lib.HorizonSectionIterate

/-! Initial conditions for the two quotients. Our seven slots are
the four residuals from the linear solution, c, w/24 and y/3648.
The coordinate change uses the same solution in both quotients.
Inverse curvature, both transported pairs and all profiles stay free. -/

@[expose] public section

namespace QS.IndependentClock.Horizon.Fiber

open ActiveClock Pole.Formula

noncomputable section

def slope (d : ℤ) (b : ℤ) (z : Term) : Term :=
  .plus (.times (.c d) z) (.c b)

def alpha (z : Term) := slope 8320 (-21180) z
def beta (z : Term) := slope 89820 48195 z
def gamma (z : Term) := slope (-5798600) (-4297350) z
def theta (z : Term) := slope 7500 16875 z

open Term in
def profile : Term := add [Term.c 2,times (Term.c (-4)) (Term.v 25),
  times (Term.c 2) (Term.v 27),times (Term.c (-1)) (Term.v 37)]

def shift (i : ℕ) (k : ℤ) (r : Term) : Term :=
  .plus (.plus (.c k) (.v i)) (.times r (.v 7))

def initialForm : ℕ → Term
  | 0 | 1 | 43 => .c 1
  | 2 => .v 10
  | 3 => .v 11
  | 4 | 5 => .c 25
  | 6 => .times (.c 152) (.v 7)
  | 7 => .v 5
  | 8 => .v 6
  | 9 => .v 8
  | 10 | 11 => .c 0
  | 12 => .times (.times (.c (-1)) (.v 0)) (shift 4 25 (theta profile))
  | 19 => .v 9
  | 40 => shift 1 (-5) (alpha profile)
  | 41 => .times (.v 0) (shift 2 45 (beta profile))
  | 42 => .times (.v 0) (shift 3 (-2550) (gamma profile))
  | i => .v i

def seed (i : ℕ) := pack (initialForm i)

def Matches {R S : Type*} [CommRing R] [CommRing S] (π : R →+* S) (X : ℕ → R) (s : ℕ → S) :=
  ∀ i, primary i → value s (initialForm i) = π (X i)

def residual := Jet.jets seed 6

theorem residual_zero {R S : Type*} [CommRing R] [CommRing S]
    {Δ : Derivation ℤ R R} {X : ℕ → R} {s : ℕ → S} {π : R →+* S}
    (o : System Δ X) (h : Cut s) (he : Matches π X s) (i : ℕ) (hi : i ≤ 6) :
    Packed.Gives s (residual i) 0 :=
  Jet.jets_val h o (fun j hj => (he j hj) ▸ sound s (initialForm j)) 6 i hi

end
end QS.IndependentClock.Horizon.Fiber
