module

public import QS.Lib.CertPoly

/-! Checking polynomial identities by kernel reduction. The functions use `List.rec`, `Nat.rec` and
operations on `Nat` and `Int` for evaluation by `decide +kernel`. They are marked
`noncomputable`.

* `checkSum cs` checks that the products `q * X` over the pairs `(q, X)` in `cs` sum to zero.
* `checkDeriv B k comps P Q` checks that `Q` is the derivative of `P` at depth `k` for bias
  monomial `B` and derivation with components `comps`. See `QS.Cert.checkDeriv_sound`.

Multiplication of codes requires every digit sum to be below 256. The checker verifies this on
the bitwise OR of all codes of each factor (`orAll`, `noCarry`). -/

@[expose] public section

namespace QS.Cert

noncomputable section

/-- `true` iff the integer is zero. -/
def intIsZero (z : ℤ) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun n => Nat.beq n 0) (fun _ => false) z

/-- `true` iff the list is empty. -/
def isNil (p : CPoly) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) p

/-- Merge the term `x` into the sorted list `ys`; `k` merges the rest of the first list. -/
def addAux (x : ℤ × ℕ) (k : CPoly → CPoly) (ys : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) (x :: k [])
    (fun y ys r =>
      bif Nat.blt x.2 y.2 then x :: k (y :: ys)
      else bif Nat.beq x.2 y.2 then
        (bif intIsZero (Int.add x.1 y.1) then k ys else (Int.add x.1 y.1, x.2) :: k ys)
      else y :: r) ys

/-- The sum of two polynomials, merged by code; a sum of coefficients equal to zero is dropped. -/
def addP (xs : CPoly) : CPoly → CPoly :=
  List.rec (motive := fun _ => CPoly → CPoly) (fun ys => ys) (fun x _ r => addAux x r) xs

/-- The product with the term `c * X^m`: every code is shifted by `m`. -/
def shiftP (c : ℤ) (m : ℕ) (p : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) [] (fun t _ r => (Int.mul c t.1, Nat.add m t.2) :: r) p

/-- The negative of a polynomial. -/
def negP (p : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) [] (fun t _ r => (Int.neg t.1, t.2) :: r) p

/-- One round of a balanced sum: neighbours are added in pairs. -/
def pairUp (ps : List CPoly) : List CPoly :=
  (List.rec (motive := fun _ => Option CPoly → List CPoly)
    (fun o => Option.rec (motive := fun _ => List CPoly) [] (fun p => [p]) o)
    (fun p _ r o => Option.rec (motive := fun _ => List CPoly) (r (some p)) (fun q => addP q p :: r none) o)
    ps) none

/-- `n` rounds of `pairUp`, then the rest added in a row. -/
def sumRounds (n : ℕ) : List CPoly → CPoly :=
  Nat.rec (motive := fun _ => List CPoly → CPoly)
    (fun ps => List.rec (motive := fun _ => CPoly) [] (fun p _ r => addP p r) ps)
    (fun _ r ps => List.rec (motive := fun _ => CPoly) []
      (fun p rest _ => List.rec (motive := fun _ => CPoly) p (fun _ _ _ => r (pairUp ps)) rest) ps) n

/-- The balanced sum of a list of polynomials. -/
def sumAll (ps : List CPoly) : CPoly := sumRounds ps.length ps

/-- The product of two polynomials: the balanced sum of the shifted copies of `p`, one per term of `q`. -/
def mulP (q p : CPoly) : CPoly :=
  sumAll (List.rec (motive := fun _ => List CPoly) [] (fun t _ r => shiftP t.1 t.2 p :: r) q)

/-- The bitwise or of all codes of `p`: each of its digits is at least the same digit of every code of `p`. -/
def orAll (p : CPoly) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun t _ r => Nat.lor t.2 r) p

/-- `true` iff, within `n` digits, one of `a`, `b` runs out (becomes `0`) and every digit sum before is
below 256. -/
def noCarryN (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun a b => Nat.beq a 0 || Nat.beq b 0)
    (fun _ r a b => Nat.beq a 0 || Nat.beq b 0 ||
      (Nat.blt (Nat.add (Nat.mod a 256) (Nat.mod b 256)) 256 && r (Nat.div a 256) (Nat.div b 256))) n

/-- `true` only if every digit sum of `a` and `b` is below 256, so that adding the codes adds the
exponents (checked over at most 256 digits, that is 256 variables). -/
def noCarry (a b : ℕ) : Bool := noCarryN 256 a b

/-- Every product of a term of `q` with a term of `X` adds exponents without carry. -/
def pairsOk (cs : List (CPoly × CPoly)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun c _ r => noCarry (orAll c.1) (orAll c.2) && r) cs

/-- **The sum check.** `true` iff every pair passes the carry check and the sum of the products `q * X`
over the pairs `(q, X)` merges to the empty list. -/
def checkSum (cs : List (CPoly × CPoly)) : Bool :=
  pairsOk cs && isNil (sumAll (List.rec (motive := fun _ => List CPoly) [] (fun c _ r => mulP c.1 c.2 :: r) cs))

/-- The part of the derivative of `p` for one variable, with `u = 256 ^ j`: a term whose digit `f`
equals `b` is dropped, any other becomes `(c * (f - b), m - sub)`. With `b = 0, sub = u` this is the
partial derivative in variable `j`; with `sub = 0` it is the Euler operator `x_j ∂_j - b`. -/
def derivP (u b sub : ℕ) (p : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) []
    (fun t _ r =>
      bif Nat.beq (Nat.mod (Nat.div t.2 u) 256) b then r
      else (Int.mul t.1 (Int.subNatNat (Nat.mod (Nat.div t.2 u) 256) b), Nat.sub t.2 sub) :: r) p

/-- The derivative part of variable `j` at depth `k` for the bias `B`: the partial derivative if digit `j`
of `B` is zero, else the Euler operator minus `k` times that digit. -/
def derivVar (B k j : ℕ) (p : CPoly) : CPoly :=
  bif Nat.beq (Nat.mod (Nat.div B (Nat.pow 256 j)) 256) 0 then derivP (Nat.pow 256 j) 0 (Nat.pow 256 j) p
  else derivP (Nat.pow 256 j) (Nat.mul k (Nat.mod (Nat.div B (Nat.pow 256 j)) 256)) 0 p

/-- The derivative at depth `k`: the balanced sum over the components `(j, F)` of `derivVar B k j p * F`. -/
def derivD (B k : ℕ) (comps : List (ℕ × CPoly)) (p : CPoly) : CPoly :=
  sumAll (List.rec (motive := fun _ => List CPoly) []
    (fun comp _ r =>
      List.rec (motive := fun _ => List CPoly) r
        (fun t _ r' => shiftP t.1 t.2 (derivVar B k comp.1 p) :: r') comp.2) comps)

/-- The components have strictly increasing variables (from `lo` on), and every product of a term of `p`
with a term of a component adds exponents without carry. -/
def compsOk (p : CPoly) (comps : List (ℕ × CPoly)) (lo : ℕ) : Bool :=
  (List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun comp _ r lo => Nat.ble lo comp.1 && noCarry (orAll p) (orAll comp.2) && r (Nat.succ comp.1))
    comps) lo

/-- **The derivation check.** `true` iff the components pass `compsOk` and `derivD B k comps P - Q` merges to
the empty list. -/
def checkDeriv (B k : ℕ) (comps : List (ℕ × CPoly)) (P Q : CPoly) : Bool :=
  compsOk P comps 0 && isNil (addP (derivD B k comps P) (negP Q))

end

end QS.Cert
