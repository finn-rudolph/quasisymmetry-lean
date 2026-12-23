module

public import QS.Lib.LargeTiltRowsScale
public import QS.Lib.LargeTiltRowsSection
public import QS.Lib.PressureInputTable

/-! Common finite test for `TransverseKernelRigidity` and `ParticularAlgebraicity`. The input rows
give Dα, D²β and 16 K M/G, respectively, in the unscaled coordinates. The calculation only
checks the support after subtracting the shared section and the specified linear terms. -/

@[expose] public section

namespace QS.LargeTilt.Rows

open Cert ActiveClock ActiveClock.Packed IndependentClock.Shell

noncomputable section

/-- Only the linear and quadratic terms have restricted y and ℓ powers.
Entries are lists of factors, using slots 6,7,9 for y,c,ℓ respectively. -/
def basic : List (List ℕ) := [[5],[12],[7],[6,5],[6,12],[6,7],[9,7]]
def slots := [[40],[41],[42]] ++ basic
def offSlots (s : List (List ℕ)) :=
  [[7],[6,7],[9,7]] ++ s.map (fun t => 9::6::t)

def fits (m : ℕ) : List ℕ → Bool
  | [] => RowLift.suppOk fixed 49 m
  | i::is => Nat.blt 0 (digit m i) && fits (m-256^i) is

def allowed (spin : Bool) (m : ℕ) :=
  let s := if spin then basic else slots
  let left := if spin then [[]] else slots
  let j := min (digit m 6) (digit m 9)
  left.any fun a => (offSlots s).any fun b =>
    (List.range (j+1)).any fun k => fits m (a ++ b ++ (List.replicate k [9,6]).flatten)

def normals : List ℕ := [7,5,12,40,41,42]

def high (m : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => match normals.find? (fun i => Nat.blt 0 (digit m i)) with
    | none => false
    | some i => high (m-256^i) n

def term (spin : Bool) (m : ℕ) : Bool :=
  let r := if spin then 1 else 2
  (Nat.blt 0 (digit m 7) && high (m-256^7) r) ||
    (Nat.blt 0 (digit m 9) && high (m-256^9) (r+1)) || allowed spin m

def goodRow (spin : Bool) (q : Packed) : Bool :=
  q.ok && Polar.uses q ([5,6,7,9,12,40,41,42] ++ fixed) &&
    q.terms.all (fun t => term spin t.2)

/-- The guard reductions use k·ki=1 (or K·ℓ=1) and n·ni=1.
Use 1 for both frequency slots in V. -/
def contract (p : Packed) : Packed :=
  ⟨sumAll (p.terms.map fun t => [(t.1,PressureInput.redCode t.2)]),p.ok⟩

/-- Particularity kills the four mode slots. Use the empty polynomial
for zero so that substitution removes the monomials containing a mode.
The singleton `const 0` would leave zero coefficients in the support. -/
def clearSlots : List (ℕ × Packed) :=
  [(0,const 1),(1,const 1),(4,const 1),(43,const 1),
    (19,raw []),(20,raw []),(21,raw []),(22,raw [])]

/-- Use five norm reductions and allow four powers of 1/(24G).
The common multiplier on the resulting row is 24⁹. -/
def scaled (n d : ℕ) (p : Packed) : Packed :=
  let q := rescale n d 4 (lower p 5)
  let r := q.substs clearSlots
  ⟨r.terms,r.ok && (List.range 6).all (fun j => (lower p j).ok)⟩

structure Profile where
  d : Packed
  h16 : Packed
  pole : Packed
  e : Packed
  f : Packed
  g : Packed
  n : Packed
  shift : Packed

def Profile.ok (p : Profile) :=
  [p.d,p.h16,p.pole,p.e,p.f,p.g,p.n,p.shift].all fun q => q.ok && Polar.uses q fixed

def Profile.rate (p : Profile) :=
  plus (const 1) (plus (prod [const 2,p.n,v 7,v 12,v 9])
    (times (Packed.sq (v 7)) (plus p.shift (neg (Packed.sq (times p.n (v 9)))))))

def Profile.t (p : Profile) :=
  times (times (v 9) (v 6)) (plus (times p.e (v 5)) (times p.f (v 12)))
def Profile.k (p : Profile) := prod [p.g,v 7,v 6]

def Profile.rad (p : Profile) :=
  plus (plus (prod [const (-8),p.rate,v 40]) (neg (radial.val.subst 50 p.d)))
    (plus (times (const 4) p.t) (times (const 6) p.k))

def Profile.ang (p : Profile) :=
  plus (prod [const (-64),p.rate,v 42]) (neg (spin.val.subst 50 p.d))

/-- The extra three linear terms are multiples of d. Removing them
for all d makes the same support test work before specializing. -/
def Profile.row (p : Profile) :=
  let base := plus (pressure.val.subst 50 p.d)
    (prod [p.h16,Packed.sq (v 6),plus (Packed.sq (v 5)) (Packed.sq (v 12))])
  let linear := plus (times (const 360) p.t) (times (const 108) p.k)
  let extra := prod [p.d,v 6,plus (times (const 4) p.t) (times (const 12) p.k)]
  plus (plus (neg base) (prod [const 12,p.pole,v 8])) (neg (plus linear extra))

def compare (n d : ℕ) (m : ℤ) (q r : Packed) :=
  contract (plus (times (const m) (scaled n d q)) (times (const (24^9)) r))

structure Input where
  degree : ℕ
  p : Profile
  A : Packed
  B : Packed
  M : Packed

def Input.test (i : Input) :=
  i.p.ok && goodRow false (compare i.degree 2 8 i.A i.p.rad) &&
    goodRow true (compare i.degree 3 32 i.B i.p.ang) &&
    goodRow false (compare i.degree 4 1 i.M i.p.row)

end
end QS.LargeTilt.Rows
