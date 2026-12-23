module

public import QS.Proofs.AlgStarField
public import QS.Lib.AlgStarJet

/-! The equilibrium on the finite tilted family, in the p chart. Compute
one trial jet over ℤ[U,V,d,h] directly from the signed field. Verify it by
substitution and compare just four coefficients of (δ−mRate)R. Here U is
the fourth coefficient of Y and V the sixth coefficient of t. -/

@[expose] public section

namespace QS.Isotropic.Check

open ParticularAlg.Fast.Branch.Signed.StarSeries Cert PressurePlace SeriesJet

noncomputable section

/-- A rescaling of the parameter clearing the jet denominators. -/
def γ : ℕ := 6439530638310

def variableAt (i n : ℕ) : CPoly := [(Int.ofNat (Nat.pow γ n), Nat.pow 256 i)]

def symbol (i : ℕ) : Jet := fun n => .raw (bif Nat.beq n 0 then variableAt i 0 else [])

def start := args (const (-2)) (const 1) (const 1) (const 3) (const (-6)) (const 0)
    (symbol 2) (symbol 3)

def times (a : ℤ) (p : CPoly) := bif intIsZero a then [] else shiftP a 0 p

def divide (k : ℤ) (p : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) [] (fun t _ r => (Int.ediv t.1 k,t.2) :: r) p

/-- Adjugate of n minus the four by four block on x,a,b,s. The remaining
two equations are scalar, with resonances at 4 and 6. The solver is used
only to propose a jet. No division in this function needs to be trusted. -/
def solve (old : ℕ → Jet) (j i : ℕ) : CPoly :=
  let n := Int.ofNat j
  let src := fun k => (SeriesJet.subst old (velocity k) j).poly
  let T := bif Nat.beq j 6 then variableAt 1 6 else divide (32*(n-6)) (src 1)
  let Y := bif Nat.beq j 4 then variableAt 0 4 else divide (32*(n-4)) (src 5)
  let dY := mulP (variableAt 2 0) Y
  let X := addP (src 0) (times (-192) T)
  let A := addP (addP (src 2) (times 96 T)) (addP (times (-16) dY) (times (-32) Y))
  let B := addP (src 3) (times 288 T)
  let S := addP (addP (src 4) (times (-672) T)) (addP (times 64 dY) (times 160 Y))
  let dot := fun u v w z => divide (32*(n+2)*(n*n*n-6*n*n-n+24))
    (addP (addP (times u X) (times v A)) (addP (times w B) (times z S)))
  args
    (dot (n*n*n-6*n*n+n-10) (2*(n-8)*(n+3)) (-2*(n-3)*(n+1)) (-2*(n+1)))
    T
    (dot (n*n-8*n+24) (n*n*n-6*n*n-2*n+48) (n*(n-3)) n)
    (dot (7*n+58) (-3*n*n+32*n+96) ((n-3)*(n*n+4*n+2)) (n*n+4*n+2))
    (dot (10*n*n-n-218) (29*n*n-70*n-336) (n*n+13*n-18) (n*n*n-n*n-15*n-10))
    Y [] [] i

def extend (old : ℕ → Jet) (n : ℕ) : ℕ → Jet := fun i m =>
  bif Nat.beq m n then Value.raw (solve old n i) else old i m

def expand : ℕ → ℕ → Jet := Nat.rec start fun k old =>
    extend old (Nat.add 4 (Nat.mul 2 k))

def state := expand 8

def all (p : ℕ → Bool) : ℕ → Bool := Nat.rec true (fun i r => r && p i)

def fields (n : ℕ) : Bool :=
  all (fun i => (SeriesJet.subst state (velocity i) n).equal
    (scale 32 (SeriesJet.euler (state i)) n)) 6

def residual : Jet :=
  let R := SeriesJet.subst state rForm
  add (SeriesJet.euler R) (neg (mul (SeriesJet.subst state mRate) R))

open Formula in
def fourth := Formula.mul (sc (-512) (x 0)) (Formula.add (sc 4 (x 2)) (c 9))

open Formula in
def tenth := Formula.mul (sc (-128) (Formula.mul (x 0) (x 1)))
  (Formula.add (sc 80510 (x 2)) (c 192237))

open Formula in
def sixteenth :=
  let D := x 2
  let U := x 0
  let V := x 1
  let f := Formula.add (sc 26099005603840 D) (c 133468778708352)
  let g := Formula.add (Formula.mul f D) (c 240237692347248)
  let a := Formula.add (Formula.mul g D) (c 184915155493440)
  let b := Formula.add (Formula.mul a D) (c 52261991066979)
  let e := Formula.add (sc 12005029123706880 D) (c 27936960204902400)
  sc (-1) (Formula.mul U (Formula.add (Formula.mul (Formula.mul (Formula.mul U U) U) b)
    (Formula.mul (Formula.mul V V) e)))

open Formula in
def eighteenth :=
  let D := x 2
  let U := x 0
  let V := x 1
  let H := x 3
  let f := Formula.add (sc 41607575761812832 D) (c 168999697734476688)
  let g := Formula.add (Formula.mul f D) (c 157106733525101160)
  let a := Formula.add (sc 5785926485230080 D) (c 5105229251673600)
  let b := Formula.add (Formula.add (Formula.mul g D) (c 36291050215012449)) (Formula.mul a H)
  sc (-1) (Formula.mul V (Formula.add (Formula.mul (Formula.mul (Formula.mul U U) U) b)
    (sc (-56064896460748800) (Formula.mul V V))))

def compare (n : ℕ) (k : ℤ) (f : Formula) : Bool :=
  (scale k residual n).equal
    (scale (Int.ofNat (Nat.pow γ n)) (SeriesJet.subst symbol f) 0)

def test : Bool :=
  all fields 19 &&
  compare 4 1 fourth &&
  compare 10 1863 tenth &&
  compare 16 880098488640 sixteenth &&
  compare 18 47861524234440 eighteenth

/- As in `AlgStarDirect`, reduce n−i before reading that coefficient.
This lets different summands share the same lower jet in the kernel.
The identities hold for arbitrary jets, including the carry checks. -/
private def pick (a : Jet) : Jet := Nat.rec (a 0) fun i _ => a (i+1)

private theorem pick_eq (a : Jet) : pick a = a := by
  funext i
  cases i <;> rfl

private def conv (a b : Jet) : Jet := fun n =>
  SeriesJet.sum (fun i => (a i).mul (pick b (Nat.sub n i))) (Nat.succ n)

private theorem conv_eq : conv = SeriesJet.mul := by
  funext a b n
  simp only [conv,pick_eq,SeriesJet.mul]

private def applyForm (u : ℕ → Jet) : Formula → Jet
  | .c z => const z
  | .x i => u i
  | .add a b => add (applyForm u a) (applyForm u b)
  | .mul a b => conv (applyForm u a) (applyForm u b)

private theorem applyForm_eq (u : ℕ → Jet) : applyForm u = SeriesJet.subst u := by
  funext e
  induction e <;> simp only [applyForm,conv_eq,SeriesJet.subst, *]

set_option maxRecDepth 65536 in
-- Substitute the full symbolic jet into all six field components and R through order 18.
set_option maxHeartbeats 1000000000 in
theorem direct : test = true := by
  unfold test fields compare residual state expand extend solve
  simp only [← applyForm_eq,← conv_eq]
  decide +kernel

end
end QS.Isotropic.Check
