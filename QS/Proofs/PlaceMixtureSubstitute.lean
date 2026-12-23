module

public import QS.Proofs.PlaceMixtureSamples
public import QS.Proofs.PlaceMixtureReduce

/-! The table of substitutions for the spin test. Slots 0,1,2 are exactly the
arguments of SpinEnd.point, 3 is the sinusoidal parameter, 4 and 5 are
the two profile variables eliminated by the augmented determinant.
The next six pairs hold k,n,a,z,g,1/3528 and their reciprocals. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin.Pull

open Cert Formula Face Rows

noncomputable section

def rebase (σ : ℕ → Formula) : Formula → Formula
  | .c i => c i
  | .x i => σ i
  | .add f g => add (rebase σ f) (rebase σ g)
  | .mul f g => mul (rebase σ f) (rebase σ g)

theorem rebase_ok (u : ℕ → ℂ) (σ : ℕ → Formula) (f : Formula) :
    (rebase σ f).val u = f.val (fun i => (σ i).val u) := by
  induction f <;> simp_all only [rebase,val]

inductive Branch where
  | main | exceptional | slow
  deriving DecidableEq

namespace Branch

def R : Branch → ℂ
  | .main | .exceptional => -1
  | .slow => -2/3

def frac (b : ℤ) := sc (3528 / b) (x 16)
def divF (f : Formula) (b : ℤ) := mul f (frac b)
def speed : Branch → Formula
  | .main | .exceptional => c (-1)
  | .slow => sc (-2) (frac 3)

def W : Branch → Formula
  | .main | .exceptional => x 2
  | .slow => divF (add (add (sc 91 (x 2)) (sc 252 (x 0))) (c (-620))) 28

def d : Branch → Formula
  | .main | .exceptional => subF (mul (add (x 14) (frac 2)) (sc 2 (x 0)))
      (divF (add (sc 19 (x 14)) (c 1)) 2)
  | .slow => x 2

def gap : Branch → Formula
  | .main | .exceptional => subF (sc (-1) (frac 2)) (sc 3 (x 14))
  | .slow => sc 3 (frac 2)

def diff : Branch → Formula
  | .main | .exceptional => divF (tri 58 8 1 (x 14)) 6
  | .slow => sc 7 (frac 2)

def b20 : Branch → Formula
  | .main | .exceptional =>
    let p := mul (sc 2 (x 0)) (tri (-162) (-111) (-3) (x 14))
    let q := sc 72 (mul (x 2) (add (x 14) (c 1)))
    divF (add (subF p q) (tri 59 70 35 (x 14))) 72
  | .slow => divF (subF (subF (c 932) (sc 70 (W .slow))) (sc 160 (x 2))) 196

def ratio : Branch → Formula
  | .main | .exceptional => sc 16 (x 14)
  | .slow => c (-9)

def subst (b : Branch) : ℕ → Formula
  | 0 => x 6
  | 1 => x 7
  | 2 => x 8
  | 3 => x 9
  | 4 => x 3
  | 5 => x 12
  | 6 => b.speed
  | 7 => x 0
  | 8 => x 11
  | 9 => frac 2
  | 25 => b.b20
  | 26 => c 0
  | 27 => add b.b20 b.gap
  | 28 => add (x 4) b.diff
  | 30 => x 4
  | 31 => x 47
  | 32 | 34 => c 0
  | 35 => mul b.W (x 9)
  | 36 => mul (x 5) (x 9)
  | 37 => subF (add (subF (c 2) (sc 2 b.b20)) (sc 2 b.gap)) b.d
  | i => x (18+i)

/-- Expand one term of the original row. Adding all the terms through
`substitute` would merge each expansion into the entire remaining sum.
Use the balanced `Cert.sumAll` below, with the same per-term carry tests. -/
def rawTerm (b : Branch) (t : ℤ × ℕ) :=
  rebase b.subst (mul (c t.1) (substituteM vector t.2 39))

def D₀ := subF (mul (x 3) (subF (x 3) (x 0))) (mul (x 0) (x 1))
def circle := add (mul (x 3) (subF (c 1) (x 3))) (x 1)
def square := mul (sqF (x 1)) (mul (x 0) (subF (x 0) (c 1)))

def amp : Branch → Formula
  | .main => subF (sc 2 (x 0)) (c 1)
  | .exceptional | .slow => c (-1)

def den : Branch → Formula
  | .main => subF (sc 4 (x 0)) (c 1)
  | .exceptional => c 2
  | .slow => c 1

/-- Choose enough powers to clear the largest negative exponent.
The subsequent check tests parity and all exponent bounds directly. -/
def clear (p : CPoly) (i d : ℕ) (A B : Formula) :=
  let j := i+1
  let s := p.foldr (fun (t : ℤ × ℕ) w => max w (digit t.2 j - digit t.2 i)) 0
  let m := (p.headD (0,0)).2
  let u := s + (digit m i + s - digit m j) % d
  let r : Move := ⟨i,j,d,u,0,A,B⟩
  {r with top := p.foldr (fun (t : ℤ × ℕ) w => max w (r.order t.2)) 0}

def moves (b : Branch) (p : CPoly) : List Move :=
  let s := clear p 16 1 (c 1) (c 3528)
  let p := s.act p
  let k := clear p 6 2 (mul D₀ (x 11)) (c 1)
  let p := k.act p
  let n := clear p 8 2 (mul (x 10) b.ratio) (c 1)
  let p := n.act p
  let z := clear p 12 2 circle (c 1)
  let p := z.act p
  let a := clear p 10 2 square (c 1)
  let p := a.act p
  let g := clear p 14 1 b.amp b.den
  [s,k,n,z,a,g]

def cleaned (b : Branch) (p : CPoly) :=
  (sumAll (p.map fun t => (b.rawTerm t).poly)).filter (fun t => decide (t.1 ≠ 0))

def good (b : Branch) (p : CPoly) :=
  p.all (fun e => decide (e.2 < 256^39)) && p.all (fun t => (b.rawTerm t).safe) &&
    checked (b.moves (b.cleaned p)) (b.cleaned p)

def normalized (b : Branch) (p : CPoly) := applyAll (b.moves (b.cleaned p)) (b.cleaned p)

end Branch
end
end QS.PressurePlace.LiftJet.Spin.Pull
