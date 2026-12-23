module

public import QS.Proofs.FlatFrontierStateBound
public import QS.Proofs.FlatFrontierPrepare
public import QS.Proofs.FlatFrontierRowBounds

/-! The transport equations and the first six full constraints, with their normalized
coefficients. The only spectral parameter in this part is t = λ⁻¹ in
the closed disk. -/

@[expose] public section

namespace QS.FrontierOrbit

open Set Filter Topology FlatCollar FrontierRows FrontierStrip FrontierSeq

abbrev Op := Vec →L[ℂ] Vec
abbrev Form := Vec →L[ℂ] ℂ

structure Full where
  A : ℂ × Plane → Op
  b : ℂ × Plane → Form
  p : ℂ × Plane → ℂ
  L : ℂ × Plane → Op
  H : Plane → Vec
  rem : ℂ × Plane → Vec

noncomputable section

def Full.h (W : Full) (z : ℂ × Plane) : Vec := W.H z.2 + z.1 • W.rem z
def Full.top (W : Full) (y : Plane) := (W.L (0,y)).toLinearMap

def paramM (d : FlatCollar) (n : ℤ) (y : Plane) : ℂ :=
  Complex.I * ((-(n:ℝ) * twist d y : ℝ) : ℂ)

def stepP {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (d : FlatCollar) (n : ℤ) (u : Plane → E) (y : Plane) :=
  dm u y - paramM d n y • u y

variable (W : Full) (d : FlatCollar) (G : E3 → E3) (n : ℤ) (y : Plane)

def Full.fast := stepP d n (d.obsU G n) y - modeRoot n • W.A (freq n,y) (d.obsU G n y)

def Full.slowEq := stepP d n (slow d G n) y -
  (W.b (freq n,y) (d.obsU G n y) + W.p (freq n,y) * slow d G n y)

def Full.row := W.L (freq n,y) (d.obsU G n y) + slow d G n y • W.h (freq n,y)

end

structure Smooth (W : Full) (ε L : ℝ) : Prop where
  A : Symbol ε L disk W.A
  b : Symbol ε L disk W.b
  p : Symbol ε L disk W.p
  L' : Symbol ε L disk W.L
  H : SmoothPeriod ε L W.H
  rem : Symbol ε L disk W.rem
  small : ∀ t ∈ disk, ∀ m : ℝ, W.rem (t,0,m) = 0

def Forcing (W : Full) (d : FlatCollar) (G : E3 → E3) : Prop :=
  ∀ q : Sample d, q.scale.Ord 0 (fun i => (q.n i : ℂ)) →
  ∀ m : ℕ → ℝ, ∃ k : ℝ, 1 < k ∧
    (∀ j, q.scale.Jet q.x k (fun i z => W.fast d G (q.n i) (z,m i) j)) ∧
    q.scale.Jet q.x k (fun i z => W.slowEq d G (q.n i) (z,m i)) ∧
    ∀ j, q.scale.Jet q.x k (fun i z => W.row d G (q.n i) (z,m i) j)

end QS.FrontierOrbit
