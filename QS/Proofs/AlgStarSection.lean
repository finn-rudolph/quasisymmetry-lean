module

public import QS.Data.AlgStarInputs
public import QS.Proofs.AlgSignedLiftSection
public import QS.Proofs.AlgFastBranchMSpecial

/-! Common signed section of `TransverseKernelRigidity` and `ParticularAlgebraicity`. All series
use the rate-one parameter of the paths. The residual rows in AlgStarInputs are indexed by the
source order. The two logarithmic laws leave coefficients ten and twelve free. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.StarSeries

open Cert NRow PowerSeries

noncomputable section

/-- The order for evaluating the two section polynomials. -/
def args {A : Type} (x t a b s y d h : A) : ℕ → A
  | 0 => x
  | 1 => t
  | 2 => a
  | 3 => b
  | 4 => s
  | 5 => y
  | 6 => d
  | _ => h

def R {A : Type} [CommRing A] (x t a b s y d h : A) :=
  rForm.val (args x t a b s y d h)

def N {A : Type} [CommRing A] (x t a b s y d h : A) :=
  nForm.val (args x t a b s y d h)

/-- The p-chart profile combinations for `ParticularAlgebraicity`. The arguments of both
functions are the constants of ParticularAlgLift in the order of `PressureRowModel.vars`. -/
def profileD (v : ℕ → ℂ) := Symbols.Form.value v Symbols.profile

def profileH (v : ℕ → ℂ) :=
  let d := profileD v
  let B := v 25-v 27
  3*v 3*v 32 + 13*d^2/16 + 9*d*B/2 - 53*d/16 + 18*B^2 - 9*B -
    9*v 26^2 - 9*v 28 + 9*v 30 + 29/8

structure Input (K : Type) [Field K] where
  x : PowerSeries K
  t : PowerSeries K
  a : PowerSeries K
  b : PowerSeries K
  s : PowerSeries K
  y : PowerSeries K
  d : K
  h : K

variable {K : Type} [Field K]

namespace Input

variable (p : Input K)

def slots : Slots K := ⟨coeff 2 p.x, coeff 2 p.y, coeff 2 p.s, coeff 4 p.t, coeff 4 p.a⟩
def L := p.a-p.b*p.t
def M := R p.x p.t p.a p.b p.s p.y (PowerSeries.C p.d) (PowerSeries.C p.h)
def residual := N p.x p.t p.a p.b p.s p.y (PowerSeries.C p.d) (PowerSeries.C p.h)

structure Center : Prop where
  x : coeff 0 p.x = 0
  t : coeff 0 p.t = 1
  a : coeff 0 p.a = 0
  b : coeff 0 p.b = 2
  s : coeff 0 p.s = -4
  y : coeff 0 p.y = 0

structure Flow : Prop where
  x : euler p.x = (p.x-p.L)*p.x
  t : euler p.t = p.b*(p.t^2-1)
  a : 8*euler p.a + qForm p.x p.t p.a p.b p.y (PowerSeries.C p.d) = 0
  b : euler p.b = p.s-p.L*p.b
  s : 24*euler p.s + sForm p.x p.t p.a p.b p.s p.y (PowerSeries.C p.d) (euler p.a) = 0
  y : euler p.y = 2*(1-p.x-p.a)*p.y

structure Laws : Prop where
  m : euler p.M = (4-p.x-2*p.a-4*p.L)*p.M
  n : euler p.residual = (5*p.b*p.t-7*p.a)*p.residual
  pole : p.slots.x ≠ 0 → p.slots.y ≠ 0 → p.slots.v ≠ 0 → p.M = 0

end Input

/-- Variable order of the integer residuals in `AlgStarInputs`. -/
def values (l : Slots K) (d h : K) : ℕ → K
  | 0 => l.x
  | 1 => l.y
  | 2 => l.b
  | 3 => l.v
  | 4 => l.a
  | 5 => d
  | _ => h

structure Constraints (l : Slots K) (d h : K) : Prop where
  rows : ∀ i, i < 24 → Cert.eval (values l d h) (residualRow i) = 0
  pole : l.x ≠ 0 → l.y ≠ 0 → l.v ≠ 0 → Cert.eval (values l d h) wRow = 0

end

end QS.ParticularAlg.Fast.Branch.Signed.StarSeries

namespace QS.ParticularAlg.Fast.Branch.Signed.Path

open StarSeries

noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K] {d : PressureData} {J : Set ℝ}
    {s : ℝ} {h : Chart d J s} {u : Signed (polar h)}
    {χ : u.horizon →ₐ[ℂ] ℂ} {f : u.Regular}

def sectionInput (p : Path f χ (residual d s) K) : Input K :=
  ⟨p.φ u.x₀,p.φ u.t₀,p.φ u.a₀,p.φ u.b₀,p.φ u.s₀,p.φ u.y₀,
    algebraMap ℂ K (profileD (constants d s)),algebraMap ℂ K (profileH (constants d s))⟩

end

end QS.ParticularAlg.Fast.Branch.Signed.Path
