module

public import QS.Lib.ClockMixedPoleLiftEnd

/-!
# Algebraic inputs in the signed coordinate -1/(rz)

There is no conjugation in Check. The coefficient check may treat E,
the product r times its conjugate, as an independent complex number.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed

open RowLift
open Polynomial (X C)
open scoped ComplexConjugate

noncomputable section

structure Scaled where
  n : ℂ
  g : ℂ
  t : ℂ
  L : ℂ
  d₀ : ℂ
  W : ℂ
  I₄ : ℂ
  c₁₂ : ℂ
  E : ℂ
  h₀ : ℂ

namespace Scaled

variable (s : Scaled)

def Δ := -1/2 - 3*s.g
def D₀ := 2+4*s.Δ-s.d₀
def pp := -(6*(2*s.g-1)*(s.g+1)*s.L+(45*s.g+9)*s.D₀+106*s.g^2-34*s.g+4-
  36*(s.g+1)*s.W)/18
def b₀₂ := (s.D₀-s.pp)/2
def b₂₀ := s.b₀₂-s.Δ
def c₃₀ := s.c₁₂+(58*s.g^2+8*s.g+1)/6

def A := 2*s.g*((2*s.g+1)*s.L-2*s.D₀-9*s.g-1)
def B := -s.g*((2*s.g-1)*s.D₀+6*s.g^2-4*s.g)/2
def G := 2*s.g*s.B/3

/-- Only n is read by the first 19 slots, the phase and the Riccati row. -/
def base : Parameters := ⟨s.n,0,0,0,0,0,fun _ => 0,fun _ _ => 0⟩

def top (a : ℂ) := s.g^2-a*s.g
def next (a b : ℂ) := -(4*s.g^2*(s.L-1)-2*a*s.g*s.L-2*b*s.g)

def H (a b : ℂ) :=
  C (s.top a) + C (s.next a b)*X + C s.h₀*X^2 +
    C (s.next a b*s.E)*X^3 + C (s.top a*s.E^2)*X^4

def relation (j : JetData) (a b : ℂ) :=
  C s.n^2 * ((j.p*j.h)^2 + j.y^2 - C a -
    C (b/2) * (1+j.x^2*C s.n⁻¹^2+j.h^4)) - j.Z^2*s.H a b

def cos (j : JetData) (m : ℕ) (u : ℂ) :=
  C (Complex.I*u/s.n)*j.Z^m*(1-C (s.E^m)*X^(2*m))

def sin (j : JetData) (m : ℕ) (u : ℂ) :=
  C (u/s.n)*j.Z^m*(1+C (s.E^m)*X^(2*m))

def profile (i : ℕ) :=
  if i = 25 then s.b₂₀ else if i = 27 then s.b₀₂ else
  if i = 28 then s.c₃₀ else if i = 30 then s.c₁₂ else
  if i = 35 then s.W/s.n else if i = 36 then s.I₄/s.n else
  if i = 37 then s.pp else 0

def slots (j : JetData) (i : ℕ) :=
  if i < 19 then j.slots s.base i else
  if i = 19 then s.cos j 1 s.A else if i = 20 then s.sin j 1 s.A else
  if i = 21 then s.cos j 2 s.B else if i = 22 then s.sin j 2 s.B else
  if i = 24 then s.cos j 3 s.G else C (s.profile i)

/-- The only remaining assumptions in the finite tests besides the
profile quadratic, the value of d₀, and the zero test for A. -/
structure Check (s : Scaled) (j : JetData) (a b : ℂ) (m : ℕ) : Prop where
  nn : s.n ≠ 0
  ng : s.g ≠ 0
  spin : s.t^2 = s.g
  short : j.Short m
  x : JetData.Starts j.x (-Complex.I*s.n) (-2*Complex.I*s.n)
  p : JetData.Starts j.p 0 (Complex.I*s.n*(s.L-2))
  y : JetData.Starts j.y s.t (s.t*(2-s.L))
  z : JetData.Starts j.Z (s.n/s.t) (s.L*(s.n/s.t))
  ric : X^(m+1) ∣ j.ric s.base
  link : X^(m+1) ∣ j.link s.base
  H : X^(m+1) ∣ s.relation j a b
  Q : X^(m+1) ∣ row 2 j.h (s.slots j) jet_Q2_0
  C₃ : X^(m+1) ∣ row 3 j.h (s.slots j) jet_C_0
  M : X^(m+1) ∣ row 2 j.h (s.slots j) jet_M_0

end Scaled

def Parameters.scale (s : Parameters) : Scaled :=
  ⟨s.n,s.g,s.t,s.L,s.d₀,s.W,s.n*s.profile 36,s.profile 30,s.r*conj s.r,s.h₀⟩

end

end QS.ClockCurve.Curve.Mixed
