module

public import QS.Lib.ClockMixedPolePacked

/-!
# Finite mixed-pole test

These definitions are independent of the Laurent field. X is the inverse
of the signed phase. The signed coordinate is -X/r, since the leading k/z is -t*r/n.

The variables x, P, y, Z approximate the tilt, Dk/k, Y/k, z/k.
Multiplication by X*Z is division by k. Thus the same four polynomial
inputs describe the slow and fast oscillator phases and all derivatives.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed

open RowLift
open Polynomial (X C)
open scoped ComplexConjugate

noncomputable section

structure Parameters where
  n : ℂ
  g : ℂ
  t : ℂ
  r : ℂ
  L : ℂ
  h₀ : ℂ
  profile : ℕ → ℂ
  amp : ℕ → ℕ → ℂ

namespace Parameters

variable (s : Parameters)

def Δ := s.profile 27 - s.profile 25
def d₀ := 2 - 4*s.profile 25 + 2*s.profile 27 - s.profile 37
def D₀ := 2*s.profile 27 + s.profile 37
def W := s.n * s.profile 35
def base := -s.n / (s.t*s.r)
def top (a : ℂ) := (s.g^2 - a*s.g)*s.r^2
def next (a b : ℂ) := (4*s.g^2*(s.L-1) - 2*a*s.g*s.L - 2*b*s.g)*s.r

/-- All input conditions after the ordinary profile comparison. -/
structure Valid (s : Parameters) : Prop where
  nn : s.n ≠ 0
  ng : s.g ≠ 0
  nr : s.r ≠ 0
  spin : s.t^2 = s.g
  rn : conj s.n = s.n
  rg : conj s.g = s.g
  rL : conj s.L = s.L
  rh : conj s.h₀ = s.h₀
  rp : ∀ i, 25 ≤ i → i < 39 → conj (s.profile i) = s.profile i
  b : s.profile 26 = 0
  c : s.profile 29 = 0
  delta : s.Δ = -1/2 - 3*s.g
  cubic : 6*(s.profile 28 - s.profile 30) = 58*s.g^2 + 8*s.g + 1
  first : s.n * s.amp 1 1 = -2 * Complex.I * s.g * s.r *
    ((2*s.g+1)*s.L - 2*s.D₀ - 9*s.g - 1)
  second : 2 * s.n * s.amp 2 2 = Complex.I * s.g * s.r^2 *
    (-(2*s.g-1)*s.D₀ - 6*s.g^2 + 4*s.g)
  third : 3 * s.amp 3 3 = -2 * s.g * s.r * s.amp 2 2
  present : s.amp 2 2 ≠ 0
  corr : 6*(2*s.g-1)*(s.g+1)*s.L + (45*s.g+9)*s.D₀ + 106*s.g^2 - 34*s.g + 4 -
    36*(s.g+1)*s.W + 18*s.profile 37 = 0

def D (p : Polynomial ℂ) := C (-Complex.I*s.n)*X*Polynomial.derivative p

end Parameters

structure JetData where
  x : Polynomial ℂ
  P : Polynomial ℂ
  y : Polynomial ℂ
  Z : Polynomial ℂ

namespace JetData

variable (j : JetData) (s : Parameters)

def h := X*j.Z
def p := j.P+j.x

def dy (g : Polynomial ℂ) := s.D g + j.P*g

def growing (l m : ℕ) := C (s.amp l m) * j.Z^m
def opposite (l m : ℕ) := C (conj (s.amp l m)) * (X*j.h)^m

def cos (l m : ℕ) := j.growing s l m + j.opposite s l m
def sin (l m : ℕ) := C (-Complex.I) * (j.growing s l m - j.opposite s l m)

def slots (i : ℕ) : Polynomial ℂ :=
  if i < 2 then 1 else if i = 2 then C s.n else if i = 3 then C s.n⁻¹ else
  if i = 4 then j.x else if i < 12 then s.D^[i-5] j.p else
  if i < 19 then (j.dy s)^[i-12] j.y else
  if i = 19 then j.cos s 1 1 else if i = 20 then j.sin s 1 1 else
  if i = 21 then j.cos s 2 2 else if i = 22 then j.sin s 2 2 else
  if i = 23 then j.cos s 3 1 else if i = 24 then j.cos s 3 3 else C (s.profile i)

def ric := s.D j.x - (j.x^2 + C s.n^2 * (1-j.h^4) + C (2*s.n)*j.y*j.h)
def link := s.D j.Z + j.P*j.Z - C (Complex.I*s.n)*j.Z

def laurent (a b : ℂ) :=
  C (s.top a) + C (s.next a b)*X + C s.h₀*X^2 +
    C (conj (s.next a b))*X^3 + C (conj (s.top a))*X^4

/-- `H/k²`. Here `b` multiplies `F = f/2`. -/
def relation (a b : ℂ) :=
  C s.n^2 * ((j.p*j.h)^2 + j.y^2 - C a -
    C (b/2) * (1 + j.x^2 * C s.n⁻¹^2 + j.h^4)) - j.Z^2 * laurent s a b

def Starts (p : Polynomial ℂ) (a b : ℂ) := p.coeff 0 = a ∧ p.coeff 1 = b

def Short (m : ℕ) := j.x.natDegree ≤ m ∧ j.P.natDegree ≤ m ∧
  j.y.natDegree ≤ m ∧ j.Z.natDegree ≤ m

structure Test (s : Parameters) (j : JetData) (a b : ℂ) (m : ℕ) : Prop where
  short : j.Short m
  x : Starts j.x (-Complex.I*s.n) ((-2*Complex.I*s.t)*s.base)
  p : Starts j.p 0 (Complex.I*s.t*(s.L-2)*s.base)
  y : Starts j.y s.t (s.t^2*(2-s.L)/s.n*s.base)
  z : Starts j.Z s.base ((-s.L/s.r)*s.base)
  riccati : X^(m+1) ∣ j.ric s
  phase : X^(m+1) ∣ j.link s
  H : X^(m+1) ∣ j.relation s a b
  Q : X^(m+1) ∣ row 2 j.h (j.slots s) jet_Q2_0
  C₃ : X^(m+1) ∣ row 3 j.h (j.slots s) jet_C_0
  M : X^(m+1) ∣ row 2 j.h (j.slots s) jet_M_0

end JetData

end

end QS.ClockCurve.Curve.Mixed
