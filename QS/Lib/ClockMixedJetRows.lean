module

public import QS.Lib.ClockMixedJetCode

/-! Dimensionless variables and equations before coefficient extraction.
Here z = t j.Z / n, y = j.y / t, x = j.x / (-i n), P = j.P / (i n).
These four series start with 1. Thus U = 1/z, V = y U, X_tilt = x. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed.Jet

open Polynomial (C X)

noncomputable section

open RowLift

structure Input where
  g : ℂ
  d₀ : ℂ
  a : ℂ
  b : ℂ
  D : ℂ
  W : ℂ
  E : ℂ
  F : ℂ
  c : ℂ

def input (s : Scaled) (a b : ℂ) : Input :=
  ⟨s.g,s.d₀,a,b,s.L,s.W,s.E,s.n^4,s.c₁₂⟩

/-- Only use fields of Scaled independent of n, t, I₄ and h₀. -/
def Input.params (e : Input) : Scaled :=
  ⟨0,e.g,0,e.D,e.d₀,e.W,0,e.c,e.E,0⟩

structure State where
  x : Polynomial ℂ
  P : Polynomial ℂ
  y : Polynomial ℂ
  z : Polynomial ℂ

def flow (p : Polynomial ℂ) := -(X*Polynomial.derivative p)

namespace State

variable (r : State)

def p := r.P-r.x
def h := X*r.z
def dy (q : Polynomial ℂ) := flow q+r.P*q

def ric (e : Input) :=
  -flow r.x-r.x^2+1-C (e.F*(e.g⁻¹)^2)*r.h^4+2*r.y*r.h

def link := flow r.z+r.P*r.z-r.z

def body (e : Input) :=
  C e.g * (-C (e.F*e.g⁻¹)*(r.p*r.h)^2 + C e.g*r.y^2 - C e.a -
    C (e.b/2)*(1-r.x^2+C (e.F*(e.g⁻¹)^2)*r.h^4))

def U := ∑ i ∈ Finset.range 7, (1-r.z)^i

def H (e : Input) := r.U^2 * r.body e

def cos (e : Input) (m : ℕ) (u : ℂ) :=
  C u*r.z^m*(1-C (e.E^m)*X^(2*m))

def sin (e : Input) (m : ℕ) (u : ℂ) :=
  C u*r.z^m*(1+C (e.E^m)*X^(2*m))

def slot (e : Input) (I : ℂ) (i : ℕ) :=
  if i < 4 then 1 else if i = 4 then -r.x else
  if i < 12 then flow^[i-5] r.p else if i < 19 then r.dy^[i-12] r.y else
  if i = 19 then r.cos e 1 e.params.A else if i = 20 then r.sin e 1 e.params.A else
  if i = 21 then r.cos e 2 e.params.B else if i = 22 then r.sin e 2 e.params.B else
  if i = 24 then r.cos e 3 e.params.G else
  if i = 35 then C e.W else if i = 36 then C I else if i = 39 then r.h else
  if i = 40 then C e.F else if i = 41 then C e.g else if i = 42 then C e.g⁻¹ else
  C (e.params.profile i)

def quad (e : Input) (I : ℂ) := readRow (r.slot e I) (codes 2 jet_Q2_0)
def cub (e : Input) (I : ℂ) := readRow (r.slot e I) (codes 3 jet_C_0)
def mix (e : Input) (I : ℂ) := readRow (r.slot e I) (codes 2 jet_M_0)

end State

structure Start (e : Input) (r : State) : Prop where
  x : JetData.Starts r.x 1 2
  P : JetData.Starts r.P 1 e.D
  y : JetData.Starts r.y 1 (2-e.D)
  z : JetData.Starts r.z 1 e.D

structure System (e : Input) (I : ℂ) (r : State) : Prop extends Start e r where
  ric : X^7 ∣ r.ric e
  link : X^7 ∣ r.link
  quad : X^7 ∣ r.quad e I
  cub : X^7 ∣ r.cub e I
  mix : X^7 ∣ r.mix e I
  third : (r.H e).coeff 3 = e.params.next e.a e.b * e.E
  fourth : (r.H e).coeff 4 = e.params.top e.a * e.E^2
  fifth : (r.H e).coeff 5 = 0
  sixth : (r.H e).coeff 6 = 0

end
end QS.ClockCurve.Curve.Mixed.Jet
