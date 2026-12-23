module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.PowerSeries.Basic

/-! The X chart common to `TransverseKernelRigidity` and `ParticularAlgebraicity`. The variable v
is T/X and b is β/X, with no imaginary factors. The parameter h uses the X normalization. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

structure Frame (A : Type) where
  u : A
  v : A
  a : A
  b : A
  s : A
  y : A
  c : A
  l : A

variable {A B : Type} [CommRing A] [CommRing B]

namespace Frame

def map (p : Frame A) (f : A → B) : Frame B :=
  ⟨f p.u,f p.v,f p.a,f p.b,f p.s,f p.y,f p.c,f p.l⟩

def coords (p : Frame A) : Set A := {p.u,p.v,p.a,p.b,p.s,p.y,p.c,p.l}

def ring [Algebra ℂ A] (p : Frame A) := Algebra.adjoin ℂ p.coords

def self [Algebra ℂ A] (p : Frame A) : Frame p.ring :=
  ⟨⟨p.u,Algebra.subset_adjoin (by simp [coords])⟩,
   ⟨p.v,Algebra.subset_adjoin (by simp [coords])⟩,
   ⟨p.a,Algebra.subset_adjoin (by simp [coords])⟩,
   ⟨p.b,Algebra.subset_adjoin (by simp [coords])⟩,
   ⟨p.s,Algebra.subset_adjoin (by simp [coords])⟩,
   ⟨p.y,Algebra.subset_adjoin (by simp [coords])⟩,
   ⟨p.c,Algebra.subset_adjoin (by simp [coords])⟩,
   ⟨p.l,Algebra.subset_adjoin (by simp [coords])⟩⟩

def cut (p : Frame A) := Ideal.span ({p.c,p.l} : Set A)

def radial (p : Frame A) (d : A) :=
  let u := p.u
  let v := p.v
  let a := p.a
  let b := p.b
  4*(u-a)+16*a*(u-a)+p.y*(6*u-2*u*a+2*v*b-d)

def spin (p : Frame A) (d : A) :=
  let u := p.u
  let v := p.v
  let a := p.a
  let b := p.b
  let s := p.s
  let y := p.y
  16*(-20*u*a*b-9*u*b-4*u*s-13*v*a+4*v*b^2-5*v-12*a*b-8*a*s-5*b-9*s)
    + 4*y*(16*u^2*v+4*u^2*b+8*u*v*a-21*u*v-14*u*b-2*u*s-8*v^2*b+
      2*v*a^2-3*v*a-2*v*b^2+2*v*d+2*b*d)
    + y^2*(2*u*v*a-6*u*v-2*v^2*b+v*d)

/-- Sixteen times the pressure residual, grouped by the power of K/G. -/
def pressure (p : Frame A) (d h w : A) :=
  let u := p.u
  let v := p.v
  let a := p.a
  let b := p.b
  let s := p.s
  let y := p.y
  let r := -32*u^4+88*u^3*a+20*u^3+32*u^2*v^2-72*u^2*v*b+36*u^2*a-8*u^2*b^2+
    16*u^2-56*u*v^2*a-20*u*v^2-104*u*v*a*b-78*u*v*b-64*u*v*s-4*u*a^3-
    40*u*a^2+4*u*a*b^2-49*u*a-10*u*b^2-4*u*b*s+8*v^3*b+64*v^2*a^2-
    26*v^2*a+16*v^2*b^2-21*v^2+44*v*a^2*b+6*v*a*b+28*v*a*s+4*v*b^3-
    13*v*b-12*v*s+16*a^4-16*a^3+10*a^2-16*a*b^2-7*b^2-4*b*s+4*s^2
  let t := 16*u^4+96*u^3*a+18*u^3+144*u^2*v^2-16*u^2*v*b-24*u^2*a*d-
    20*u^2*a+20*u^2*b^2-6*u^2*d-29*u^2+64*u*v^2*a-46*u*v^2+16*u*v*a*b-
    6*u*v*b+24*u*a^3-44*u*a^2+10*u*a*d+24*u*a-6*u*b^2-4*u*b*s+8*u*d-
    27*u-16*v^3*b+12*v^2*a^2-24*v^2*a*d+14*v^2*a+2*v^2*d-4*v^2-
    8*v*a^2*b+6*v*a*b+4*v*a*s-10*v*b*d-5*v*b+10*v*s+10*a^2*d-6*a*d+2*b^2*d
  let q := (u^2+v^2)*(48*u^2+12*u*a-24*u*d-20*u-12*v*b-d^2+16*h)+
    8*u^2*a^2-26*u^2*a+6*u^2-8*u*v*a*b+2*u*v*b+6*u*a*d-7*u*d-
    2*v*b*d+d^2
  16*r-360*(u+a)+y*(4*t+30*d)+y^2*q-12*w

end Frame

/-- Only the section modulo c and ℓ is needed here. The exact logarithmic
rates keep the section invariant and supply a nonzero rising coordinate. -/
structure System [Algebra ℂ A] (p : Frame A) (D : Derivation ℂ A A)
    (d h : ℂ) (w : A) : Prop where
  norm : p.c^2 = p.l*p.y*(p.u^2+p.v^2)
  pole : w = 0 ∨ ∃ e : ℂ, e ≠ 0 ∧ p.l*w^2 = algebraMap ℂ A e*p.y^3*(p.u^2+p.v^2)
  dc : ∃ r : A, D p.c = -r*p.c ∧ r-1 ∈ p.cut
  dl : D p.l = 2*(1-p.u)*p.l
  du : D p.u - ((p.a-1)*p.u-p.b*p.v) ∈ p.cut
  dv : D p.v - ((p.a-1)*p.v+p.b*p.u) ∈ p.cut
  da : 8*D p.a - p.radial (algebraMap ℂ A d) ∈ p.cut
  db : D p.b - (p.s-p.b) ∈ p.cut
  ds : 32*D p.s - p.spin (algebraMap ℂ A d) ∈ p.cut
  dy : D p.y = 2*(p.u-1-p.a)*p.y
  dw : D w - ((4*p.u-5-2*p.a)*w) ∈ p.cut
  row : p.pressure (algebraMap ℂ A d) (algebraMap ℂ A h) w ∈ p.cut

def Ready [Algebra ℂ A] (p : Frame A) : Prop :=
  ∃ (D : Derivation ℂ p.ring p.ring) (d h : ℂ) (w : p.ring), System p.self D d h w

section Series

open PowerSeries

variable {K : Type} [Field K] [Algebra ℂ K]

def law (f g : PowerSeries K) (m : ℕ) : Prop :=
  ∀ n : ℕ, (m:K)*n*coeff n f = -2*coeff n g

structure Solution (p : Frame (PowerSeries K)) (d h : K) (w : PowerSeries K) : Prop where
  c : p.c = 0
  l : p.l = 0
  zero : ∀ x ∈ p.coords, coeff 0 x = 0
  w₀ : coeff 0 w = 0
  prod : w*p.y*(p.u^2+p.v^2) = 0
  du : law p.u ((p.a-1)*p.u-p.b*p.v) 1
  dv : law p.v ((p.a-1)*p.v+p.b*p.u) 1
  da : law p.a (p.radial (C d)) 8
  db : law p.b (p.s-p.b) 1
  ds : law p.s (p.spin (C d)) 32
  dy : law p.y (2*(p.u-1-p.a)*p.y) 1
  dw : law w ((4*p.u-5-2*p.a)*w) 1
  row : p.pressure (C d) (C h) w = 0

def H1 (p : Frame A) (j : A) : Prop :=
  p.u ≠ 0 ∧ p.y = 0 ∧ p.v = -j*p.u ∧ (1+4*p.u)*p.a+p.u = 0 ∧
  p.b = j*(p.a+2*p.u) ∧ p.s = j*(2*p.a*(p.u-p.a)-2*p.u*(p.a+2*p.u))

def H2 (p : Frame A) (j d : A) : Prop :=
  p.u = 0 ∧ p.v = 0 ∧ 12*p.a = d*p.y ∧ p.b = j*p.a ∧ p.s = -j*p.a*(1+2*p.a)

def Classification : Prop :=
  ∀ {K : Type} [Field K] [Algebra ℂ K] (p : Frame (PowerSeries K))
    (d h : ℂ) (w : PowerSeries K),
    Solution p (algebraMap ℂ K d) (algebraMap ℂ K h) w →
    ∃ j : ℂ, j^2 = -1 ∧
      (H1 p (algebraMap ℂ _ j) ∨ H2 p (algebraMap ℂ _ j) (algebraMap ℂ _ d))

end Series
end
end QS.LargeTilt
