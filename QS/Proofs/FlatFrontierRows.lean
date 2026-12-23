module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The forced rows and formulas for `c P e`, `X e`, `P s`, `P r` and `P w` hold in a commutative
ring with two derivations. Names follow `QS.Meridian.High.Data` (ZeroJoinHighSystem); the
variables are unscaled, `D = i n` is a field of `Data`, and the rows carry forcing terms
`φ₁..φ₄, φh`. -/

@[expose] public section

namespace QS.FlatRows

/-- Coefficients of the strain rows. -/
structure Data (R : Type) where
  c : R
  ci : R
  δ : R
  B : R
  A : R
  H : R
  κ : R
  m : R
  α : R
  β : R
  f : R
  py : R
  pd : R
  pu : R
  bar : R
  jy : R
  jd : R
  ju : R
  ly : R
  ld : R
  lu : R
  D : R

/-- T, X are derivations; P = T + ω D on modes, so P (a*b) = T a*b + a*P b. `comm` specifies the
commutator of T and X. -/
structure Frame {R : Type} [CommRing R] (g : Data R) where
  T : R →+ R
  X : R →+ R
  P : R →+ R
  Tmul : ∀ a b, T (a*b) = T a*b + a*T b
  Xmul : ∀ a b, X (a*b) = X a*b + a*X b
  Pmul : ∀ a b, P (a*b) = T a*b + a*P b
  TD : T g.D = 0
  XD : X g.D = 0
  comm : ∀ x, X (P x) = P (X x) + g.κ*P x + g.m*g.D*x
  inv : g.c*g.ci = 1
  jd : T g.c = -g.jd
  defect : T g.δ = g.α*g.δ - g.c*g.H
  ta : T g.A = 0
  bar : g.pu = g.A*g.bar

structure State (R : Type) where
  y : R
  d : R
  u : R
  e : R
  s : R
  h : R
  w : R
  r : R
  φ₁ : R
  φ₂ : R
  φ₃ : R
  φ₄ : R
  φh : R

variable {R : Type} [CommRing R] {g : Data R}

/-- The strain rows with forcing, and the definitions of e, s, w, r. -/
structure Rows (p : Frame g) (z : State R) : Prop where
  Py : p.P z.y = z.φ₁ + g.α*z.y + g.β*z.d + g.A*g.H*g.c*z.u
  Pu : p.P z.u = z.φ₂ + g.pd*z.d + g.pu*z.u + g.py*z.y + g.B*g.D*z.y
  Xy : p.X z.y = z.φ₃ + g.c*z.e + g.jd*z.d + g.δ*z.h + g.ju*z.u + g.jy*z.y
  Xd : p.X z.d = z.φ₄ + g.ld*z.d + g.lu*z.u + g.ly*z.y + g.D*g.f*z.u
  Pd : p.P z.d = z.e
  Xu : p.X z.u = z.s + g.c*g.B*g.D*z.d
  Ph : p.P z.h = z.φh
  w : z.w = p.X z.h + g.A*p.X z.s
  r : z.r = g.A*p.X z.h

namespace Frame

variable (p : Frame g)

theorem X_one : p.X 1 = 0 := by
  have h := p.Xmul 1 1
  simp only [mul_one, one_mul] at h
  linear_combination -h

theorem T_one : p.T 1 = 0 := by
  have h := p.Tmul 1 1
  simp only [mul_one, one_mul] at h
  linear_combination -h

end Frame

namespace Rows

variable {p : Frame g} {z : State R} (q : Rows p z)
include q

/-- Form c * P e. -/
theorem cPe : g.c*p.P z.e =
      (p.X z.φ₁) - (p.P z.φ₃) + (p.X g.α)*z.y + (p.X g.β)*z.d + g.α*z.φ₃ + g.β*z.φ₄ - (p.T g.jd)*z.d -
      (p.T g.ju)*z.u - (p.T g.jy)*z.y - g.δ*z.φh - g.ju*z.φ₂ - g.jy*z.φ₁ - g.κ*z.φ₁ + g.H*g.c*z.h +
      g.α*g.c*z.e + g.α*g.jd*z.d + g.α*g.ju*z.u + g.β*g.ld*z.d + g.β*g.lu*z.u + g.β*g.ly*z.y - g.D*g.m*z.y
      - g.α*g.κ*z.y - g.β*g.jy*z.d - g.β*g.κ*z.d - g.ju*g.pd*z.d - g.ju*g.pu*z.u - g.ju*g.py*z.y +
      g.A*g.H*(p.X g.c)*z.u + g.A*g.H*g.c*z.s + g.A*g.c*(p.X g.H)*z.u + g.D*g.β*g.f*z.u + g.H*g.c*(p.X
      g.A)*z.u - g.B*g.D*g.ju*z.y - g.A*g.H*g.c*g.jy*z.u - g.A*g.H*g.c*g.κ*z.u + g.A*g.B*g.D*g.H*g.c^2*z.d := by
  have h := p.comm z.y
  rw [q.Py, q.Xy] at h
  simp only [map_add, p.Xmul, p.Pmul, p.jd, p.defect] at h
  linear_combination
    (-1)*h + (g.α)*q.Xy + (g.β)*q.Xd + (g.A*g.H*g.c)*q.Xu + (-g.jy)*q.Py + (-g.ju)*q.Pu + (-g.jd)*q.Pd +
    (-g.δ)*q.Ph

/-- X e = f B D² y + D ((f py + lu B) y + U₁ d + U₂ u) + ν_y y + ν_d d + ν_u u + (ld + κ) e + S_x. -/
theorem Xe : p.X z.e =
      (p.P z.φ₄) + (p.T g.ld)*z.d + (p.T g.lu)*z.u + (p.T g.ly)*z.y + g.κ*z.e + g.ld*z.e + g.lu*z.φ₂ +
      g.ly*z.φ₁ + g.D*(p.T g.f)*z.u + g.D*g.m*z.d + g.D*g.f*z.φ₂ + g.α*g.ly*z.y + g.β*g.ly*z.d +
      g.lu*g.pd*z.d + g.lu*g.pu*z.u + g.lu*g.py*z.y + g.B*g.D*g.lu*z.y + g.B*g.D*g.D*g.f*z.y +
      g.D*g.f*g.pd*z.d + g.D*g.f*g.pu*z.u + g.D*g.f*g.py*z.y + g.A*g.H*g.c*g.ly*z.u := by
  have h := p.comm z.d
  rw [q.Pd, q.Xd] at h
  simp only [map_add, p.Pmul, p.Tmul, p.TD] at h
  linear_combination
    (1)*h + (g.ly)*q.Py + (g.lu + g.D*g.f)*q.Pu + (g.ld)*q.Pd

/-- P s = D (Y_s y + C_d d + V₁ u + I h) + ς_y y + ς_d d + ς_u u + py c e + pu s + py δ h + S_s. -/
theorem Ps : p.P z.s =
      (p.X z.φ₂) + (p.X g.pd)*z.d + (p.X g.pu)*z.u + (p.X g.py)*z.y + g.pd*z.φ₄ + g.py*z.φ₃ + g.pu*z.s -
      g.κ*z.φ₂ + g.B*g.D*z.φ₃ + g.D*(p.X g.B)*z.y + g.c*g.py*z.e + g.jd*g.py*z.d + g.ld*g.pd*z.d +
      g.δ*g.py*z.h + g.ju*g.py*z.u + g.jy*g.py*z.y + g.lu*g.pd*z.u + g.ly*g.pd*z.y - g.D*g.m*z.u -
      g.κ*g.pd*z.d - g.κ*g.pu*z.u - g.κ*g.py*z.y + g.B*g.D*g.δ*z.h + g.B*g.D*g.ju*z.u + g.B*g.D*g.jy*z.y +
      g.D*g.f*g.pd*z.u - g.B*g.D*g.κ*z.y - g.D*g.c*(p.T g.B)*z.d + g.B*g.D*g.jd*z.d + g.B*g.D*g.jd*z.d +
      g.B*g.D*g.c*g.pu*z.d := by
  have h := p.comm z.u
  rw [q.Pu, q.Xu] at h
  simp only [map_add, p.Xmul, p.Pmul, p.Tmul, p.TD, p.XD, p.jd] at h
  linear_combination
    (-1)*h + (g.py + g.B*g.D)*q.Xy + (g.pd)*q.Xd + (g.pu)*q.Xu + (-g.B*g.D*g.c)*q.Pd

/-- Transport of the pressure derivative `r`. -/
theorem Pr : p.P z.r =
      g.A*(p.X z.φh) - g.A*g.κ*z.φh - g.A*g.D*g.m*z.h := by
  have hPr : p.P z.r = g.A*p.P (p.X z.h) := by rw [q.r, p.Pmul, p.ta]; ring
  have hh := p.comm z.h
  rw [q.Ph] at hh
  linear_combination
    (1)*hPr + (-g.A)*hh

/-- P w = pu w + (I D + py δ - bar) r - m D h + A Σ w_x x + S_w. Uses pu = A bar; no inverse of A. -/
theorem Pw : p.P z.w =
      (p.X z.φh) + g.A*(p.X (p.X z.φ₂)) + g.pu*z.w - g.bar*z.r - g.κ*z.φh + g.A*(p.X (p.X g.pd))*z.d +
      g.A*(p.X (p.X g.pu))*z.u + g.A*(p.X (p.X g.py))*z.y + g.A*g.py*(p.X z.φ₃) + g.A*g.pd*(p.X z.φ₄) +
      g.A*g.κ^2*z.φ₂ + g.δ*g.py*z.r - g.A*(p.X g.κ)*z.φ₂ - g.D*g.m*z.h - 2*g.A*g.κ*(p.X z.φ₂) + 2*g.A*(p.X
      g.pd)*z.φ₄ + 2*g.A*(p.X g.pu)*z.s + 2*g.A*(p.X g.py)*z.φ₃ + g.A*g.B*g.D*(p.X z.φ₃) + g.A*g.D*(p.X
      (p.X g.B))*z.y + g.A*g.c*g.py*(p.P z.φ₄) + g.A*g.py*(p.X g.c)*z.e + g.A*g.py*(p.X g.δ)*z.h +
      g.A*g.py*(p.X g.jd)*z.d + g.A*g.py*(p.X g.ju)*z.u + g.A*g.py*(p.X g.jy)*z.y + g.A*g.pd*(p.X
      g.ld)*z.d + g.A*g.pd*(p.X g.lu)*z.u + g.A*g.pd*(p.X g.ly)*z.y + g.A*g.κ^2*g.pd*z.d +
      g.A*g.ld^2*g.pd*z.d + g.A*g.jd*g.py*z.φ₄ + g.A*g.ju*g.py*z.s + g.A*g.jy*g.py*z.φ₃ +
      g.A*g.ld*g.pd*z.φ₄ + g.A*g.lu*g.pd*z.s + g.A*g.ly*g.pd*z.φ₃ + g.A*g.κ^2*g.pu*z.u +
      g.A*g.jy^2*g.py*z.y + g.A*g.κ^2*g.py*z.y + g.B*g.D*g.δ*z.r - g.A*g.D*(p.X g.m)*z.u - g.A*g.pd*(p.X
      g.κ)*z.d - g.A*g.pu*(p.X g.κ)*z.u - g.A*g.py*(p.X g.κ)*z.y - 2*g.A*g.D*g.m*z.s - 2*g.A*g.κ*(p.X
      g.pd)*z.d - 2*g.A*g.κ*(p.X g.pu)*z.u - 2*g.A*g.κ*(p.X g.py)*z.y - 2*g.A*g.κ*g.pd*z.φ₄ -
      2*g.A*g.κ*g.py*z.φ₃ - 2*g.A*g.κ*g.pu*z.s + 2*g.A*g.D*(p.X g.B)*z.φ₃ + 2*g.A*g.ld*(p.X g.pd)*z.d +
      2*g.A*g.lu*(p.X g.pd)*z.u + 2*g.A*g.ly*(p.X g.pd)*z.y + 2*g.A*g.c*(p.X g.py)*z.e + 2*g.A*g.jd*(p.X
      g.py)*z.d + 2*g.A*g.δ*(p.X g.py)*z.h + 2*g.A*g.ju*(p.X g.py)*z.u + 2*g.A*g.jy*(p.X g.py)*z.y +
      g.A*g.B*g.D*(p.X g.δ)*z.h + g.A*g.B*g.D*(p.X g.ju)*z.u + g.A*g.B*g.D*(p.X g.jy)*z.y +
      g.A*g.B*g.D*g.ju*z.s + g.A*g.B*g.D*g.jy*z.φ₃ + g.A*g.B*g.D*g.jy^2*z.y + g.A*g.B*g.D*g.κ^2*z.y +
      g.A*g.D*g.c*(p.X g.B)*z.e + g.A*g.D*g.pd*(p.X g.f)*z.u + g.A*g.D*g.f*g.pd*z.s + g.A*g.D*g.κ*g.m*z.u
      + g.A*g.c*g.py*(p.T g.ld)*z.d + g.A*g.c*g.py*(p.T g.lu)*z.u + g.A*g.c*g.py*(p.T g.ly)*z.y +
      g.A*g.c*g.jy*g.py*z.e + g.A*g.c*g.ld*g.py*z.e + g.A*g.c*g.ly*g.pd*z.e + g.A*g.c*g.lu*g.py*z.φ₂ +
      g.A*g.c*g.lu*g.py^2*z.y + g.A*g.c*g.ly*g.py*z.φ₁ + g.A*g.jd*g.jy*g.py*z.d + g.A*g.jd*g.ld*g.py*z.d +
      g.A*g.jd*g.ly*g.pd*z.d + g.A*g.δ*g.jy*g.py*z.h + g.A*g.δ*g.ly*g.pd*z.h + g.A*g.jd*g.lu*g.py*z.u +
      g.A*g.jd*g.ly*g.py*z.y + g.A*g.ju*g.jy*g.py*z.u + g.A*g.ju*g.ly*g.pd*z.u + g.A*g.jy*g.ly*g.pd*z.y +
      g.A*g.ld*g.lu*g.pd*z.u + g.A*g.ld*g.ly*g.pd*z.y - g.A*g.B*g.D*(p.X g.κ)*z.y - g.A*g.D*(p.T g.B)*(p.X
      g.c)*z.d - g.A*g.D*g.c*(p.T g.B)*z.φ₄ - g.A*g.D*g.c*(p.X (p.T g.B))*z.d - g.A*g.c*g.κ*g.py*z.e -
      2*g.A*g.B*g.D*g.κ*z.φ₃ - 2*g.A*g.D*g.κ*(p.X g.B)*z.y - 2*g.A*g.jd*g.κ*g.py*z.d -
      2*g.A*g.κ*g.ld*g.pd*z.d - 2*g.A*g.δ*g.κ*g.py*z.h - 2*g.A*g.ju*g.κ*g.py*z.u - 2*g.A*g.jy*g.κ*g.py*z.y
      - 2*g.A*g.κ*g.lu*g.pd*z.u - 2*g.A*g.κ*g.ly*g.pd*z.y + 2*g.A*g.B*g.D*(p.X g.jd)*z.d +
      2*g.A*g.B*g.D*g.jd*z.φ₄ + 2*g.A*g.D*g.δ*(p.X g.B)*z.h + 2*g.A*g.D*g.ju*(p.X g.B)*z.u +
      2*g.A*g.D*g.jy*(p.X g.B)*z.y + 2*g.A*g.D*g.f*(p.X g.pd)*z.u + 3*g.A*g.D*g.jd*(p.X g.B)*z.d +
      g.A*g.B*g.D*g.pu*(p.X g.c)*z.d + g.A*g.B*g.D*g.c*g.jy*z.e + g.A*g.B*g.D*g.c*g.pu*z.φ₄ +
      g.A*g.B*g.D*g.jd*g.jy*z.d + g.A*g.B*g.D*g.δ*g.jy*z.h + g.A*g.B*g.D*g.ju*g.jy*z.u +
      g.A*g.D*g.c*g.κ*(p.T g.B)*z.d + g.A*g.D*g.c*g.py*(p.T g.f)*z.u + g.A*g.D*g.c*g.pu*(p.X g.B)*z.d +
      g.A*g.D*g.c*g.m*g.py*z.d + g.A*g.D*g.c*g.f*g.py*z.φ₂ + g.A*g.D*g.c*g.f*g.py^2*z.y +
      g.A*g.D*g.f*g.jd*g.py*z.u + g.A*g.D*g.f*g.ld*g.pd*z.u + g.A*g.α*g.c*g.ly*g.py*z.y +
      g.A*g.β*g.c*g.ly*g.py*z.d + g.A*g.B^2*g.D^2*g.c*g.ju*z.d + g.A*g.c*g.lu*g.pd*g.py*z.d +
      g.A*g.c*g.lu*g.pu*g.py*z.u + g.A^2*g.H*g.c^2*g.ly*g.py*z.u - g.A*g.B*g.D*g.c*g.κ*z.e -
      g.A*g.B*g.D^2*g.c*g.m*z.d - g.A*g.D*g.c*g.ld*(p.T g.B)*z.d - g.A*g.D*g.c*g.lu*(p.T g.B)*z.u -
      g.A*g.D*g.c*g.ly*(p.T g.B)*z.y - g.A*g.D^2*g.c*g.f*(p.T g.B)*z.u - 3*g.A*g.B*g.D*g.jd*g.κ*z.d -
      2*g.A*g.B*g.D*g.δ*g.κ*z.h - 2*g.A*g.B*g.D*g.ju*g.κ*z.u - 2*g.A*g.B*g.D*g.jy*g.κ*z.y -
      2*g.A*g.D*g.f*g.κ*g.pd*z.u + 2*g.A*g.B*g.D*g.c*(p.X g.pu)*z.d + 2*g.A*g.B*g.D*g.jd*g.ld*z.d +
      2*g.A*g.B*g.D*g.jd*g.lu*z.u + 2*g.A*g.B*g.D*g.jd*g.ly*z.y + 2*g.A*g.B*g.D^2*g.f*g.jd*z.u +
      g.A*g.B*g.D*g.c*g.ju*g.py*z.d + g.A*g.B*g.D*g.c*g.ld*g.pu*z.d + g.A*g.B*g.D*g.c*g.lu*g.pd*z.d +
      g.A*g.B*g.D*g.c*g.lu*g.pu*z.u + g.A*g.B*g.D*g.c*g.lu*g.py*z.y + g.A*g.B*g.D*g.c*g.ly*g.pu*z.y +
      g.A*g.B*g.D^2*g.c*g.f*g.pd*z.d + g.A*g.B*g.D^2*g.c*g.f*g.pu*z.u + g.A*g.B*g.D^2*g.c*g.f*g.py*z.y +
      g.A*g.D*g.c*g.f*g.pd*g.py*z.d + g.A*g.D*g.c*g.f*g.pu*g.py*z.u - 2*g.A*g.B*g.D*g.c*g.κ*g.pu*z.d := by
  have hPw : p.P z.w = p.P (p.X z.h) + g.A*p.P (p.X z.s) := by
    rw [q.w, map_add, p.Pmul, p.ta]; ring
  have hh := p.comm z.h
  rw [q.Ph] at hh
  have hs := p.comm z.s
  rw [q.Ps] at hs
  simp only [map_add, map_sub, p.Xmul, p.XD] at hs
  linear_combination
    (1)*hPw + (-1)*hh + (-g.A)*hs + (g.A*g.c*g.py)*Xe q + (g.A*(p.X g.py) + g.A*g.D*(p.X g.B) +
    g.A*g.jy*g.py + g.A*g.ly*g.pd - g.A*g.κ*g.py + g.A*g.B*g.D*g.jy - g.A*g.B*g.D*g.κ)*q.Xy + (g.A*(p.X
    g.pd) + g.A*g.jd*g.py + g.A*g.ld*g.pd - g.A*g.κ*g.pd - g.A*g.D*g.c*(p.T g.B) + 2*g.A*g.B*g.D*g.jd +
    g.A*g.B*g.D*g.c*g.pu)*q.Xd + (g.A*(p.X g.pu) + g.A*g.ju*g.py + g.A*g.lu*g.pd - g.A*g.D*g.m -
    g.A*g.κ*g.pu + g.A*g.B*g.D*g.ju + g.A*g.D*g.f*g.pd)*q.Xu + (-g.pu)*q.w + (g.bar - g.δ*g.py -
    g.B*g.D*g.δ)*q.r + (-(p.X z.h))*p.bar

end Rows

/-! ### Weight-five part of `P` applied to the constraint

Use the identities for the abstract frame with `J := c⁻¹ β f`, `M := c⁻¹ (-m - j_u B)`,
`C_E := M c - U₁ - m`, `S₁ := f C_d c⁻¹ + C_Y`. The weight-five part is
`L = L_f(d, u) + c_s s + J I h + c_w w + H I r` with
`L_f = S₁ (β d + γ u) - 4 m (γ B d + J u)`. -/

noncomputable section

namespace Data

variable (g : Data R)

/-- `γ = A H c`. -/
def ga : R := g.A * g.H * g.c
/-- `J = c⁻¹ β f`. -/
def J : R := g.ci * g.β * g.f
/-- `M = c⁻¹ (-m - j_u B)`. -/
def M : R := g.ci * (-g.m - g.ju * g.B)
/-- `U₁ = f p_d + m`. -/
def U1 : R := g.f * g.pd + g.m
/-- `V₁ = B j_u + p_d f - m`. -/
def V1 : R := g.B * g.ju + g.pd * g.f - g.m
/-- `C_E = M c - U₁ - m`. -/
def CE : R := g.M * g.c - g.U1 - g.m

end Data

namespace Frame

variable (p : Frame g)

/-- `U₂ = T f + f p_u`. -/
def U2 : R := p.T g.f + g.f * g.pu
/-- `C_d = B j_d - T(c B) + p_u c B`. -/
def Cd : R := g.B * g.jd - p.T (g.c * g.B) + g.pu * g.c * g.B
/-- `C_Y = -T(f B) - U₂ B`. -/
def CY : R := -p.T (g.f * g.B) - p.U2 * g.B
/-- `S₁ = f C_d c⁻¹ + C_Y`. -/
def S1 : R := g.f * p.Cd * g.ci + p.CY
/-- The coefficient of `d` in the weight-five part, raw form. -/
def Ld : R := g.J * p.Cd + g.H * g.A * g.V1 * g.c * g.B + p.CY * g.β + g.CE * g.ga * g.B
/-- The coefficient of `u` in the weight-five part, raw form. -/
def Lu : R := g.J * g.V1 + g.H * g.A * p.Cd * g.f + p.CY * g.ga + g.CE * g.J
/-- The coefficient of `s` in the weight-five part, raw form. -/
def Ls : R := p.T g.J + g.J * g.pu + g.H * g.A * (g.V1 - g.m) + g.CE * g.A * g.H

/-- `S₁ = 2 f B j_d c⁻¹ - 2 T(f B)`. -/
theorem F1 : p.S1 = 2 * g.f * g.B * g.jd * g.ci - 2 * p.T (g.f * g.B) := by
  simp only [S1, Cd, CY, U2, p.Tmul, p.jd]
  linear_combination (-(p.T g.B) * g.f + g.B * g.f * g.pu) * p.inv

/-- The coefficient of `d` in `L_f`: `S₁ β - 4 m γ B`. -/
theorem L_d : p.Ld = p.S1 * g.β - 4 * g.m * g.ga * g.B := by
  simp only [Ld, S1, Cd, CY, U2, Data.J, Data.V1, Data.CE, Data.M, Data.U1, Data.ga, p.Tmul,
    p.jd]
  linear_combination (-g.A * g.B * g.H * g.c * g.m - g.A * g.B ^ 2 * g.H * g.c * g.ju) * p.inv

/-- The coefficient of `u` in `L_f`: `S₁ γ - 4 m J`. -/
theorem L_u : p.Lu = p.S1 * g.ga - 4 * g.m * g.J := by
  simp only [Lu, S1, Cd, CY, U2, Data.J, Data.V1, Data.CE, Data.M, Data.U1, Data.ga, p.Tmul,
    p.jd]
  linear_combination (-g.β * g.ci * g.f * g.m + g.A * g.H * (p.T g.B) * g.c * g.f -
    g.B * g.β * g.ci * g.f * g.ju - 2 * g.A * g.B * g.H * g.f * g.jd -
    g.A * g.B * g.H * g.c * g.f * g.pu) * p.inv

/-- The coefficient of `s`: `c_s = T J + p_u J - 5 m A H`. -/
theorem c_s : p.Ls = p.T g.J + g.pu * g.J - 5 * g.m * g.A * g.H := by
  simp only [Ls, Data.V1, Data.CE, Data.M, Data.U1]
  linear_combination (-g.A * g.H * g.m - g.A * g.B * g.H * g.ju) * p.inv

/-- `L_f` on the null direction: `L_d γ - L_u β = 4 m (β J - γ² B) = 4 m Δ`. -/
theorem null : p.Ld * g.ga - p.Lu * g.β = 4 * g.m * (g.β * g.J - g.ga ^ 2 * g.B) := by
  simp only [Ld, Lu, Cd, CY, U2, Data.J, Data.V1, Data.CE, Data.M, Data.U1, Data.ga, p.Tmul,
    p.jd]
  linear_combination (g.β ^ 2 * g.ci * g.f * g.m + g.B * g.β ^ 2 * g.ci * g.f * g.ju -
    g.A ^ 2 * g.B * g.H ^ 2 * g.c ^ 2 * g.m - g.A ^ 2 * g.B ^ 2 * g.H ^ 2 * g.c ^ 2 * g.ju -
    g.A * g.H * (p.T g.B) * g.β * g.c * g.f + 2 * g.A * g.B * g.H * g.β * g.f * g.jd +
    g.A * g.B * g.H * g.β * g.c * g.f * g.pu) * p.inv

end Frame

end

noncomputable section

/-! ### The concrete coefficients

The chart supplies two derivations `T = a⁻¹ ∂_m`, `X = ∂_ψ` with the bracket
`X T x = T X x + ℓ k T x`, the mode constant `D = i n`, the units `ρ, b`, and the rules
`Tρ = tρ`, `Tb = -(q + t) b`, `TA = 0`. With `ℓ = 1/(bρ)`, `L = A/b`, `ω = A/(bρ²)`,
`η = A²/(b²ρ²)`, these formulas give a `Frame`, so the row identities above
apply to the concrete coefficients. This also identifies the coefficients used in the high-mode
argument. -/

/-- The chart derivations and geometric coefficients. -/
structure Concrete (R : Type) [CommRing R] where
  T : R →+ R
  X : R →+ R
  Tmul : ∀ a b, T (a*b) = T a*b + a*T b
  Xmul : ∀ a b, X (a*b) = X a*b + a*X b
  D : R
  TD : T D = 0
  XD : X D = 0
  ρ : R
  b : R
  ρi : R
  bi : R
  A : R
  t : R
  z : R
  k : R
  q : R
  ρinv : ρ * ρi = 1
  binv : b * bi = 1
  Tρ : T ρ = t * ρ
  Tb : T b = -(q + t) * b
  TA : T A = 0
  XT : ∀ x, X (T x) = T (X x) + bi * ρi * k * T x

namespace Concrete

variable (K : Concrete R)

/-- `ℓ = 1/(bρ)`. -/
def ell : R := K.bi * K.ρi
/-- `L = A/b`. -/
def L : R := K.A * K.bi
/-- `ω = A/(bρ²)`. -/
def ω : R := K.A * K.bi * K.ρi ^ 2
/-- `η = A²/(b²ρ²)`. -/
def η : R := K.A ^ 2 * K.bi ^ 2 * K.ρi ^ 2

/-- Coefficients in the product chart. -/
def data : Data R where
  c := -K.ell
  ci := -(K.b * K.ρ)
  δ := -K.bi
  B := -K.ρi ^ 2
  A := K.A
  H := -K.ρ * (K.q + (1 + K.η) * K.t)
  κ := K.ell * K.k
  m := K.X K.ω - K.ell * K.k * K.ω
  α := -K.η * K.t
  β := K.k - K.η * K.z
  f := -K.ell * (1 + K.η)
  py := -2 * K.ω * K.t
  pd := -2 * K.ω * K.z
  pu := 2 * K.η * K.t
  bar := 2 * K.A * K.t * K.bi ^ 2 * K.ρi ^ 2
  jy := -K.ell * K.k
  jd := K.ell * K.q
  ju := K.X K.L + K.ell * K.k * K.L
  ly := -K.ell * (K.q + (1 + K.η) * K.t)
  ld := -K.ell * (1 + K.η) * K.z
  lu := K.ell * (K.q + (1 + K.η) * K.t) * K.L
  D := K.D

theorem T_one : K.T 1 = 0 := by
  have h := K.Tmul 1 1
  simp only [mul_one, one_mul] at h
  linear_combination -h

theorem Tρi : K.T K.ρi = -K.t * K.ρi := by
  have h := congrArg K.T K.ρinv
  rw [K.Tmul, K.T_one, K.Tρ] at h
  linear_combination K.ρi * h - (K.T K.ρi + K.t * K.ρi) * K.ρinv

theorem Tbi : K.T K.bi = (K.q + K.t) * K.bi := by
  have h := congrArg K.T K.binv
  rw [K.Tmul, K.T_one, K.Tb] at h
  linear_combination K.bi * h - (K.T K.bi - (K.q + K.t) * K.bi) * K.binv

/-- `T c = -j_d`, that is `T ℓ = q ℓ`. -/
theorem K1 : K.T K.data.c = -K.data.jd := by
  simp only [data, ell, map_neg, K.Tmul, K.Tρi, K.Tbi]
  ring

/-- `α δ - T δ = c H`. -/
theorem K2 : K.T K.data.δ = K.data.α * K.data.δ - K.data.c * K.data.H := by
  simp only [data, ell, η, map_neg, K.Tbi]
  linear_combination K.bi * (K.q + (1 + K.A ^ 2 * K.bi ^ 2 * K.ρi ^ 2) * K.t) * K.ρinv

/-- `p_u = A p̄`. -/
theorem K3 : K.data.pu = K.data.A * K.data.bar := by
  simp only [data, η]
  ring

/-- The chart frame of the concrete coefficients: `P = T + ω D` on modes. -/
def frame : Frame K.data where
  T := K.T
  X := K.X
  P := K.T + AddMonoidHom.mulLeft (K.ω * K.D)
  Tmul := K.Tmul
  Xmul := K.Xmul
  Pmul a b := by
    simp only [AddMonoidHom.add_apply, AddMonoidHom.coe_mulLeft, K.Tmul]
    ring
  TD := K.TD
  XD := K.XD
  comm x := by
    simp only [AddMonoidHom.add_apply, AddMonoidHom.coe_mulLeft, map_add, K.XT, K.Xmul, K.XD,
      data, ell]
    ring
  inv := by
    simp only [data, ell]
    linear_combination (K.bi * K.b) * K.ρinv + K.binv
  jd := K.K1
  defect := K.K2
  ta := K.TA
  bar := K.K3

/-- `J = (1 + η) β`. -/
theorem K5_J : K.data.ci * K.data.β * K.data.f = (1 + K.η) * K.data.β := by
  simp only [data, ell]
  linear_combination (1 + K.η) * (K.k - K.η * K.z) * (K.bi * K.b * K.ρinv + K.binv)

/-- `I = δ B = 1/(bρ²)`. -/
theorem K5_I : K.data.δ * K.data.B = K.bi * K.ρi ^ 2 := by
  simp only [data]
  ring

/-- `f B₀ = (1 + η)/(bρ³)`. -/
theorem K5_fB : K.data.f * K.data.B = (1 + K.η) * K.bi * K.ρi ^ 3 := by
  simp only [data, ell]
  ring

/-- `J r_d² - B₀ β r_u² = β ((1 + η) r_d² + ρ⁻² r_u²)`. -/
theorem K5_q (rd ru : R) : K.data.J * rd ^ 2 - K.data.B * K.data.β * ru ^ 2 =
    K.data.β * ((1 + K.η) * rd ^ 2 + K.ρi ^ 2 * ru ^ 2) := by
  have h := K.K5_J
  simp only [Data.J] at h ⊢
  rw [h]
  simp only [data]
  ring

/-- `T η = 2 η q`. -/
theorem Tη : K.T K.η = 2 * K.η * K.q := by
  simp only [η, K.Tmul, sq, K.TA, K.Tbi, K.Tρi]
  ring

/-- The formula `S₁ = -4 (bρ³)⁻¹ ((1 + η)(q - t) + η q)` uses only the
specified inverses of `b` and `ρ`. -/
theorem K8 : K.frame.S1 = -4 * K.bi * K.ρi ^ 3 * ((1 + K.η) * (K.q - K.t) + K.η * K.q) := by
  rw [Frame.F1]
  have hfB : K.data.f * K.data.B = (1 + K.η) * K.bi * K.ρi ^ 3 := K.K5_fB
  have hT : K.frame.T (K.data.f * K.data.B) =
      K.bi * K.ρi ^ 3 * (2 * K.η * K.q + (1 + K.η) * (K.q - 2 * K.t)) := by
    rw [hfB]
    show K.T ((1 + K.η) * K.bi * K.ρi ^ 3) = _
    simp only [pow_succ, pow_zero, one_mul, K.Tmul, map_add, K.T_one, K.Tη, K.Tbi, K.Tρi]
    ring
  rw [hT, mul_assoc 2 K.data.f, hfB]
  simp only [data, ell]
  linear_combination (-2 * (1 + K.η) * K.bi * K.ρi ^ 3 * K.q) * (K.bi * K.b * K.ρinv + K.binv)

end Concrete

end

end QS.FlatRows

end
