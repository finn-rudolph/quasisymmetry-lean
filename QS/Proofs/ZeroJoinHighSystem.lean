module

public import QS.Proofs.ZeroJoinHighSlow
import Mathlib.Tactic.Ring

/-! The six strain, divergence and transport rows after taking a mode and scaling. Here h² i n =
1, D = h P and V = h² X. The variable called u in the slow block is the defect H₀. -/

@[expose] public section

namespace QS.Meridian.High

variable {R : Type} [CommRing R]

/-- Coefficients of the starting rows. The algebra only needs a few
relations between these, collected in Identities. -/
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

namespace Data

variable (g : Data R)

def γ := g.A*g.H*g.c
def J := g.ci*g.β*g.f
def M := g.ci*(-g.m-g.ju*g.B)
def I := g.δ*g.B
def U₁ := g.f*g.pd + g.m
def U₂ (T : R → R) := T g.f + g.f*g.pu
def V₁ := g.B*g.ju + g.pd*g.f - g.m
def C (T : R → R) := g.B*g.jd - T (g.c*g.B) + g.pu*g.c*g.B
def CY (T : R → R) := -T (g.f*g.B)-g.U₂ T*g.B
def CE := g.M*g.c-g.U₁-g.m

def Δ := g.β*g.J - g.γ*g.γ*g.B
def dd := g.γ*g.A*g.H
def du := -g.β*g.A*g.H

def block (T : R → R) : Block R where
  d := g.Δ
  a := g.C T*g.dd + g.V₁*g.du + g.pu*g.Δ
  b := g.A*(g.V₁*g.c*g.B*g.dd + g.C T*g.f*g.du + (g.V₁-g.m)*g.Δ)
  i := g.I*g.Δ
  t := g.pu*g.Δ
  m := -g.A*g.m*g.Δ

def x (T : R → R) :=
  g.J*g.C T + g.H*g.A*g.V₁*g.c*g.B + g.CY T*g.β + g.CE*g.γ*g.B
def v (T : R → R) :=
  g.J*g.V₁ + g.H*g.A*g.C T*g.f + g.CY T*g.γ + g.CE*g.J

def quad (T : R → R) := AngularDet.krylovQuad g.β g.B g.J (g.x T) (g.v T)
def obs (T : R → R) := Row.obstruction T (g.block T) g.J g.H

structure Identities (T : R → R) : Prop where
  inv : g.c*g.ci = 1
  jd : T g.c + g.jd = 0
  defect : g.α*g.δ - T g.δ = g.c*g.H
  bar : g.pu = g.A*g.bar

structure Bounded (a : Scale R) : Prop where
  c : g.c ∈ a.C
  ci : g.ci ∈ a.C
  δ : g.δ ∈ a.C
  B : g.B ∈ a.C
  A : g.A ∈ a.C
  H : g.H ∈ a.C
  κ : g.κ ∈ a.C
  m : g.m ∈ a.C
  α : g.α ∈ a.C
  β : g.β ∈ a.C
  f : g.f ∈ a.C
  py : g.py ∈ a.C
  pd : g.pd ∈ a.C
  pu : g.pu ∈ a.C
  bar : g.bar ∈ a.C
  jy : g.jy ∈ a.C
  jd : g.jd ∈ a.C
  ju : g.ju ∈ a.C
  ly : g.ly ∈ a.C
  ld : g.ld ∈ a.C
  lu : g.lu ∈ a.C

structure Detect (a : Scale R) (T : R → R) : Prop where
  B : a.good g.B
  Δ : a.good g.Δ
  J : a.good g.J
  I : a.good g.I
  quad : a.good (g.quad T)
  obs : a.good (g.obs T)

namespace Bounded

variable {g} {a : Scale R} (h : g.Bounded a) (p : a.Transport)
include h

theorem γ : g.γ ∈ a.C := a.C.mul_mem (a.C.mul_mem h.A h.H) h.c
theorem J : g.J ∈ a.C := a.C.mul_mem (a.C.mul_mem h.ci h.β) h.f
theorem M : g.M ∈ a.C := a.C.mul_mem h.ci
  (a.C.sub_mem (a.C.neg_mem h.m) (a.C.mul_mem h.ju h.B))
theorem I : g.I ∈ a.C := a.C.mul_mem h.δ h.B
theorem U₁ : g.U₁ ∈ a.C := a.C.add_mem (a.C.mul_mem h.f h.pd) h.m
theorem U₂ : g.U₂ p.T ∈ a.C := a.C.add_mem (p.tc h.f) (a.C.mul_mem h.f h.pu)
theorem V₁ : g.V₁ ∈ a.C :=
  a.C.sub_mem (a.C.add_mem (a.C.mul_mem h.B h.ju) (a.C.mul_mem h.pd h.f)) h.m
theorem C : g.C p.T ∈ a.C := a.C.add_mem
  (a.C.sub_mem (a.C.mul_mem h.B h.jd) (p.tc (a.C.mul_mem h.c h.B)))
  (a.C.mul_mem (a.C.mul_mem h.pu h.c) h.B)
theorem CY : g.CY p.T ∈ a.C := a.C.sub_mem (a.C.neg_mem (p.tc (a.C.mul_mem h.f h.B)))
  (a.C.mul_mem (h.U₂ p) h.B)
theorem CE : g.CE ∈ a.C := a.C.sub_mem (a.C.sub_mem (a.C.mul_mem h.M h.c) h.U₁) h.m
theorem Δ : g.Δ ∈ a.C := a.C.sub_mem (a.C.mul_mem h.β h.J)
  (a.C.mul_mem (a.C.mul_mem h.γ h.γ) h.B)
theorem dd : g.dd ∈ a.C := a.C.mul_mem (a.C.mul_mem h.γ h.A) h.H
theorem du : g.du ∈ a.C := a.C.mul_mem (a.C.mul_mem (a.C.neg_mem h.β) h.A) h.H

theorem block : Scale.Transport.BBlock a (g.block p.T) := by
  constructor <;> simp only [Data.block]
  all_goals repeat' first
    | exact h.Δ | exact h.dd | exact h.du | exact h.C p | exact h.A | exact h.V₁
    | exact h.pu | exact h.c | exact h.B | exact h.f | exact h.m | exact h.I
    | apply a.C.mul_mem | apply a.C.add_mem | apply a.C.sub_mem | apply a.C.neg_mem

theorem x : g.x p.T ∈ a.C := by
  unfold Data.x
  repeat' first
    | exact h.J | exact h.C p | exact h.H | exact h.A | exact h.V₁ | exact h.c | exact h.B
    | exact h.CY p | exact h.β | exact h.CE | exact h.γ | apply a.C.mul_mem | apply a.C.add_mem

theorem v : g.v p.T ∈ a.C := by
  unfold Data.v
  repeat' first
    | exact h.J | exact h.C p | exact h.H | exact h.A | exact h.V₁ | exact h.f | exact h.CY p
    | exact h.CE | exact h.γ | apply a.C.mul_mem | apply a.C.add_mem

end Bounded
end Data

/-- T and P are unscaled, V is the scaled transverse derivative h² X. -/
structure Frame (a : Scale R) (g : Data R) extends a.Transport where
  X : R →+ R
  Xprod : ∀ c x, X (c*x) = X c*x + c*X x
  xc : ∀ {c}, c ∈ a.C → X c ∈ a.C
  xh : X a.h = 0
  comm : ∀ x, X (a.h*P x) * (a.h*a.h) =
    a.h*P (a.h*(a.h*X x)) + a.h*(a.h*(g.κ*(a.h*P x))) + a.h*(g.m*x)
  id : g.Identities T
  b : g.Bounded a

structure State (R : Type) where
  y : R
  d : R
  u : R
  e : R
  s : R
  w : R
  H : R
  r : R

namespace State
variable (z : State R)

def all := [z.y,z.d,z.u,z.e,z.s,z.w,z.H,z.r]

def l (g : Data R) (h : R) := g.ld*z.d + g.lu*z.u + h*(g.ly*z.y)
def j (g : Data R) (h : R) := g.δ*z.H + g.jd*z.d + g.ju*z.u + h*(g.jy*z.y)
def q (g : Data R) (h : R) := g.pd*z.d + g.pu*z.u + h*(g.py*z.y)

end State

namespace Frame

variable {a : Scale R} {g : Data R} (p : Frame a g)
def D : R →+ R := AddMonoidHom.mulLeft a.h |>.comp p.P
def V : R →+ R := AddMonoidHom.mulLeft (a.h*a.h) |>.comp p.X

theorem D_eq (x : R) : p.D x = a.h*p.P x := rfl
theorem V_eq (x : R) : p.V x = (a.h*a.h)*p.X x := rfl

theorem D_mul (c x : R) : p.D (c*x) = a.h*(p.T c*x) + c*p.D x := by
  rw [D_eq,p.prod,mul_add,mul_left_comm a.h c,D_eq]

theorem V_mul (c x : R) : p.V (c*x) = a.h*(a.h*(p.X c*x)) + c*p.V x := by
  rw [V_eq,p.Xprod,V_eq]; ring

theorem D_h (x : R) : p.D (a.h*x) = a.h*p.D x := by rw [D_mul,p.th,zero_mul,mul_zero,zero_add]
theorem V_h (x : R) : p.V (a.h*x) = a.h*p.V x := by
  rw [V_mul,p.xh,zero_mul,mul_zero,mul_zero,zero_add]

theorem bracket (x : R) :
    p.V (p.D x) = p.D (p.V x) + a.h*(a.h*(g.κ*p.D x)) + a.h*(g.m*x) := by
  rw [V_eq,D_eq,mul_comm,p.comm,D_eq,V_eq,mul_assoc a.h]

end Frame

structure Rows {a : Scale R} {g : Data R} (p : Frame a g) (z : State R) : Prop where
  Dy : p.D z.y = g.β*z.d + g.γ*z.u + a.h*(g.α*z.y)
  Dd : p.D z.d = z.e
  Du : p.D z.u = g.B*z.y + a.h*(z.q g a.h)
  Vd : p.V z.d = g.f*z.u + a.h*(a.h*z.l g a.h)
  Vy : p.V z.y = g.c*z.e + a.h*z.j g a.h
  Vu : p.V z.u = z.s + g.c*g.B*z.d
  DH : p.D z.H = 0
  w : z.w = a.h*(a.h*p.V z.H) + g.A*p.V z.s
  r : z.r = g.A*p.V z.H
  ta : p.T g.A = 0

end QS.Meridian.High
