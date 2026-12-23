module

public import QS.Proofs.ZeroJoinHighSystem
public import QS.Proofs.ZeroJoinHighFibre
import QS.Lib.AngularDetKrylov
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Simplify the two entries of the fast row before invoking `AngularDetKrylov`.
The shear here includes its prefactor, so even 1+η need not be inverted. -/

@[expose] public section

namespace QS.Meridian.High.Data

variable {R : Type} [CommRing R] (g : Data R)

def shear (q t η : R) := g.c*((1+η)*(q-t)+η*q)

structure Cyclic (T : R → R) (q t η : R) : Prop where
  inv : g.c * g.ci = 1
  f : g.f = g.c * (1+η)
  jd : g.jd = -(q*g.c)
  TcB : T (g.c*g.B) = (q-2*t)*(g.c*g.B)
  Tf : T g.f = q*g.f + 2*g.c*q*η
  TfB : T (g.f*g.B) = T g.f*g.B + g.f*(-2*t*g.B)

namespace Cyclic

variable {g} {T : R → R} {q t η : R} (h : g.Cyclic T q t η)
include h

theorem J : g.J = g.β*(1+η) := by
  unfold Data.J
  rw [h.f]
  linear_combination (g.β*(1+η))*h.inv

theorem first : (1+η)*g.C T + g.CY T = -4*(g.B*g.shear q t η) := by
  unfold Data.C Data.CY Data.U₂ shear
  rw [h.jd,h.TcB,h.TfB,h.Tf,h.f]
  ring

theorem second : g.V₁ + g.CE = -4*g.m := by
  unfold Data.V₁ Data.CE Data.M Data.U₁
  linear_combination (-g.m-g.ju*g.B)*h.inv

theorem x : g.x T = -4 * (g.shear q t η*g.B*1*g.β + g.m*(g.γ*g.B)) := by
  unfold Data.x
  rw [h.J]
  unfold Data.γ
  linear_combination g.β*h.first + (g.A*g.H*g.c*g.B)*h.second

theorem v : g.v T = -4 * (g.shear q t η*g.B*1*g.γ + g.m*g.J) := by
  unfold Data.v
  rw [h.f]
  unfold Data.γ
  linear_combination (g.A*g.H*g.c)*h.first + g.J*h.second

theorem formula {r s : R} (hr : g.B = -r^2) (hs : s^2 = 1+η) :
    g.quad T = 16*g.Δ*g.B*(-g.β)*((g.shear q t η*r)^2+(s*g.m)^2) := by
  rw [quad,h.x,h.v,AngularDet.krylovQuad_firstRow]
  have h₀ : AngularDet.fastDelta g.β g.γ g.B g.J = g.Δ := by
    unfold AngularDet.fastDelta Data.Δ
    ring
  rw [h₀,h.J,hr, mul_pow s,hs]
  ring

end Cyclic

theorem Cyclic.degenerate {A : Type} [CommRing A] {j : Fibre A} {g : Data j.Q}
    {T : j.Q → j.Q} {q t η r s : j.Q} (h : g.Cyclic T q t η)
    (hr : g.B = -r^2) (hs : s^2 = 1+η)
    (hΔ : g.Δ ≠ 0) (hJ : g.J ≠ 0) (hn : r ≠ 0) (hz : g.quad T = 0) :
    g.shear q t η = 0 ∧ g.m = 0 := by
  let hdom := j.domain
  let hchar := j.charZero
  rw [h.J,← hs] at hJ
  have hb : g.β ≠ 0 := left_ne_zero_of_mul hJ
  have hs' : s ≠ 0 := fun he => hJ (by simp [he])
  rw [h.formula hr hs] at hz
  have he := (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hΔ)
      (by rw [hr]; exact neg_ne_zero.mpr (pow_ne_zero _ hn))) (neg_ne_zero.mpr hb))
  exact ⟨(mul_eq_zero.mp (j.square_zero he)).resolve_right hn,
    (mul_eq_zero.mp (j.square_zero ((add_comm _ _).trans he))).resolve_left hs'⟩

end QS.Meridian.High.Data
