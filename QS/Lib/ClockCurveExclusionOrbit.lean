module

public import QS.Lib.ClockCurveExclusionDouble
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A common sinusoidal parametrization for the quadratic and angular descriptions of an orbit.
r is the signed speed (−1 or −2/3), t and ζ are formal series.
No real arc or choice of phase origin is needed. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open LaurentSeries TaylorField

noncomputable section

def offset (u : Curve) (s : ℂ) := 2*u.F - c s

structure Quadratic (u : Curve) (r a v s w : ℂ) (Z : Ser) : Prop where
  nr : r ≠ 0
  na : a ≠ 0
  speed : c a*derivative ℂ (u.offset s) = c (u.n*r)*Z
  shape : u.K = c w + c v*u.offset s + c a*u.offset s^2
  angle : u.A = u.offset s * Z
  zero : ∀ p : Place, p.small (u.offset s) → Z ∈ p.reg

structure Orbit (u : Curve) (r a v m : ℂ) (t Z : Ser) : Prop where
  nr : r ≠ 0
  na : a ≠ 0
  quad : a^2 = m^2*v*(v-1)
  nz : Z ≠ 0
  circle : Z^2 = t*(1-t) + c m
  speed : derivative ℂ t = c (u.n*r)*Z
  rate : 2*derivative ℂ Z = c (u.n*r)*(1-2*t)
  shape : c a*u.K = t*(t-c v)-c v*c m
  angle : c a*u.A = (t-c v)*Z
  mean : c a*(2*u.F) = t-c v+(1-2*c v)*c m

namespace Quadratic

variable {u : Curve} {r a v m s w : ℂ} {Z : Ser} (h : u.Quadratic r a v s w Z)

include h

theorem moving : derivative ℂ (u.offset s) ≠ 0 := by
  intro he
  apply u.DK_ne
  rw [h.shape,map_add,map_add,derivative_mul,derivative_mul,derivative_pow,he,
    derivative_C,derivative_C,derivative_C]
  ring

theorem nz : Z ≠ 0 := by
  intro he
  have h₁ := h.speed
  rw [he,mul_zero] at h₁
  exact mul_ne_zero ((map_ne_zero c).mpr h.na) h.moving h₁

theorem product :
    (c w+c v*u.offset s+c a*u.offset s^2)*
      (u.offset s+c s-(c w+c v*u.offset s+c a*u.offset s^2)) - 1 =
    (u.offset s*Z)^2 := by
  rw [← h.shape,← h.angle,offset,sub_add_cancel]
  linear_combination u.F_id

theorem root : w*(s-w) = 1 ∧ w+v*(s-2*w) = 0 := by
  have hn (x : ℂ) : u.offset s ≠ c x := by
    intro he
    exact h.moving (by rw [he,derivative_C])
  obtain ⟨p,hp⟩ := zero_place hn
  exact Place.double_root hp (by simpa only [map_zero] using hn 0) (h.zero p hp) h.product

theorem relations (hm : m = a*(s-2*w)) :
    a*w = -v*m ∧ a*s = (1-2*v)*m ∧ a^2 = m^2*v*(v-1) := by
  obtain ⟨h₁,h₂⟩ := h.root
  subst m
  refine ⟨?_,?_,?_⟩
  · linear_combination a*h₂
  · linear_combination 2*a*h₂
  · linear_combination -a^2*h₁ + a^2*(s-w-v*(s-2*w))*h₂

theorem circle (hm : m = a*(s-2*w)) :
    Z^2 = (c a*u.offset s + c v)*(1-(c a*u.offset s + c v)) + c m := by
  have h₁ := congrArg c h.root.1
  have h₂ := congrArg c h.root.2
  simp only [map_add,map_mul,map_sub,map_one,map_ofNat,map_zero] at h₁ h₂
  rw [hm,map_mul,map_sub,map_mul,map_ofNat]
  apply mul_left_cancel₀ (pow_ne_zero 2 (show u.offset s ≠ 0 by
    intro he
    exact h.moving (by rw [he,map_zero])))
  linear_combination -h.product + h₁ + u.offset s*h₂

end Quadratic

end

end QS.ClockCurve.Curve
