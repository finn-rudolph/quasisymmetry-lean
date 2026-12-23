module

public import QS.Lib.HorizonVelocityChart
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Identities for the tilt chart. In particular the auxiliary variable
w carries no profile factor. Write the two polar pivots separately. -/

@[expose] public section

namespace QS.IndependentClock.Horizon.Velocity

open Slice

variable {K : Type*} [Field K] {D : Derivation ℤ K K} {x : ℕ → K} {R : Subring K}

def radial (u a : K) := u + a + 4*u*a
def angular (u v a b s : K) :=
  -5*v - 5*b - 9*u*b - 13*v*a - 12*a*b - 5*s - 20*u*a*b - 4*u*s + 4*v*b^2

def l (x : ℕ → K) := c x^2*x 44
def q (x : ℕ → K) := c x^3*x 45

namespace Chart

variable (h : Chart D x R)
include h

theorem dc : D (c x)+1 = (c x*(x 1^4*x 2^2-x 2^2)-2*x 1^2*x 2*v x)*c x := by
  unfold c v ratio
  rw [Derivation.leibniz_inv,smul_eq_mul,h.orbit.model.d_x]
  linear_combination -((x 4)⁻¹*x 4+1)*(inv_mul_cancel₀ h.tilt)

theorem dc₀ : Vanish R x (D (c x)+1) := by
  rw [h.dc]
  apply h.C₀.left
  repeat' first | exact h.ki | exact h.nu | exact h.V | exact h.C₀.mem |
    apply R.mul_mem | apply R.sub_mem | apply ofNat_mem | apply pow_mem

theorem dc_mem : D (c x) ∈ R := by
  simpa only [add_sub_cancel_right] using R.sub_mem h.dc₀.mem R.one_mem

theorem du : c x*D (u x) = D (c x)*u x+a x*u x-ratio x 4 41*v x := by
  unfold u c v a ratio
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.orbit.dp]
  ring

theorem dv : c x*D (v x) = D (c x)*v x+a x*v x+ratio x 4 41*u x := by
  unfold u c v a ratio
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.orbit.dy]
  ring

theorem da : c x*D (a x) = D (c x)*a x-2*a x^2+l x := by
  unfold l c a ratio
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.orbit.da]
  ring

theorem db : c x*D (ratio x 4 41) = D (c x)*ratio x 4 41+second x 4 := by
  unfold c ratio second
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.orbit.dw]
  ring

theorem ds : c x*D (second x 4) = (2*D (c x)-4*a x)*second x 4+q x := by
  unfold second q c a ratio
  simp only [sq,Derivation.leibniz,smul_eq_mul,h.orbit.dh]
  ring

theorem dki : c x*D (x 1) = (1-u x)*x 1 := by
  rw [h.orbit.model.d_ki,show u x = c x*x 5 from rfl]
  linear_combination x 1*h.cx

theorem y_eq : y x = 24*x 0^2*x 43 := by
  have hg : Slice.norm x ≠ 0 := right_ne_zero_of_mul (h.orbit.guard.symm ▸ one_ne_zero)
  apply (div_eq_iff hg).mpr
  unfold Slice.norm
  linear_combination -x 0^2*h.orbit.guard

theorem dy : c x*D (y x) = 2*(u x-1-a x)*y x := by
  rw [h.y_eq,show u x = c x*x 5 from rfl,show a x = c x*x 40 from rfl]
  have hh : D 24 = 0 := D.map_natCast 24
  simp only [sq,Derivation.leibniz,smul_eq_mul,h.orbit.dz,h.orbit.model.d_k,hh]
  linear_combination -48*x 0^2*x 43*h.cx

theorem dw : c x*D (w x) = (4*u x-4-2*a x+D (c x))*w x := by
  unfold w
  have hy := h.dy
  rw [show u x = c x*x 5 from rfl] at hy ⊢
  simp only [sq,Derivation.leibniz,smul_eq_mul,h.orbit.model.d_k]
  linear_combination x 0^2*c x*hy - 2*x 0^2*c x*y x*h.cx

theorem dC₀ : Vanish R x (c x*D (c x)) := h.C₀.right h.dc_mem

theorem dY₀ : Vanish R x (c x*D (y x)) := by
  rw [h.dy]
  exact h.Y₀.left (R.mul_mem (ofNat_mem R 2) (R.sub_mem (R.sub_mem h.U R.one_mem) h.alpha))

theorem dW₀ : Vanish R x (c x*D (w x)) := by
  rw [h.dw]
  apply h.W₀.left
  repeat' first | exact h.U | exact h.alpha | exact h.dc_mem | apply R.mul_mem |
    apply R.sub_mem | apply R.add_mem | apply ofNat_mem

end Chart
end QS.IndependentClock.Horizon.Velocity
