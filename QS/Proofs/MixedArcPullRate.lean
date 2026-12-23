module

public import QS.Proofs.MixedArcPull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The differentiated algebraic solve. The shifted coefficient and f cancel from the resulting equation. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace Pull

variable {I w iw m f x y T J L G g k : K} {D : K → K} {c : Profile}

def κ (e L x m : K) : K := -L*(x+e*m)/2

def kdot (e P I H04 H13 H22 L l G g m x y T k : K) : K :=
  L*(H22/2+3*H13*m/2+3*H04*m^2)+3*H04*l*g^2+
  e/4*(2*L*y+L*(2*I+P/2-1/2)-I^2*g+1) -
  (3*e/2)*(2*L*x*m*y+(L+2*g*y)*y+L*m*((T-2*y)*x-(e*L*m/4)*y)-
    g*((2*y-T)*y-L*G/4-(e*L*m/4)*x)) - κ e L x m*k

namespace State

variable (r : State D I c w iw m f x y T J L G g k)

include r

theorem l0 : L ≠ 0 := by
  have : L*G ≠ 0 := by rw [r.scale]; exact r.s.hw
  exact left_ne_zero_of_mul this

theorem inv : iw = L⁻¹*g := by
  rw [eq_inv_of_mul_eq_one_right r.s.arc.inv,← r.scale,eq_inv_of_mul_eq_one_right r.heq]
  ring

theorem dg : D G = κ (algebraMap ℝ K c.e) L x m * G := by
  rw [r.rad,← r.scale,κ]; ring

theorem dig : D g = -κ (algebraMap ℝ K c.e) L x m * g := by
  rw [eq_inv_of_mul_eq_one_right r.heq,r.s.hC.deriv.inv r.g0,r.dg]
  have := r.g0
  field_simp

theorem dl : D L = L*(2*x-κ (algebraMap ℝ K c.e) L x m) := by
  have h := congrArg D r.scale
  rw [r.s.hC.deriv.mul,r.dg,r.s.arc.dw,← r.scale] at h
  apply mul_right_cancel₀ r.g0
  linear_combination h

theorem phi : g*fφ c w iw m x y =
    L*(algebraMap ℝ K (c.higher 2 2)/2+3*algebraMap ℝ K (c.higher 1 3)*m/2+
      3*algebraMap ℝ K (c.higher 0 4)*m^2)+3*algebraMap ℝ K (c.higher 0 4)*L⁻¹*g^2+
    algebraMap ℝ K c.e/4*(2*L*y+L*(2*algebraMap ℝ K c.I+algebraMap ℝ K c.P/2-1/2)-
      algebraMap ℝ K c.I^2*g+1) := by
  rw [r.inv,← r.scale]
  simp only [fφ,fG,r.norm,map_mul,map_pow,map_div₀,map_inv₀,map_sub,map_add,map_ofNat,map_one]
  linear_combination (L*(algebraMap ℝ K (c.higher 2 2)/2+3*algebraMap ℝ K (c.higher 1 3)*m/2+
    3*algebraMap ℝ K (c.higher 0 4)*m^2)+algebraMap ℝ K c.e/4*
    (2*L*y+L*(2*algebraMap ℝ K c.I+algebraMap ℝ K c.P/2-1/2)+1)) * r.heq

theorem drift_eq : g*D (w*m*y-x) =
    2*L*x*m*y+(L+2*g*y)*y+L*m*D y-g*D x := by
  have hd := r.s.hC.deriv
  rw [hd.sub,hd.mul,hd.mul,r.s.arc.dw,r.s.arc.dm]
  linear_combination 2*g*y^2 * r.s.arc.inv +
    (2*x*m*y+y+m*D y) * (g*r.scale.symm + L*r.heq)

theorem dk : D k = kdot (algebraMap ℝ K c.e) (algebraMap ℝ K c.P) (algebraMap ℝ K c.I)
    (algebraMap ℝ K (c.higher 0 4)) (algebraMap ℝ K (c.higher 1 3))
    (algebraMap ℝ K (c.higher 2 2)) L L⁻¹ G g m x y T k := by
  have hd := r.s.hC.deriv
  have h := congrArg D r.rate
  rw [hd.mul,r.dg,r.flow.dA,map_div₀,map_mul,map_ofNat,map_ofNat] at h
  have h1 : D k = g*fφ c w iw m x y - 3*algebraMap ℝ K c.e/2*(g*D (w*m*y-x)) -
      κ (algebraMap ℝ K c.e) L x m*k := by
    linear_combination g*h - (D k+κ (algebraMap ℝ K c.e) L x m*k)*r.heq
  rw [h1,r.phi,r.drift_eq,r.dx,r.dy,r.beta,kdot]
  ring

theorem solve_rate :
    D (F c L G g m x y T k) + (κ (algebraMap ℝ K c.e) L x m - 4*x)*F c L G g m x y T k -
    6*algebraMap ℝ K c.e*g*Q c L G g m x y T k +
    (72*algebraMap ℝ K (c.higher 0 4)*m^2 + 36*algebraMap ℝ K (c.higher 1 3)*m)*
      (L^2*G+2*L*y) = 0 := by
  have hd := r.s.hC.deriv
  have h := congrArg D r.solve
  rw [hd.mul,hd.mul,hd.ofNat,hd.sq,r.s.arc.dw,hd.mul G,r.dg] at h
  have h1 : D (drift c m f) = algebraMap ℝ K c.e*D f -
      (12*algebraMap ℝ K (c.higher 0 4)*m^2+6*algebraMap ℝ K (c.higher 1 3)*m)*D m := by
    simp only [drift,hd.sub,hd.mul,hd.const,hd.ofNat,hd.cube,hd.sq]; ring
  rw [h1] at h
  have hh : w^2*D m = G*(L^2*G+2*L*y) := by
    rw [r.s.arc.dm]
    linear_combination 2*w*y * r.s.arc.inv - (w+L*G+2*y) * r.scale
  apply mul_left_cancel₀ r.g0
  linear_combination -h + 4*x*r.solve + 6*algebraMap ℝ K c.e*r.prescribed -
    6*algebraMap ℝ K c.e*Q c L G g m x y T k*r.heq -
    (72*algebraMap ℝ K (c.higher 0 4)*m^2+36*algebraMap ℝ K (c.higher 1 3)*m)*hh

end State

end Pull

end
end QS.RankMixed.MixedArc
