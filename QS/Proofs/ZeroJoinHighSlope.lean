module

public import QS.Proofs.ZeroJoinHighOrders
public import QS.Proofs.ZeroJoinHighPressure
public import QS.Proofs.ZeroJoinHighCurvature
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Flux slopes on the joining meridian. B is the speed, e the inverse flux scale in the following
calculation. -/

@[expose] public section

namespace QS.Meridian.High.Point.View

section

variable {K : Type} [Field K]

private theorem mixed_g (T : K →+ K) (ht : ∀ a b, T (a*b) = T a*b+a*T b)
    (B e k g q t P piTerm Xb Xg : K) (hb : B ≠ 0)
    (hP : T P = 0) (hB : T B = g*B) (he : T e = q*e) (hg : g = -q-t)
    (hpiTerm : B^2*e*piTerm = P)
    (hf : P = B*(e*k*B-Xb)) (hx : Xg*B+g*Xb = T Xb + e*k*T B) :
    Xg = e*(T k-t*k+2*g*piTerm) := by
  have hd := congrArg T hf
  rw [hP,ht,map_sub,ht,ht,hB,he] at hd
  rw [hB] at hx
  apply mul_left_cancel₀ (pow_ne_zero 2 hb)
  linear_combination B*hx + hd + (B^2*e*k)*hg - 2*g*hpiTerm - 2*g*hf

end

noncomputable section

variable {b : Point 0} {K : Type} [Field K] (v : b.View K)

def piTerm := v.X b.pressure * v.p b.r * (v.p b.speed)⁻¹

theorem inv_e : v.p b.ell*v.p b.speed*v.p b.r = 1 := by
  rw [← v.p.map_mul,← v.p.map_mul,b.inv_e,v.p.map_one]
theorem ell_ne : v.p b.ell ≠ 0 :=
  left_ne_zero_of_mul (left_ne_zero_of_mul (show v.p b.ell*v.p b.speed*v.p b.r ≠ 0 by
    rw [v.inv_e]; exact one_ne_zero))
theorem Tb : v.T (v.p b.speed) = v.p b.g*v.p b.speed := by
  rw [v.map,b.Tb,v.p.map_mul]
theorem Tr : v.T (v.p b.r) = v.p b.t*v.p b.r := by rw [v.map,b.Tr,v.p.map_mul]
theorem Te : v.T (v.p b.ell) = v.p b.q*v.p b.ell := by rw [v.map,b.Te,v.p.map_mul]
theorem gt : v.p b.g = -v.p b.q-v.p b.t := by rw [b.gt,v.p.map_sub,v.p.map_neg]
theorem Tt : v.T (v.p b.t) = v.p b.k*v.p b.n-(v.p b.t)^2 := by
  rw [v.map,b.Tt,v.p.map_sub,v.p.map_mul,map_pow]

theorem Xg : v.X b.g = v.p b.ell*(v.T (v.p b.k)-v.p b.t*v.p b.k+2*v.p b.g*v.piTerm) := by
  refine mixed_g v.T v.prod _ _ _ _ _ _ _ _ _ _ v.speed_ne v.pressure_TX
    v.Tb v.Te v.gt ?_ v.pressure_force ?_
  · unfold piTerm
    calc
      _ = v.X b.pressure*(v.p b.ell*v.p b.speed*v.p b.r)*
          (v.p b.speed*(v.p b.speed)⁻¹) := by ring
      _ = _ := by rw [v.inv_e,mul_inv_cancel₀ v.speed_ne,mul_one,mul_one]
  · have h := v.xt b.speed
    rwa [b.Tb,v.xp] at h

theorem Xk : v.X b.k = v.p b.ell*(v.T (v.p b.q)+(v.p b.k)^2+(v.p b.q)^2) := by
  rw [X,b.Xk,v.p.map_mul,v.p.map_add,v.p.map_add,map_pow,map_pow,v.map]
theorem Xr : v.X b.r = v.p b.ell*(v.p b.n*v.p b.r) := by
  rw [X,b.Xr,v.p.map_mul,v.p.map_mul]
theorem XJ : v.X b.data.J = v.X b.k := by
  have hn (x y) : v.X (x-y) = v.X x - v.X y := by rw [X,map_sub,v.p.map_sub]
  have hp (x y) : v.X (x+y) = v.X x + v.X y := by rw [X,map_add,v.p.map_add]
  have h₁ : v.X 1 = 0 := by rw [X,show b.X 1 = 0 from b.j.op.d_one true,v.p.map_zero]
  rw [b.cyclic.J,b.beta_eq,v.xp,hn,v.xp,hp,h₁,v.Xeta,v.eta,v.p.map_add,v.eta,
    v.p.map_one,zero_mul,zero_mul,zero_add,sub_zero,add_zero,mul_zero,
    mul_one,add_zero]

theorem XH : v.X b.data.H = v.X b.r*v.p b.g+v.p b.r*v.X b.g := by
  have hn (x y) : v.X (x-y) = v.X x - v.X y := by rw [X,map_sub,v.p.map_sub]
  rw [b.H_eq,v.xp,hn,v.xp,v.p.map_sub,v.p.map_mul,v.Xeta,v.eta]
  ring

theorem XF (c : ℝ) : v.X (b.data.H - b.const c*b.data.J) =
    v.X b.r*v.p b.g+v.p b.r*v.X b.g - v.num c*v.X b.k := by
  have hn (x y) : v.X (x-y) = v.X x - v.X y := by rw [X,map_sub,v.p.map_sub]
  have hc : v.X (b.const c) = 0 := by rw [X,b.Xc,v.p.map_zero]
  rw [hn,v.XH,v.xp,hc,zero_mul,zero_add,v.XJ,num]

end
end QS.Meridian.High.Point.View
