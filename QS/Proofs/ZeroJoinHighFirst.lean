module

public import QS.Proofs.ZeroJoinHighForce
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Nonflatness of the first factor at every joining point. -/

public section
namespace QS.Meridian.High

namespace Point
variable (b : Point 0)

theorem force_radial (ha : b.data.A = 0) :
    b.r*b.k + 2*(b.n*b.r) = b.X b.C - (-b.X b.pressure*b.data.I)*(b.r^2)^2 := by
  let hd := b.j.domain
  obtain ⟨d,h⟩ := b.pressureX
  rw [ha,zero_mul,add_zero] at h
  have h₀ : b.speed*b.X (b.r^2) = 2*(b.n*b.r) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 b.r_ne)
    rw [← b.Crr,C]
    ring
  apply mul_left_cancel₀ b.speed_ne
  have h₁ : b.speed*b.X b.C = b.speed*(b.X b.speed*b.r^2+2*(b.n*b.r)) := by
    rw [C,b.prodX,h₀]
  have h₂ : b.speed * b.data.I * b.r^2 = 1 := by
    rw [mul_comm b.speed,mul_assoc]; exact b.inv_C
  have h₃ := b.inv_e
  linear_combination -h₁ - (b.X b.pressure*b.r^2)*h₂ - b.r^2*h - (b.speed*b.r*b.k)*h₃

theorem first : b.data.quad b.T ≠ 0 := by
  let hd := b.j.domain
  let hc := b.j.charZero
  intro hz
  obtain ⟨ha,ht⟩ := b.deshear hz
  have hC := b.TC ht
  obtain ⟨d,hp⟩ := b.pressureT
  rw [ha,zero_mul] at hp
  have hi : b.T b.data.I = 0 := by
    have hn := right_ne_zero_of_mul (show b.data.I*b.C ≠ 0 by rw [b.inv_C]; exact one_ne_zero)
    apply mul_right_cancel₀ hn
    have h := congrArg b.T b.inv_C
    rw [b.prodT,hC,mul_zero,add_zero,show b.T 1 = 0 from b.j.op.d_one false] at h
    rw [h,zero_mul]
  have he : b.T (-b.X b.pressure*b.data.I) = 0 := by
    rw [b.prodT,map_neg,b.T_const hp,hi,neg_zero,zero_mul,mul_zero,add_zero]
  have hr : b.T (b.r^2) ≠ 0 := by
    rw [b.Trr]
    exact mul_ne_zero (mul_ne_zero (by norm_num) b.t_ne) (pow_ne_zero _ b.r_ne)
  have h := b.j.op.quartic (b.r_unit.pow 2) hr hC he (fun _ hv => b.T_const hv)
    b.Crr (b.Cn ht) b.Wt (b.force_radial ha)
  exact mul_ne_zero b.r_ne b.k_ne h

end Point

theorem Join.quad_visible {b : Join 0} {x : E3} (hx : x ∈ b.S) :
    Visible b.f x ((terms b.f).quad (along b.f.T)) :=
  let a : Point 0 := ⟨b,x,hx⟩
  a.pair.quad.visible.mp a.first

end QS.Meridian.High
