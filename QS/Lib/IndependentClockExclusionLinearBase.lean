module

public import QS.Lib.IndependentClockExclusionLinearProfile
public import QS.Lib.IndependentClockExclusionLinearTilt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.IntermediateField

/-! The first-order scalar equation and the first cosine. The latter
forces the initial value of Y to be −I₂. -/

@[expose] public section

namespace QS.ClockExclusion.Expansion

open ActiveClock MomentField Site Linear Packed

noncomputable section

variable {u : Site} {i : Bool} (w : Expansion u i)

theorem q_first : w.x*(w.k+52) = u.B₁₁*w.k*u.N := by
  have he := w.units.eq (w.subst w.q.b) check_qFirst
  simp only [qFirst,Linear.K,Form.sq,Form.sum,Form.prod,Form.val,w.s0,w.s2,w.s4,w.s5,w.s26,
    ← map_intCast c,← map_mul,← map_add] at he
  have hh := c.injective ((map_zero c).trans he)
  push_cast at hh
  rw [w.riccati.1] at hh
  unfold k
  linear_combination (1/6)*hh

def mCoeff :=
  3*u.B₁₁*u.N*(54*u.offset*w.k + 39*w.k + 614) + 108*w.k*u.C₂₁*u.N +
  2*w.v*(6*w.k+1127+7660*w.j) - 2*w.x*(6*w.k-185-820*w.j)

theorem m_first : Higher u.o (u.test w.mCoeff (24*(I u+w.r)*u.N⁻¹) 0 0 0) 0 := by
  have hv : Gives w.env reducedM 0 := by
    have hh := w.m.b.add (((num w.env (-2)).mul (Packed.var w.env 4)).mul w.m.a)
    rwa [mul_zero,add_zero] at hh
  have he := w.units.eq (w.subst hv) check_mFirst
  simp only [mFirst,Linear.K,Linear.E,Linear.J,Form.sq,Form.sum,Form.prod,Form.val,
    w.s0,w.s1,w.s2,w.s3,w.s4,w.s5,w.s6,w.s19,w.s25,w.s26,w.s27,w.s29,w.s35] at he
  left
  simp only [Site.test,linear,mCoeff,k,j,offset,map_add,map_mul,map_sub,map_pow,
    map_ofNat,map_zero,zero_mul,add_zero]
  push_cast at he
  linear_combination -he

theorem first (ha : u.present 1 1) : w.mCoeff = 0 ∧ w.r = -I u := by
  obtain ⟨hh,h₁,_⟩ := u.separate w.m_first
  have he := (mul_eq_zero.mp (h₁ ha).1).resolve_right (inv_ne_zero u.N_ne)
  have hr := (mul_eq_zero.mp he).resolve_left (by norm_num)
  exact ⟨hh,eq_neg_of_add_eq_zero_right hr⟩

end
end QS.ClockExclusion.Expansion
