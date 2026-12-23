module

public import QS.Lib.IndependentClockExclusionLinearSine
public import QS.Lib.IndependentClockExclusionLinearElim
public import QS.Lib.IndependentClockExclusionLinearLast
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The vanishing shear and the two scalar equations at second order. -/

public section

namespace QS.ClockExclusion.Expansion

open ActiveClock MomentField Site Packed Triple

variable {u : Site} {i : Bool} (w : Expansion u i)

theorem zeros (ha : u.present 1 1) :
    u.B₁₁ = 0 ∧ u.C₂₁ = 0 ∧ w.x = 0 ∧ w.v = 0 := by
  have hm := (w.first ha).1
  unfold mCoeff at hm
  rw [w.riccati.1] at hm
  obtain ⟨hk,hs,_,_⟩ := w.constants
  have hb := shear_zero w.k_ne hk w.kj (w.offset_eq ha) w.q_first w.pi hm
  have he := (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right hs)).resolve_right
    u.N_ne)).resolve_left (by norm_num)
  have hc := w.pi
  rw [he,mul_zero,zero_add] at hc
  have hx := w.q_first
  rw [he,zero_mul,zero_mul] at hx
  have hx' := (mul_eq_zero.mp hx).resolve_right hk
  exact ⟨he,(mul_eq_zero.mp hc).resolve_left (by norm_num),hx',by rw [w.riccati.1,hx',mul_zero]⟩

theorem sub_final (ha : u.present 1 1) {p : Packed} (h : Gives w.env p 0) :
    Gives w.env (Linear.final p) 0 := by
  obtain ⟨hb,hc,hx,hv⟩ := w.zeros ha
  have hz : ∀ a ∈ Linear.zeros, Gives w.env a.2 (w.env a.1) := by
    intro a he
    simp only [Linear.zeros,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    all_goals
      simp only [w.s4,w.s5,w.s26,w.s29,hx,hv,hb,hc,map_zero]
      exact fun _ => empty_val _
  intro he
  have he' : ((Linear.lock (Linear.profile p)).substs Linear.zeros).ok = true := he
  exact (substs_val _ hz he').trans
    (w.locked (w.first ha).2 (w.subst h) (substs_ok he'))

theorem combo : Gives w.env Linear.combo 0 := by
  have self (p : Packed) : Gives w.env p (val w.env p) := fun _ => rfl
  unfold Linear.combo
  have hh : ∀ p q r : Packed, Gives w.env
      ((N₂.d.plus (p.times M₂.d)).plus ((q.times M₂.a).plus (r.times C₂.b))) 0 := by
    intro p q r
    have he := (w.n.d.add ((self p).mul w.m.d)).add
      (((self q).mul w.m.a).add ((self r).mul w.angular.b))
    simpa only [mul_zero,add_zero] using he
  exact hh _ _ _

theorem q_second (ha : u.present 1 1) : qValue w.k u.offset u.N w.X w.V = 0 := by
  have he := w.units.eq (w.sub_final ha w.q.d) Linear.check_qSecond
  simp only [Linear.qSecond,Linear.K,Linear.E,Form.sq,Form.sum,Form.prod,Form.val,
    w.s0,w.s2,w.s7,w.s8,w.s25,w.s27,← map_intCast c,← map_mul,← map_add] at he
  have hh := c.injective ((map_zero c).trans he)
  push_cast at hh
  unfold qValue Site.offset k
  linear_combination -hh

theorem scalar (ha : u.present 1 1) :
    residual w.k u.offset (I u*u.N) u.N w.X w.V = 0 := by
  have he := w.units.eq (w.sub_final ha w.combo) Linear.check_last
  simp only [Linear.residual,Linear.cv,Linear.cx,Linear.cn,Linear.K,Linear.E,Linear.W,
    Form.sq,Form.sum,Form.prod,Form.val,w.s0,w.s2,w.s7,w.s8,w.s25,w.s27,w.s35,
    ← map_intCast c,← map_mul,← map_add] at he
  have hh := c.injective ((map_zero c).trans he)
  push_cast at hh
  unfold residual Site.offset k
  linear_combination -hh

theorem impossible (w : Expansion u i) (ha : u.present 1 1) : False := by
  have hv := w.riccati.2
  rw [(w.zeros ha).2.2.1,zero_pow (by decide : 2 ≠ 0),add_zero] at hv
  obtain ⟨_,_,hu,ho⟩ := w.constants
  have he := residual_zero w.k_ne hu w.kj (w.offset_eq ha) hv (w.q_second ha) (w.scalar ha)
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 u.N_ne)) ho he

end QS.ClockExclusion.Expansion
