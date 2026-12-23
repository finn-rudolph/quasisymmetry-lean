module

public import QS.Lib.ClockPhaseEnds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A stationary real first harmonic at a non-real point of the
clock is constant. The same applies after subtracting another first
harmonic with prescribed slope. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}

theorem Pair.rigid (p : Pair u a) (ha : At u v a)
    (hf : f ∈ rational u) (hc : laurentConj f = f) (ho : Ordinary u.z f)
    (hi : ∀ w : Place, w.o u.z < 0 → f/u.z ∈ w.reg)
    (hd : v.small (derivative ℂ f)) (hb : Near v f b) (hb' : conj b = -b) : f = 0 := by
  obtain ⟨d,e,he,hr⟩ := sine hf hc ho hi
  rw [he,map_add,map_add,derivative_C,derivative_mul,derivative_mul,derivative_C,
    derivative_C,u.Dz,Dz_inv] at hd
  have hh : v.small (c e*u.z-c (conj e)*u.z⁻¹) := by
    have hn := (map_ne_zero c).mpr (mul_ne_zero Complex.I_ne_zero u.nn)
    convert hd.mul (v.inv_const (Complex.I*u.n)) using 1
    field_simp [u.nz]
    ring
  have hs := (((Near.const v e).mul ha.z).sub ((Near.const v (conj e)).mul
    (ha.z.inv ha.nz))).eq (Near.zero.mpr hh)
  have heq : e*a^2 = conj e := by
    have h := (sub_eq_zero.mp hs)
    field_simp [ha.nz] at h
    exact h
  have heq' := congrArg (starRingEnd ℂ) heq
  rw [map_mul,map_pow,starRingEnd_self_apply,← heq] at heq'
  have hn := right_ne_zero_of_mul p.finite
  have ez : e = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero hn (s_ne a))
    rw [zero_mul,s]
    linear_combination heq'
  rw [ez,map_zero,map_zero,map_zero,zero_mul,zero_mul,add_zero,add_zero] at he
  rw [he] at hb ⊢
  have he' := hb.eq (Near.const v d)
  subst b
  rw [show d = 0 by linear_combination (hr-hb')/(-2),map_zero]

theorem slope_star (u : Curve) (a : ℂ) : laurentConj (slope u a) = slope u a := by
  rw [slope,map_mul,map_sub,map_mul,map_mul,conj_c,conj_c,conj_c,Complex.conj_I,
    starRingEnd_self_apply,u.phase.star,map_inv₀,u.phase.star,inv_inv,map_neg]
  ring

theorem Pair.prescribed (p : Pair u a) (ha : At u v a)
    (hf : f ∈ rational u) (hc : laurentConj f = f) (ho : Ordinary u.z f)
    (hi : ∀ w : Place, w.o u.z < 0 → f/u.z ∈ w.reg)
    (hd : Near v (derivative ℂ f) (u.n*d)) (hr : conj d = d)
    (hb : Near v f b) (hb' : conj b = -b) : f = -c (d/s a)*slope u a := by
  let Q := c (d/s a)
  have hQ : laurentConj Q = Q := by unfold Q; rw [conj_c,map_div₀,hr,s_real]
  have hm : slope u a ∈ rational u := by
    have hz := mem_adjoin_simple_self ℂ u.z
    exact mul_mem (C_mem _ _) (sub_mem (mul_mem (C_mem _ _) hz) (mul_mem (C_mem _ _) (inv_mem hz)))
  have hz : f+Q*slope u a = 0 := by
    refine p.rigid ha (add_mem hf (mul_mem (C_mem _ _) hm)) ?_ ?_ ?_ ?_
      (hb.add ((Near.const v (d/s a)).mul ha.height)) ?_
    · rw [map_add,map_mul,hc,hQ,slope_star]
    · intro w hw
      exact w.reg.add_mem (ho w hw) (w.reg.mul_mem (w.const _) (w.reg.mul_mem (w.const _)
        (w.reg.sub_mem (w.reg.mul_mem (w.const _) (Or.inr hw.ge)) (w.reg.mul_mem
          (w.const _) (w.inv_mem hw.le)))))
    · intro w hw
      rw [add_div,mul_div_assoc,slope,mul_div_assoc,sub_div,mul_div_cancel_right₀ _ u.nz]
      exact w.reg.add_mem (hi w hw) (w.reg.mul_mem (w.const _) (w.reg.mul_mem (w.const _)
        (w.reg.sub_mem (w.const _) (w.div_mem (w.reg.mul_mem (w.const _) (w.inv_mem hw.le)) hw.le))))
    · have h₀ : Near v (T u a+c (s a)) (s a) := by rw [T,sub_add_cancel]; exact ha.line_near
      have hh := hd.add ((Near.const v (d/s a)).mul ((Near.const v (-u.n)).mul h₀))
      rw [map_add,derivative_mul,Dslope,show derivative ℂ Q = 0 from derivative_C _,
        zero_mul,zero_add,← map_neg]
      rw [show u.n*d+d/s a*(-u.n*s a)=0 by field_simp [s_ne a]; ring] at hh
      exact Near.zero.mp hh
    · rw [map_add,map_mul,hb',map_div₀,hr,s_real,height_conj]
      ring
  change f = -Q * slope u a
  linear_combination hz

end
end QS.ClockCurve.Curve.PhaseTest
