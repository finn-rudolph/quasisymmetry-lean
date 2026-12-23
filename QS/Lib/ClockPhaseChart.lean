module

public import QS.Lib.ClockPhaseReverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Divisibility in the reversed chart forces the impossible scale n⁴=0.
The linear term left in the remainder is essential. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}
variable {k e : ℂ}

theorem Two.good (p : Two u a b) (h : Frame u r L) (ht : Tests u k)
    (hv : v.o u.z = 0) : Good u (u.K-c k) v := by
  by_cases hb : Bad u v
  · obtain ⟨j,hj,_⟩ := ht.localTest v hb
    exact remove_good h hb hj (sub_mem h.K (C_mem _ _)) (p.poles h ht hb).2.1
  apply unchanged h hv (by by_contra he; exact hb ⟨hv,he⟩) (sub_mem h.K (C_mem _ _))
    (v.reg.sub_mem (h.ordinary hv).1 (v.const _))
  obtain ⟨d,hd,he⟩ := p.factor h ht
  rw [he]
  intro hx
  exact hb (p.info hv (hx.factor.resolve_left fun he' => hd he'.const_zero)).1

theorem Frame.reverse_bound (h : Frame u r 2) (hv : v.o u.z < 0) :
    u.scaledA + c u.g*X u r*U u r ∈ v.reg := by
  have hh := (h.principal hv).angle (h.common _)
  have hy : laurentConj (u.phaseAt r) ∈ v.reg := by
    rw [u.phaseStar]
    exact v.reg.mul_mem (v.const _) (v.inv_mem hv.le)
  let y := laurentConj (u.phaseAt r)
  have hm := v.reg.mul_mem (v.reg.mul_mem (v.const Complex.I) (v.const u.g))
    (v.reg.add_mem (v.reg.pow_mem hy 2) (v.reg.mul_mem (ofNat_mem _ 2) hy))
  convert v.reg.sub_mem hh hm using 1
  rw [topA,topK,topF,X,U,phaseAt]
  simp only [map_mul c,map_pow c,map_ofNat c]
  ring

theorem Frame.reverse (h : Frame u r 2) (ht : Tests u k)
    (hu : c u.n^2*u.K = c u.g*X u r^2+c d)
    (ho : ∀ v, v.o u.z = 0 → Good u (u.K-c k) v) :
    ∃ e, conj e = e ∧ c u.n^2*lift u (u.K-c k) = c u.g*X u r*U u r+c e := by
  let J := c u.n^2*lift u (u.K-c k) - c u.g*X u r*U u r
  have hh : laurentConj J = J := by
    unfold J
    rw [map_sub,map_mul,map_pow,u.cn',lift_star _ (by rw [map_sub,u.cK,conj_c,ht.real]),
      map_mul,map_mul,X_star,U_star,conj_c,h.real]
  have hr : Ordinary u.z J := by
    intro v hv
    obtain ⟨hx,hy⟩ := low_ord r hv
    exact v.reg.sub_mem (v.reg.mul_mem (v.reg.pow_mem (v.const _) 2) (ho v hv).1)
      (v.reg.mul_mem (v.reg.mul_mem (v.const _) hx) hy)
  have hi (v : Place) (hv : v.o u.z < 0) : J ∈ v.reg := by
    have hh := (h.endK hv).sub (Near.zero.mpr
      (show v.small (c k/u.z^2) by
        rw [div_eq_mul_inv,← inv_pow,sq,mul_comm]
        exact ((v.small_inv hv).mul (v.inv_mem hv.le)).mul (v.const k)))
    rw [← sub_div,sub_zero] at hh
    have hn := div_ne_zero (mul_ne_zero h.common.coeff.ng (pow_ne_zero 2 h.common.coeff.nr))
      (pow_ne_zero 2 u.nn)
    have hne := (div_ne_zero_iff.mp (Place.small.unit hh hn).1).1
    have he := v.reg.mul_mem (v.reg.mul_mem (v.reg.mul_mem
      (v.reg.mul_mem (ofNat_mem _ 2) (v.const k)) (v.const u.g)) (low_end r hv).1.reg)
      (v.reg.mul_mem (low_end r hv).2.reg (hh.inv hn).reg)
    convert v.reg.add_mem (h.reverse_bound hv) he using 1
    unfold J
    rw [lift,map_sub,derivative_C,sub_zero,scaledA]
    have hn' := u.cn
    field_simp [u.nz]
    have hd : c u.n * derivative ℂ u.K = 2*c u.g * X u r * U u r := by
      apply mul_left_cancel₀ hn'
      linear_combination rate_K hu
    linear_combination u.K*hd
  obtain ⟨e,he,he'⟩ := u.phase.constant hh hr hi
  exact ⟨e,he',by rw [← he]; unfold J; ring⟩

end
end QS.ClockCurve.Curve.PhaseTest
