module

public import QS.Lib.ClockCurveExclusionSpin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Descent of the two common Laurent bounds and completion of the
quadratic square. -/

public section

namespace QS.ClockCurve.Curve.SpinTop

open LaurentSeries TaylorField ActiveClock
open scoped ComplexConjugate

variable {u : Curve} {r a v b : ℂ} (h : u.SpinTop r a v b)
include h

theorem constant (ho : u.Clean) :
    ∃ d, u.spinDef a b = c d ∧ conj d = d := by
  refine u.phase.constant (u.c_def h.ca h.cb) ?_ (fun p hp => h.J2 ⟨p,hp⟩)
  intro p hp
  exact p.reg.sub_mem (ho.1 p hp) (p.reg.mul_mem (p.const a)
    (p.reg.pow_mem (p.reg.sub_mem (p.reg.mul_mem (ofNat_mem p.reg 2) (ho.2 p hp)) (p.const b)) 2))

theorem rate (ho : u.Clean) (hd : u.RatesOrd) : u.spinDiff r v = 0 := by
  have he : Ordinary u.z (u.spinDiff r v) := by
    intro p hp
    exact p.reg.sub_mem (p.reg.sub_mem (hd.1 p hp) (p.reg.mul_mem (p.reg.mul_mem
      (ofNat_mem p.reg 2) (p.const _)) (ho.A_ord p hp))) (p.reg.mul_mem (p.const _) (hd.2 p hp))
  have hi (p : Place) (hp : p.o u.z < 0) : u.spinDiff r v ∈ p.reg := by
    obtain ⟨e,_,hh⟩ := h.J3 ⟨p,hp⟩
    simpa only [sub_add_cancel] using p.reg.add_mem hh.regular (p.const e)
  obtain ⟨d,h₁,h₂⟩ := u.phase.constant (u.c_diff h.cr h.cv) he hi
  obtain ⟨p⟩ := u.infinity
  obtain ⟨e,h₃,h₄⟩ := h.J3 p
  rw [h₁,← map_sub] at h₄
  have heq := sub_eq_zero.mp h₄.const_zero
  rw [← heq,h₂] at h₃
  have hz : d = 0 := by linear_combination h₃/2
  rw [h₁,hz,map_zero]

theorem quadratic (ho : u.Clean) (hd : u.RatesOrd) :
    ∃ s w Z, conj s = s ∧ conj w = w ∧ u.Quadratic r a v s w Z := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  obtain ⟨d,he,hc⟩ := h.constant ho
  have hh := h.rate ho hd
  let l := v/(2*a)
  let Z := c a * derivative ℂ u.f / c (u.n*r)
  have hl : 2*c a*c l = c v := by
    rw [← map_ofNat c 2,← map_mul,← map_mul]
    exact congrArg c (mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h.na))
  have hn := (map_ne_zero c).mpr (mul_ne_zero u.nn h.nr)
  have hf (s : ℂ) : derivative ℂ (u.offset s) = derivative ℂ u.f := by
    change derivative ℂ (u.f-c s) = _
    rw [map_sub,derivative_C,sub_zero]
  have hℓ : conj l = l := by rw [show l = v/(2*a) from rfl,map_div₀,map_mul,map_ofNat,h.cv,h.ca]
  refine ⟨b+l,d+a*l^2,Z,?_,?_,h.nr,h.na,?_,?_,?_,?_⟩
  · rw [map_add,h.cb,hℓ]
  · rw [map_add,map_mul,map_pow,hc,h.ca,hℓ]
  · rw [hf]
    exact (mul_div_cancel₀ _ hn).symm
  · simp only [spinDef,offset] at he
    simp only [offset,map_add,map_mul,map_pow]
    linear_combination he + (2*u.F-c b-c l)*hl
  · have ht := congrArg (derivative ℂ) he
    rw [spinDef,map_sub,derivative_mul,derivative_C,derivative_pow,hf,derivative_C] at ht
    change derivative ℂ u.K - 2*c (u.n*r)*u.A - c v*derivative ℂ u.f = 0 at hh
    unfold Z
    rw [← mul_div_assoc, eq_div_iff hn]
    simp only [offset,map_add, Nat.cast_one, pow_one] at ht ⊢
    linear_combination (ht - hh + derivative ℂ u.f * hl)/2
  · intro p hp
    have hr : u.f ∈ p.reg := by
      simpa only [sub_add_cancel] using
        p.reg.add_mem (show u.f-c (b+l) ∈ p.reg from hp.regular) (p.const (b+l))
    exact p.div_const (p.reg.mul_mem (p.const a) (u.f_rate hd.2 hr)) _

theorem orbit (ho : u.Clean) (hd : u.RatesOrd) : ∃ m t Z, conj m = m ∧ u.Orbit r a v m t Z := by
  obtain ⟨s,w,Z,hs,hw,hq⟩ := h.quadratic ho hd
  refine ⟨_,_,_,?_,hq.orbit rfl⟩
  rw [map_mul,map_sub,map_mul,map_ofNat,h.ca,hs,hw]

end QS.ClockCurve.Curve.SpinTop
