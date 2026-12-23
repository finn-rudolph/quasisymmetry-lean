module

public import QS.Lib.IndependentClockDimensionTwoThirds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The residue of the direction at infinity of curvature. -/

public section

namespace QS.IndependentClock
open AtPole Direction

variable {K : Type*} [Field K] [CharZero K] {D : Derivation ℤ K K}
  {o : K → ℚ} {x t a b l : K} {r : ℚ} (h : Horizon D o)
include h

theorem AtPole.Near.euler (hx : Near o x r) : Near o (D x) 0 := by
  by_cases hr : r = 0
  · rw [← logD_mul D x]
    simpa [hr] using (h.log x).mul h hx
  rw [← logD_mul D x]
  simpa [hx.exp_zero h hr] using (h.log x).mul h hx

omit [CharZero K] in
theorem AtPole.Near.sign (hx : Near o (x^2) 1) :
    ∃ T : ℚ, T^2 = 1 ∧ Near o x T := by
  by_cases hh : Near o x 1
  · exact ⟨1,one_pow _,hh⟩
  refine ⟨-1,by norm_num,?_⟩
  simp only [Near, Rat.cast_one, Rat.cast_neg, sub_neg_eq_add] at *
  by_contra hn
  obtain ⟨hm,h₁⟩ := not_or.mp hh
  obtain ⟨hp,h₂⟩ := not_or.mp hn
  rw [show x^2-1 = (x+1)*(x-1) by ring] at hx
  have he := hx.resolve_left (mul_ne_zero hp hm)
  rw [h.order.mul _ _ hp hm] at he
  linarith

theorem Direction.Principal.angular (q : Direction.Principal D t a b l) :
    ∃ T : ℚ, T^2 = 1 ∧ Near o t T ∧ Near o b 0 := by
  obtain ⟨A,V,ha,hv,hq⟩ := q.values h
  obtain ⟨hV,S,ht⟩ := q.bounded h ha hv hq
  subst V
  have hA := ha.eq_zero h (q.conic h).1
  subst A
  have hf := (((near_constant h ha).add h (ht.mul h (near_coeff h ha hv))).add h
    (hv.mul h (near_tail h ha hv (near_mult h ha hv) (h.log t)))).eq_zero h q.shape
  rw [zero_mul, add_zero] at hf
  have hS : S = 1 := by unfold constant coeff at hf; norm_num at hf; linarith
  subst S
  obtain ⟨T,hT,hx⟩ := ht.sign h
  have hn : T ≠ 0 := by intro he; rw [he] at hT; norm_num at hT
  have hh := hv.div h hx hn
  rw [mul_div_cancel_left₀ _ (hx.unit h hn).1,zero_div] at hh
  exact ⟨T,hT,hx,hh⟩

end QS.IndependentClock
