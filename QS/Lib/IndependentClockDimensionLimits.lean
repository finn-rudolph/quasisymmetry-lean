module

public import QS.Lib.IndependentClockDimensionPrincipal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At k infinity logarithmic derivatives give a rational leading value
for t*b and a, and hence for t² itself. -/

public section

namespace QS.IndependentClock.Direction

open AtPole

variable {K : Type*} [Field K] [CharZero K] {D : Derivation ℤ K K}
  {t a b l : K} {o : K → ℚ} {A V M U : ℚ}

variable (h : Horizon D o)
include h

theorem near_constant (ha : Near o a A) : Near o (constant a) (constant A) :=
  ((((Near.num o 8).neg h).add h ((Near.num o 22).mul h ha)).sub h (ha.pow h 3)).add h
    ((Near.num o 4).mul h (ha.pow h 4))

theorem near_coeff (ha : Near o a A) (hv : Near o (t*b) V) :
    Near o (coeff a (t*b)) (coeff A V) :=
  (((Near.num o 8).sub h ((Near.num o 14).mul h ha)).add h
    ((Near.num o 16).mul h (ha.pow h 2))).add h ((Near.num o 2).mul h hv)

theorem near_tail (ha : Near o a A) (hv : Near o (t*b) V) (hm : Near o l M)
    (hu : Near o (logD D t) U) : Near o (tail a (t*b) l (logD D t)) (tail A V M U) := by
  have ht := (((Near.num o 14).sub h ((Near.num o 40).mul h ha)).add h
    ((Near.num o 11).mul h (ha.pow h 2))).add h ((Near.num o 4).mul h hv)
  have hl := ((Near.num o 16).neg h).add h ((Near.num o 7).mul h ha)
  have hg := ((((Near.num o 4).add h ha).add h hv).sub h
    ((Near.num o 5).mul h hm)).add h (hm.pow h 2)
  exact (ht.add h (hl.mul h hm)).add h ((hu.sub h hv).mul h hg)

theorem near_mult (ha : Near o a A) (hv : Near o (t*b) V) :
    Near o (mult D t a b) (expn o b+2+A-V) :=
  (((h.log b).add h (Near.num o 2)).add h ha).sub h hv

namespace Principal

variable (q : Principal D t a b l)
include q

theorem values :
    ∃ A V : ℚ, Near o a A ∧ Near o (t*b) V ∧ expn o (1+t^2) = 2*V := by
  let V := expn o (1+t^2)/2
  have hv : Near o (t*b) V := by
    have hh := (h.log (1+t^2)).div h (Near.num o 2) (by norm_num)
    rw [q.q_log, mul_div_cancel_left₀ _ two_ne_zero] at hh
    exact hh
  by_cases ha : a = 0
  · exact ⟨0,V,by rw [ha]; exact Near.zero o,hv,by unfold V; ring⟩
  have ht := (((Near.num o 2).add h hv).sub h (h.log a)).div h (Near.num o 3) (by norm_num)
  rw [q.a_log ha, show (2+t*b-(2-3*a+t*b))/3 = a by ring] at ht
  exact ⟨_,V,ht,hv,by unfold V; ring⟩

theorem nonisotropic (ha : Near o a A) (hv : Near o (t*b) V)
    (hq : expn o (1+t^2) = 2*V) : 0 ≤ V := by
  by_contra! hn
  have hs : Near o (1+t^2) 0 := by
    rw [Near.small]
    right
    rw [expn, ite_eq_right q.norm] at hq
    linarith
  have ht : Near o (t^2) (-1) := by
    simpa using hs.sub h (Near.one o)
  have ht' : t ≠ 0 := fun he => (ht.unit h (by norm_num)).1 (by rw [he]; norm_num)
  have hz : expn o t = 0 := by
    have he := ht.exp_zero h (by norm_num)
    rw [sq,h.exp_mul ht' ht'] at he
    linarith
  have hb := right_ne_zero_of_mul (hv.unit h hn.ne).1
  have he : expn o b = 0 := by
    have hh := hv.exp_zero h hn.ne
    rw [h.exp_mul ht' hb, hz, zero_add] at hh
    exact hh
  have hm := near_mult h ha hv
  rw [he,zero_add] at hm
  have hA : A = 0 ∨ 2-3*A+V = 0 := by
    by_cases hn' : A = 0
    · exact Or.inl hn'
    have h' := h.log a
    rw [ha.exp_zero h hn', q.a_log (ha.unit h hn').1] at h'
    exact Or.inr ((((Near.num o 2).sub h ((Near.num o 3).mul h ha)).add h hv).unique h h')
  have hl : 2+A-V = 0 ∨ -6*A+2*V = 0 := by
    by_cases hn' : 2+A-V = 0
    · exact Or.inl hn'
    have hu := h.log l
    have hln : l ≠ 0 := q.l_eq.symm ▸ mul_ne_zero (hm.unit h hn').1 hb
    rw [q.l_log hln, q.l_eq, h.exp_scale hm hn' b, he] at hu
    rw [mul_assoc (2 : K) t b] at hu
    exact Or.inr (((((Near.num o 6).neg h).mul h ha).add h ((Near.num o 2).mul h hv)).unique h hu)
  rcases hA with hA | hA <;> rcases hl with hl | hl <;> linarith

theorem bounded (ha : Near o a A) (hv : Near o (t*b) V)
    (hq : expn o (1+t^2) = 2*V) : V = 0 ∧ ∃ T : ℚ, Near o (t^2) T := by
  have hn := q.nonisotropic h ha hv hq
  have hpos : 0 < coeff A V := by
    unfold coeff
    nlinarith [sq_nonneg (8*A-7/2)]
  have hu := near_tail h ha hv (near_mult h ha hv) (h.log t)
  have hh := (((near_constant h ha).add h (hv.mul h hu)).neg h).div h
    (near_coeff h ha hv) hpos.ne'
  have he : t^2 =
      -(constant a + t*b*tail a (t*b) (mult D t a b) (logD D t))/coeff a (t*b) := by
    apply (eq_div_iff ((near_coeff h ha hv).unit h hpos.ne').1).mpr
    linear_combination q.shape
  rw [← he] at hh
  have hg := ((Near.one o).add h hh).ge h
  have hj := hg.resolve_left q.norm
  rw [expn, ite_eq_right q.norm] at hq
  exact ⟨by linarith, _,hh⟩

theorem alternatives :
    Near o (t*b) 0 ∧ ((a = 0 ∧ l = 0) ∨ (Near o a (2/3) ∧ Near o (117*t^2+145) 0)) := by
  obtain ⟨A,V,ha,hv,hq⟩ := q.values h
  obtain ⟨hV,T,ht⟩ := q.bounded h ha hv hq
  subst V
  have hs := near_tail h ha hv (near_mult h ha hv) (h.log t)
  have hf := (((near_constant h ha).add h (ht.mul h (near_coeff h ha hv))).add h
    (hv.mul h hs)).eq_zero h q.shape
  rw [zero_mul, add_zero] at hf
  refine ⟨hv,?_⟩
  by_cases h₀ : A = 0
  · rw [h₀] at ha hf
    have h₁ : a = 0 := by
      by_contra hn
      have he := h.log a
      rw [q.a_log hn] at he
      have hg := (((Near.num o 2).sub h ((Near.num o 3).mul h ha)).add h hv).unique h he
      linarith [ha.exp_neg hn]
    have hT : T = 1 := by unfold constant coeff at hf; norm_num at hf; linarith
    have htn : t ≠ 0 := fun he => (ht.unit h (by rw [hT]; norm_num)).1 (by rw [he]; norm_num)
    have h₂ : l = 0 := by
      by_contra hn
      have he := h.log l
      rw [q.l_log hn, mul_assoc (2 : K) t b] at he
      have hg := ((((Near.num o 6).neg h).mul h ha).add h ((Near.num o 2).mul h hv)).unique h he
      have hl := hv.mul h (near_mult h ha hv)
      rw [zero_mul, mul_assoc, mul_comm b, ← q.l_eq] at hl
      have hl' := hl.pow h 2
      rw [mul_pow, zero_pow (by decide : 2 ≠ 0)] at hl'
      have hy := hl'.div h ht (by rw [hT]; norm_num)
      rw [mul_div_cancel_left₀ _ (pow_ne_zero _ htn),zero_div] at hy
      have hx := hy.exp_neg (pow_ne_zero 2 hn)
      rw [sq, h.exp_mul hn hn] at hx
      linarith
    exact Or.inl ⟨h₁,h₂⟩
  have he := h.log a
  rw [q.a_log (ha.unit h h₀).1, ha.exp_zero h h₀] at he
  have ha' : A = 2/3 := by
    have ht' := (((Near.num o 2).sub h ((Near.num o 3).mul h ha)).add h hv).unique h he
    linarith
  rw [ha'] at ha hf
  have h₁ := ((Near.num o 117).mul h ht).add h (Near.num o 145)
  unfold constant coeff at hf
  norm_num at hf
  rw [show 117*T+145 = 0 by linarith] at h₁
  exact Or.inr ⟨ha,h₁⟩

end Principal
end QS.IndependentClock.Direction
