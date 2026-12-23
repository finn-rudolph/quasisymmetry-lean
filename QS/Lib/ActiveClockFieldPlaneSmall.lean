module

public import QS.Lib.ActiveClockFieldPlanePole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The possible zero direction would have to satisfy three inconsistent
equations at scale one half. -/

public section

namespace QS.ActiveClock.Torsion.Plane

open MomentField

variable {K : Type*} [Field K] [CharZero K] {o : K → ℚ} {U V H N P : K}
    {t : ℚ} (p : Plane o U V H N P)
include p

theorem V_small (ht : t < 1/2) (hu : Higher o U t) (hv : OrdGe o V t)
    (hc : Higher o (8*P*H*U^3) (t+t)) : Higher o V t := by
  have hh := p.regular_quad ht hu.ge hv hc
  have h₁ := ((hu.mul_ge p.order hu.ge).add p.order
    (p.scale (hu.mul_ge p.order hv) (p.num 5))).sub p.order hh
  have h₂ : Higher o (((6-2*t : ℚ) : K)*V^2) (t+t) := by
    convert h₁ using 1
    push_cast
    ring
  exact p.square_high (p.rat_cancel (by linarith : 6-2*t ≠ 0) h₂)

theorem bounded : OrdGe o U 0 ∧ OrdGe o V 0 := by
  have hu : OrdGe o U 0 := or_iff_not_imp_left.mpr fun hn => le_of_not_gt (p.no_U_pole hn)
  refine ⟨hu, or_iff_not_imp_left.mpr fun hn => le_of_not_gt fun hv => ?_⟩
  have hh := p.V_small (by linarith : o V < 1/2) (Higher.of_ge hu hv)
    (OrdGe.of_eq rfl) (Higher.of_ge (p.cubic hu) (by linarith))
  exact hh.exact_false hn rfl

theorem diagonal : Higher o (U-V) 0 := by
  obtain ⟨hu, hv⟩ := p.bounded
  have h := p.ric_leading (by norm_num) (by norm_num) (by norm_num) hu hv
  rw [Rat.cast_zero, sub_zero, one_mul] at h
  rcases Higher.product p.order h with h₁ | h₁
  · exact h₁.sub p.order (p.V_small (by norm_num) h₁ hv (Higher.of_ge (p.cubic hu) (by norm_num)))
  · exact h₁

theorem small_scale (ht : 0 < t) (ht' : t < 1/2) (hu : OrdGe o U t) (hv : OrdGe o V t) :
    Higher o U t ∧ Higher o V t := by
  have hc := Higher.of_ge (p.cubic hu) (by linarith : t+t < 1+3*t)
  have hh := Higher.product p.order (p.ric_leading ht'.le ht'.le (by linarith) hu hv)
  have h₁ : Higher o U t := Classical.byContradiction fun h =>
    p.quadratic_exclusion ht' ht.ne' hu hv h (hh.resolve_left h) hc
  exact ⟨h₁, p.V_small ht' h₁ hv hc⟩

theorem half_bounds (h₁ : Higher o U 0) (h₂ : Higher o V 0) :
    OrdGe o U (1/2) ∧ OrdGe o V (1/2) := by
  have hu : OrdGe o U (1/2) := by
    apply or_iff_not_imp_left.mpr
    intro hn
    by_contra! ht
    by_cases hv : OrdGe o V (o U)
    · exact (p.small_scale (h₁.resolve_left hn) ht (OrdGe.of_eq rfl) hv).1.exact_false hn rfl
    obtain ⟨hv₀, hv'⟩ := not_or.mp hv
    have hl := lt_of_not_ge hv'
    exact (p.small_scale (h₂.resolve_left hv₀) (hl.trans ht)
      (Or.inr hl.le) (OrdGe.of_eq rfl)).2.exact_false hv₀ rfl
  refine ⟨hu, or_iff_not_imp_left.mpr fun hn => le_of_not_gt fun ht => ?_⟩
  exact (p.small_scale (h₂.resolve_left hn) ht (hu.mono ht.le)
    (OrdGe.of_eq rfl)).2.exact_false hn rfl

theorem impossible_half (hu : OrdGe o U (1/2)) (hv : OrdGe o V (1/2)) : False := by
  have h₁ := p.ric _ _ le_rfl le_rfl hu hv
  have h₂ := (p.quad _ le_rfl hu hv).sub p.order (Higher.of_ge (p.cubic hu) (by norm_num))
  have h₃ := p.half hu hv
  norm_num only [show (1/2:ℚ) + 1/2 = 1 by norm_num] at h₁ h₂
  have hx : Higher o (((31 : ℚ) : K)*(U*V)) 1 := by
    have hh := (p.scale h₃ (p.num 2)).sub p.order (p.scale h₁ (p.num 10))
    convert hh using 1
    push_cast
    ring
  have h₄ := p.rat_cancel (by norm_num : (31 : ℚ) ≠ 0) hx
  have h₅ : Higher o (U^2 + 2*N*H) 1 := by
    have hh := h₁.add p.order (p.scale h₄ (p.rat (1/2)))
    convert hh using 1
    push_cast
    ring
  have h₆ : Higher o (N*H - 5*V^2) 1 := by
    have hh := (h₂.sub p.order h₅).sub p.order (p.scale h₄ (p.num 5))
    convert hh using 1
    push_cast
    ring
  have hf : ¬ Higher o (N*H) 1 := fun h => h.exact_false (mul_ne_zero p.nne p.hne)
    (by rw [p.order.mul _ _ p.nne p.hne, p.on, p.oh, zero_add])
  rw [show (1 : ℚ) = 1/2 + 1/2 by norm_num] at h₄
  rcases Higher.product p.order h₄ with h | h
  · have hh := h.mul_ge p.order hu
    rw [show (1/2 : ℚ)+1/2 = 1 by norm_num, ← sq] at hh
    have hn := h₅.sub p.order hh
    rw [add_sub_cancel_left, mul_assoc] at hn
    exact hf (p.rat_cancel (q := 2) (by norm_num) (by simpa using hn))
  · have hh := h.mul_ge p.order hv
    rw [show (1/2 : ℚ)+1/2 = 1 by norm_num, ← sq] at hh
    have hn : Higher o (5*V^2) 1 := p.scale hh (p.num 5)
    exact hf (by simpa only [sub_add_cancel] using h₆.add p.order hn)

theorem signed {i : K} (hi : i ^ 2 = -1) :
    ∃ j, (j = i ∨ j = -i) ∧ Higher o (U-j) 0 ∧ Higher o (V-j) 0 := by
  have hd := p.diagonal
  have he := p.center p.bounded.1 p.bounded.2 hd
  have h₀ : ¬Higher o U 0 := by
    intro h
    have hv : Higher o V 0 := by simpa using (h.sub p.order hd)
    exact (p.half_bounds h hv).elim p.impossible_half
  have hh : Higher o (U^2+1) 0 := by
    have hn : ¬Higher o (U^2) 0 := fun h => h₀ (p.square_high (by simpa using h))
    exact (Higher.product (t := 0) (v := 0) p.order (by simpa using he)).resolve_left hn
  rw [show U^2 + 1 = (U-i)*(U- -i) by rw [sub_neg_eq_add, mul_comm, ← sq_sub_sq, hi]; ring] at hh
  have h₁ : ∃ j, (j = i ∨ j = -i) ∧ Higher o (U-j) 0 := by
    rcases Higher.product (t := 0) (v := 0) p.order
        (show Higher o ((U-i)*(U- -i)) (0+0) by simpa using hh) with h | h
    · exact ⟨i, Or.inl rfl, h⟩
    · exact ⟨-i, Or.inr rfl, h⟩
  obtain ⟨j, hj, h⟩ := h₁
  refine ⟨j, hj, h, ?_⟩
  rw [show V-j = U-j-(U-V) by ring]
  exact h.sub p.order hd

end QS.ActiveClock.Torsion.Plane
