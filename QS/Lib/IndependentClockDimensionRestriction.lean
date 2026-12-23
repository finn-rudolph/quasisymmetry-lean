module

public import QS.Lib.IndependentClockDimensionDynamics
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! On the free conic the two leading equations force either Γ = 0
or 4U+2K = 0, and in both cases P = 0. -/

public section

namespace QS.IndependentClock.Conic

open ActiveClock ActiveClock.Polar MomentField IntermediateField

variable {K : Type*} [Field K] [Algebra ℝ K] {E R : IntermediateField ℝ K}
  {x : ℕ → K} {D : Derivation ℤ K K} {a c w b e : K} {P Q J : K → K}

private theorem no_linear_rotation {L B C F p y : K}
    (h : IsDerivOn R P) (hp : p ∈ R) (hy : y ∈ R) (hw : w ∈ R) (hb : b ∈ R)
    (hL : L ∈ R) (hB : B ∈ R) (hC : C ∈ R) (hF : F ∈ R)
    (h₁ : P p = -w*y) (h₂ : P y = w*p) (h₃ : P w = 0) (h₄ : P (P b) = 0)
    (hl : P L = 0) (hd : P B = 0) (hc : P C = 0) (hf : P F = 0)
    (he : F*b = L*p+B*y+C) (hn : w ≠ 0) : L*p+B*y = 0 := by
  have hu := congrArg P he
  rw [h.mul _ hF _ hb, h.add _ (add_mem (mul_mem hL hp) (mul_mem hB hy)) _ hC,
    h.add _ (mul_mem hL hp) _ (mul_mem hB hy), h.mul _ hL _ hp, h.mul _ hB _ hy,
    h₁, h₂, hl, hd, hc, hf, zero_mul, zero_add, zero_mul, zero_add, zero_mul, zero_add,
    add_zero] at hu
  have hv := congrArg P hu
  rw [h.mul _ hF _ (h.mem _ hb),
    h.add _ (mul_mem hL (mul_mem (neg_mem hw) hy)) _ (mul_mem hB (mul_mem hw hp)),
    h.mul _ hL _ (mul_mem (neg_mem hw) hy), h.mul _ hB _ (mul_mem hw hp),
    h.mul _ (neg_mem hw) _ hy, h.mul _ hw _ hp, h.neg hw, h₁, h₂, h₃, h₄, hl, hd, hf] at hv
  apply (mul_eq_zero.mp (show w^2*(L*p+B*y) = 0 by linear_combination hv)).resolve_left
    (pow_ne_zero _ hn)

namespace Setup

variable (h : Setup E R x D) (r : Rates E R x a c w b e) (s : Layers R (x 4) D P Q J)
  {u v j l t : K}
include h r s

theorem slope_zero [CharZero K] (hu : u ∈ E) (hv : v ∈ E)
    (he : den x u*w = gamma x u v) (hw : w ≠ 0) : slope x u = 0 := by
  by_contra hn
  have hm : IsAlgebraic E (den x u) := by
    rw [← mul_div_cancel_right₀ (den x u) hw, he, div_eq_mul_inv]
    exact (algebraic_of_mem (h.gamma_mem hu hv)).mul (h.w_algebraic r s).inv
  have hy := (hm.sub (algebraic_of_mem h.offset_mem)).mul (algebraic_of_mem (h.slope_mem hu)).inv
  rw [← div_eq_mul_inv, den, add_sub_cancel_right, mul_div_cancel_left₀ _ hn] at hy
  exact h.free.yfree hy

theorem b_base [CharZero K] (z : NormJets E x D u v j l t)
    (hw : w ≠ 0) (he : den x u*w = gamma x u v)
    (hb : den x u*b = lin x u v*x 5+12*x 26*x 12+cross x j l) :
    b ∈ E := by
  have hs := h.slope_zero r s z.um z.vm he hw
  rw [den, hs, zero_mul, zero_add] at he hb
  have hm : w ∈ E := by
    have ht := E.div_mem (h.gamma_mem z.um z.vm) h.offset_mem
    rwa [← he, mul_div_cancel_left₀ _ h.offset_ne] at ht
  have hp := (h.base_read s hm).1
  have hp' := (h.base_read s (h.base_read s hm).2).1
  have hl := h.free.le
  have ht := third s h.velocity
    (hl (E.sub_mem h.Ch_mem (E.mul_mem (ofNat_mem _ 4) r.am)))
    (hl (E.add_mem h.Cw_mem (E.mul_mem h.Ca_mem r.am))) r.wm hp hp' r.bm r.em r.angular
    (h.quadratic r s)
  have hL := h.lin_mem z.um z.vm
  have hC := h.cross_mem z.jm z.rm
  have hx := no_linear_rotation s.top h.free.pm h.free.ym r.wm r.bm
    (hl hL) (hl h.B_mem) (hl hC) (hl h.offset_mem) (h.p_read r s).1 (h.y_read r s).1 hp ht
    (h.base_read s hL).1 (h.base_read s h.B_mem).1 (h.base_read s hC).1
    (h.base_read s h.offset_mem).1 hb hw
  rw [hx, zero_add] at hb
  have hu := E.div_mem hC h.offset_mem
  rwa [← hb, mul_div_cancel_left₀ _ h.offset_ne] at hu

omit r s in
theorem restriction [CharZero K] (z : NormJets E x D u v j l t) :
    lin x u v = 0 ∧ (gamma x u v = 0 ∨ slope x u = 0) := by
  obtain ⟨a,c,w,b,e,r,he,hb⟩ := h.rates z
  obtain ⟨P,Q,J,s⟩ := h.split r
  have h₁ : IsAlgebraic E b := by
    by_cases hw : w = 0
    · exact h.b_algebraic r s hw
    exact algebraic_of_mem (h.b_base r s z hw he hb)
  refine ⟨h.free.p_coeff (h.lin_mem z.um z.vm) h.B_mem (h.cross_mem z.jm z.rm)
    (h.slope_mem z.um) h.offset_mem h₁ hb, ?_⟩
  by_cases hw : w = 0
  · left
    rw [← he, hw, mul_zero]
  exact Or.inr (h.slope_zero r s z.um z.vm he hw)

end Setup
end QS.IndependentClock.Conic
