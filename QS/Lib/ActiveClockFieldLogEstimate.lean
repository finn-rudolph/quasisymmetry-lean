module

public import QS.Lib.ActiveClockFieldLogSplit
public import QS.Lib.ActiveClockFieldDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Chain rule with a prescribed lower bound at a pole. The coefficient
derivative is allowed to be nonzero and the velocity V can have a pole. -/

@[expose] public section

namespace QS.ActiveClock.LogOrder

open MomentField MomentField.Puiseux IntermediateField

variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
  {k : IntermediateField ℝ K} {z a H V : K} {o : K → ℚ} {D : K → K}
  {t v : ℚ}

/-- The conclusion needed for weighted comparisons in the U,V plane. -/
def Estimate (o : K → ℚ) (D : K → K) (H V a : K) :=
  ∀ t v : ℚ, OrdGe o a t → OrdGe o V v → v < 1 →
    Higher o (H * D a + (t : K) * V * a) (t+v)

structure DifferentialPole (k : IntermediateField ℝ K) (z : K) (o : K → ℚ)
    (D : K → K) : Prop extends AtInfinity k z o where
  deriv : IsDerivative D
  coeff : IsDerivOn k D

namespace DifferentialPole

variable (p : DifferentialPole k z o D)
include p

omit [CharZero K] in
theorem rat_ge (t : ℚ) : OrdGe o (t : K) 0 := by
  rw [← map_ratCast (algebraMap ℝ K)]
  exact or_iff_not_imp_left.mpr fun hn => (p.base _ (k.algebraMap_mem _) hn).ge

theorem approx (ha : IsAlgebraic (Extension k z) a) (ht : OrdGe o a t) :
    ∃ b c : K, D a = b + D z / z * (c - (t : K)*a) ∧ OrdGe o b t ∧ Higher o c t := by
  by_cases hn : a = 0
  · refine ⟨0, 0, ?_, .zero _, .zero _ _⟩
    rw [hn, p.deriv.zero, mul_zero, sub_zero, mul_zero, add_zero]
  have hD : IsDerivInto (Extension (Extension k z) a) D :=
    ⟨fun x _ y _ => p.deriv.add x y, fun x _ y _ => p.deriv.mul x y, p.coeff.const⟩
  obtain ⟨b, c, he, hb, hc⟩ := p.split_derivative p.coeff ha hD hn
  rcases (ht.resolve_left hn).eq_or_lt with rfl | hl
  · exact ⟨b, c, he, hb, hc⟩
  refine ⟨b, c + a * ((t : K) - (o a : K)), ?_, hb.mono hl.le, ?_⟩
  · rw [he]; ring
  · apply (hc.mono hl.le).add p.order
    simpa only [add_zero] using! (Higher.of_ge (OrdGe.of_eq (a := a) rfl) hl).mul_ge p.order
      (p.order.ge_sub (p.rat_ge _) (p.rat_ge _))

theorem estimate (hh : H * z = 1) (hv : H ^ 2 * D z = V)
    (ha : IsAlgebraic (Extension k z) a) : Estimate o D H V a := by
  have hn := left_ne_zero_of_mul (hh ▸ (one_ne_zero : (1 : K) ≠ 0) : H * z ≠ 0)
  have hh' : o H = 1 := by
    have h₁ := p.order.mul _ _ hn p.ne
    rw [hh, p.order.one, p.pole] at h₁
    linarith
  have hf : H * (D z / z) = V := by
    rw [← hv, div_eq_mul_inv, ← eq_inv_of_mul_eq_one_left hh]
    ring
  intro t v ht h₁ h₂
  obtain ⟨b, c, he, hb, hc⟩ := p.approx ha ht
  have he' : H * D a + (t : K) * V * a = H * b + c * V := by
    rw [he, mul_add, ← mul_assoc H (D z / z), hf]
    ring
  rw [he']
  exact (Higher.of_ge (p.order.ge_mul (OrdGe.of_eq hh') hb) (by linarith)).add p.order
    (hc.mul_ge p.order h₁)

end DifferentialPole

end QS.ActiveClock.LogOrder
