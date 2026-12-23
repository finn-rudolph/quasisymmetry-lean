module

public import QS.Lib.ParticularConicBounds
public import QS.Lib.MomentFieldDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Two scalar identities coming from Riccati. No coefficient of a higher row
is used after the place bounds. -/

@[expose] public section

namespace QS.ParticularConic

open MomentField

variable {E : Type*} [Field E]

def remainder (k x p Y n : E) : E := 4 * n * x * Y - 4 * p * n ^ 2 / k ^ 2

def shift (k x n : E) : E := energy k x n / 2 - n ^ 2 / k ^ 2

variable [CharZero E] {k x p Y n : E}

theorem energy_scale (hk : k ≠ 0) :
    shift k x n ^ 2 + (n * x) ^ 2 = (energy k x n / 2) ^ 2 - n ^ 4 := by
  unfold shift energy
  field_simp
  ring

theorem orthogonal (h : 2 * p * energy k x n + remainder k x p Y n = 0) :
    p * shift k x n + n * x * Y = 0 := by
  unfold remainder at h
  unfold shift
  linear_combination h / 4

omit [CharZero E] in
theorem shift_eq {b : E} (hx : x ≠ 0) (h : p * shift k x n + n * x * Y = 0)
    (hp : p = b * x) : n * Y = -b * shift k x n := by
  rw [hp] at h
  apply mul_left_cancel₀ hx
  linear_combination h

variable [Algebra ℝ E] {δ : E → E}

omit [CharZero E] in
theorem energy_rate (hd : IsRealDeriv δ) (hk : k ≠ 0) (hn : δ n = 0)
    (rk : δ k = (p - x) * k)
    (rx : δ x = x ^ 2 + n ^ 2 * (1 - ((k ^ 2) ^ 2)⁻¹) + 2 * n * Y / k ^ 2) :
    δ (energy k x n) = 2 * p * energy k x n + remainder k x p Y n := by
  unfold energy remainder
  rw [hd.add, hd.mul, hd.add, hd.div (pow_ne_zero _ hk), hd.sq, hd.sq, hd.sq, hn, rk, rx]
  field_simp
  ring

private theorem deriv_sq_zero (hd : IsRealDeriv δ) {r : E}
    (hr : δ (r ^ 2) = 0) : δ r = 0 := by
  by_cases hz : r = 0
  · rw [hz, hd.zero]
  rw [hd.sq] at hr
  exact (mul_eq_zero.mp hr).resolve_left (mul_ne_zero two_ne_zero hz)

/-- Orthogonality makes the norm proportional to (p/x)². Reality only
enters in the zero-norm case. -/
theorem ratio_const (hd : IsRealDeriv δ) (hk : k ≠ 0) (hx : x ≠ 0) (hn : n ≠ 0)
    (hdn : δ n = 0) (hG : δ (p ^ 2 + Y ^ 2) = 0) (hH : δ (energy k x n) = 0)
    (hr : p ^ 2 + Y ^ 2 = 0 → p = 0)
    (h : p * shift k x n + n * x * Y = 0) : δ (p / x) = 0 := by
  have hy := shift_eq hx h (show p = p / x * x by rw [div_mul_cancel₀ _ hx])
  let C := (energy k x n / 2) ^ 2 - n ^ 4
  have he : (p / x) ^ 2 * C = n ^ 2 * (p ^ 2 + Y ^ 2) := by
    unfold C
    rw [← energy_scale hk, mul_add, ← neg_sq (p / x),
      ← mul_pow, ← hy]
    field_simp
    ring
  by_cases hz : C = 0
  · rw [hz, mul_zero] at he
    have hp := hr ((mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hn))
    rw [hp, zero_div, hd.zero]
  have hC : δ C = 0 := by
    unfold C
    rw [hd.sub, hd.sq, hd.div_ofNat, hH, show (4 : ℕ) = 3 + 1 by rfl, hd.pow, hdn]
    ring
  have hh := congrArg δ he
  rw [hd.mul, hC, hd.mul (n ^ 2), hd.sq n, hdn, hG] at hh
  apply deriv_sq_zero hd
  apply mul_right_cancel₀ hz
  linear_combination hh

end QS.ParticularConic
