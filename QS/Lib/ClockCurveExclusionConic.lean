module

public import QS.Lib.ClockCurveExclusionDomain
public import QS.Lib.ParticularConicRates
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Bounded spin

Reuse the two scalar Riccati identities of ParticularConicRates. The
invariants become constant from regularity at all orders, and p/x
is fixed by its value at just one logarithmic pole.
-/

@[expose] public section

namespace QS.ClockCurve.Curve

open LaurentSeries TaylorField ActiveClock
open ParticularConic (constants energy remainder shift)

noncomputable section

variable (u : Curve)

/-- b=1−R in the notation of J. -/
structure Conic (u : Curve) (b : ℂ) : Prop where
  static : derivative ℂ u.F = 0
  strong : u.x ≠ 0
  speed : u.p = c b * u.x
  tilt : c u.n * u.Y = -c b * shift u.k u.x (c u.n)

theorem zero_G (h : u.G = 0) : u.p = 0 := by
  have hh := Gc_eq u.hr u.hs
  exact (zero_norm u.hr u.hs (hh.trans h)).1

theorem scaled_energy : energy u.k u.x (c u.n) = 2 * c u.n ^ 2 * u.F := by
  have hn := u.cn
  have hk := u.nk
  have h2 := two_ne
  unfold energy F K
  field_simp
  ring

theorem energy_D : derivative ℂ (energy u.k u.x (c u.n)) =
    2 * u.p * energy u.k u.x (c u.n) + remainder u.k u.x u.p u.Y (c u.n) := by
  refine ParticularConic.energy_rate constants.deriv u.nk (derivative_C _) ?_ ?_
  · rw [u.pn, add_sub_cancel_right, P, div_mul_cancel₀ _ u.nk]
  · rw [u.Dx, inv_pow]; rfl

theorem conic {b : ℂ} (hF : derivative ℂ u.F = 0) (hG : derivative ℂ u.G = 0)
    {v : Place} (hx : u.x ≠ 0) (hxv : v.o u.x = 0)
    (hp : v.small (u.p - c b * u.x)) : Conic u b := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hh : derivative ℂ (energy u.k u.x (c u.n)) = 0 := by
    rw [u.scaled_energy, derivative_mul, hF, ← map_pow, ← map_ofNat c 2,
      ← map_mul c, derivative_C, zero_mul, mul_zero, add_zero]
  have ho := ParticularConic.orthogonal (u.energy_D.symm.trans hh)
  have ht := ParticularConic.ratio_const constants.deriv u.nk hx u.cn (derivative_C _)
    hG hh u.zero_G ho
  obtain ⟨a, ha⟩ : ∃ a : ℂ, u.p / u.x = c a := ⟨_, (derivative_eq_zero_iff _).mp ht⟩
  have he : a = b := by
    apply sub_eq_zero.mp
    apply Place.small.const_zero (v := v)
    have hm := hp.mul (v.inv_mem hxv.le)
    rw [← div_eq_mul_inv, sub_div, mul_div_cancel_right₀ _ hx, ha, ← map_sub] at hm
    exact hm
  subst a
  have hp' := (div_eq_iff hx).mp ha
  exact ⟨hF, hx, hp', ParticularConic.shift_eq hx ho hp'⟩

/-- In formal series these are the differential equations of a sinusoid.
No division by the value of a speed or tilt at the real center is used. -/
theorem Conic.rotation {u : Curve} {b : ℂ} (h : Conic u b) :
    derivative ℂ u.K = -2 * (1 - c b) * c u.n * u.A ∧
    derivative ℂ u.A = 2 * (1 - c b) * c u.n * (u.K - u.F) := by
  have hn := u.cn
  have hk := u.nK
  have h2 := two_ne
  have hp : u.P = c b * u.x - u.x := by rw [← h.speed, u.pn, add_sub_cancel_right]
  have hy := h.tilt
  rw [ParticularConic.shift, u.scaled_energy, show u.k^2 = u.K from rfl] at hy
  have he : c u.n * u.Y = -c b * (c u.n^2 * u.F - c u.n^2 / u.K) := by
    rw [hy, mul_assoc 2, mul_div_cancel_left₀ _ h2]
  constructor
  · rw [u.DK, hp, A]
    field_simp
    ring
  · rw [A, div_eq_mul_inv, derivative_mul, derivative_inv hn, derivative_C, derivative_mul,
      u.DK, u.Dx, hp]
    have hs : 2*c u.n*u.Y = 2 * (-c b * (c u.n^2*u.F - c u.n^2/u.K)) := by
      rw [mul_assoc, he]
    rw [hs]
    have hF : u.F = (u.K * (1 + u.x ^ 2 / c u.n ^ 2) + u.K⁻¹) / 2 := rfl
    rw [hF]
    field_simp
    ring

end

end QS.ClockCurve.Curve
