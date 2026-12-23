module

public import QS.Lib.ClockCurveExclusionConic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Transfer of the bounded-spin conic to the phase.
The constant term at the given center determines the sign of the mean. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open LaurentSeries TaylorField Pressure ActiveClock
open scoped ComplexConjugate ContDiff

noncomputable section

variable (u : Curve)

def meanAt : ℝ := (u.d.k u.s ^ 2 * (1 + u.d.σ u.s ^ 2) + (u.d.k u.s ^ 2)⁻¹) / 2

theorem F_value : u.F.coeff 0 = (u.meanAt : ℂ) := by
  let f := fun l => (u.d.k l ^ 2 * (1 + u.d.σ l ^ 2) + (u.d.k l ^ 2)⁻¹) / 2
  have nh := u.hr.isOpen.mem_nhds u.hs
  have hk := u.hr.curvature.contDiffAt nh
  have hs := u.hr.tilt.contDiffAt nh
  have hn := pow_ne_zero 2 (u.hr.positive _ u.hs).ne'
  have h1 := (hk.pow 2).mul (contDiffAt_const (c := (1:ℝ)) |>.add (hs.pow 2))
  have h2 : ContDiffAt ℝ ∞ (fun l => (u.d.k l ^ 2)⁻¹) u.s := (hk.pow 2).inv hn
  have hx : u.x^2 / c u.n ^2 = taylorAt u.d.σ u.s ^2 := by
    have he : u.x = -c u.n * taylorAt u.d.σ u.s := x_eq _ _
    rw [he, mul_pow, show (-c u.n)^2 = c u.n^2 by ring, mul_div_cancel_left₀ _ (pow_ne_zero _ u.cn)]
  have hf : u.F = taylorAt f u.s := by
    unfold F f
    rw [hx, taylor_div (h1.add h2) (contDiffAt_const (c := (2:ℝ))) two_ne_zero,
      taylor_add h1 h2, taylor_mul (hk.pow 2) ((contDiffAt_const (c := (1:ℝ))).add (hs.pow 2)),
      taylor_add (contDiffAt_const (c := (1:ℝ))) (hs.pow 2), taylor_inv (hk.pow 2) hn,
      taylor_pow hk, taylor_pow hs, taylor_const, taylor_const, Complex.ofReal_one,
      Complex.ofReal_ofNat, map_one, map_ofNat]
    rfl
  rw [hf]
  exact taylor_coeff_zero f _

theorem mean_bound : 1 ≤ u.meanAt := by
  let t := u.d.k u.s ^ 2
  have ht : 0 < t := sq_pos_of_ne_zero (u.hr.positive _ u.hs).ne'
  change 1 ≤ (t * (1 + u.d.σ u.s ^ 2) + t⁻¹) / 2
  field_simp
  nlinarith [sq_nonneg (t-1), sq_nonneg (t * u.d.σ u.s)]

variable {u} {b : ℂ}

theorem Conic.mean (h : u.Conic b) : u.F = c u.meanAt := by
  have he := (derivative_eq_zero_iff u.F).mp h.static
  rwa [u.F_value] at he

theorem Conic.nonzero (h : u.Conic b) : u.V ≠ 0 := by
  intro hz
  have h1 := congrArg laurentConj hz
  rw [u.cV, map_zero] at h1
  rw [V] at hz
  have hx : u.A = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne ((map_ne_zero c).mpr Complex.I_ne_zero))
    linear_combination hz - h1
  exact div_ne_zero (mul_ne_zero u.nK h.strong) u.cn hx

theorem Conic.positive (h : u.Conic b) : 1 < u.meanAt := by
  apply lt_of_le_of_ne u.mean_bound
  intro he
  have hp := u.product
  rw [h.mean, ← he, Complex.ofReal_one, map_one, one_pow, sub_self] at hp
  exact mul_ne_zero h.nonzero ((map_ne_zero laurentConj).mpr h.nonzero) hp

theorem Conic.wave (h : u.Conic b) {m : ℕ} (hm : (m : ℂ) = 2*(1-b)) :
    ∃ U : ℂ, U ≠ 0 ∧ u.V = c U * u.z ^ m ∧ U * conj U = (u.meanAt : ℂ)^2 - 1 := by
  have hi : c Complex.I ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have he : derivative ℂ u.V = c (Complex.I * (m * u.n)) * u.V := by
    rw [V, map_add, map_sub, derivative_mul, derivative_C, h.static, h.rotation.1,
      h.rotation.2, hm]
    simp only [map_mul c, map_ofNat c, map_sub c, map_one c]
    linear_combination -2 * (1 - c b) * c u.n * u.A * hi
  obtain ⟨U, hu⟩ := eigen_multiple (pow_ne_zero m u.nz) (u.Dzpow m) he
  refine ⟨U, fun hn => h.nonzero (by rw [hu, hn, map_zero, zero_mul]), hu, c.injective ?_⟩
  have hp := u.product
  rw [hu, h.mean, map_mul laurentConj, conj_c, map_pow laurentConj, u.phase.star,
    mul_mul_mul_comm, ← mul_pow, mul_inv_cancel₀ u.nz, one_pow, mul_one] at hp
  rw [map_mul, map_sub, map_pow, map_one]
  exact hp

end

end QS.ClockCurve.Curve
