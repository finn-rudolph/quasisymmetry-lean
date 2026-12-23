module

public import QS.Lib.ParticularPlaceApply
public import QS.Lib.ParticularPlaceChart
public import QS.Lib.ParticularPlaceFiniteSign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}

open Face Rows

def CIdentity (h : Curve F k) (c : ℕ → ℂ) (x p Y : F) : Prop :=
  Cert.eval (jet h x p Y c) rowC = 0

variable {c : ℕ → ℂ} {K μ T : ℂ}

theorem residue_unit {f : F} (h : Curve F k) (hv : IsPlace v) (hk : v f = 1) :
    ∃ z : ℂ, HasLimit v f z ∧ z ≠ 0 := by
  obtain ⟨z, hz⟩ := h.residue hv hk.le
  refine ⟨z, hz, ?_⟩
  rintro rfl
  exact (limit_zero.mp hz).ne hk

theorem Scale.finite_chart {y : ℤ} {b : ℂ}
    (l : Scale h v x⁻¹) (hx : 1 < v x)
    (hk : HasLimit v k K) (hk' : K ≠ 0)
    (hp : HasLimit v (x⁻¹ * p) 1) (hy : HasLimit v ((x⁻¹) ^ y * Y) T)
    (hd : HasLimit v (x⁻¹ * (h.diff x / x)) μ)
    (hb : HasLimit v (x⁻¹ * (h.diff (x⁻¹ ^ y) / x⁻¹ ^ y)) (-b)) :
    Chart v x⁻¹ x⁻¹ (weight 0 1 y) flat (jet h x p Y c) (amplitudes c K 1 1 T μ b) := by
  rw [flat_eq]
  apply chart c l.ne l.ne l.small l.small <;> try simp only [zpow_zero, zpow_one, mul_one, one_mul]
  · exact l
  · exact h.log_inv (pole_ne hx) hd
  · exact hb
  · exact hk
  · exact hk'
  · exact limit_inv_mul v (pole_ne hx)
  · exact hp
  · exact hy

theorem CIdentity.quadratic (hc : CIdentity h c x p Y) (m : Motion h (c 2) x p Y)
    (l : Scale h v x⁻¹) (hk : v k = 1) (hx : 1 < v x)
    (hp : HasLimit v (x⁻¹ * p) 1) (hd : HasLimit v (x⁻¹ * (h.diff x / x)) μ)
    (hne : μ ≠ 1) : 80 * μ ^ 2 - 77 * μ + 2 = 0 := by
  obtain ⟨K, hk0, hK⟩ := residue_unit h l.place hk
  have ht := h.log_inv (pole_ne hx) hd
  have hhy := (l.quadratic_spin m hk hx hd hne).1
  obtain ⟨T, hy, hT⟩ := residue_unit h l.place hhy
  have hb := Scale.log_mul l.ne l.ne ht ht
  rw [← sq, show -μ + -μ = -(2 * μ) by ring] at hb
  have hu := l.finite_chart (c := c) (y := 2) (T := T) (b := 2 * μ) hx hk0 hK hp
    (by simpa using hy) hd (by simpa using hb)
  have he := hu.vanish c_bound_quad hc
  rw [quad_value] at he
  have e := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hT)
  have hy' := (hy.mul ((hk0.inv l.place hK).pow l.place 2) l.place)
  rw [mul_right_comm] at hy'
  have ee := hy'.unique (l.riccati m ht (limit_inv_mul v (pole_ne hx)) (l.inv_k hk)) l.place
  simp only [neg_neg, mul_one, one_pow, sub_self, mul_zero, sub_zero] at ee
  have ee' := (eq_div_iff (mul_ne_zero two_ne_zero m.nn)).mp ee
  linear_combination (e + 132 * ee') / 12

end QS.PressurePlace
