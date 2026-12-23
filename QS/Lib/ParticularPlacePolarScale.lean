module

public import QS.Lib.ParticularPlaceCTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local parameters for the finite polar test. The scale r u
has arclength logarithmic residues determined by orders in u. -/

@[expose] public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {u w r : F} {K : ℂ}

structure PolarScale (h : Curve F k) (v : Valuation F ℤᵐ⁰)
    (r u : F) (K : ℂ) (a : ℚ) : Prop where
  scale : Scale h v (r * u)
  nr : r ≠ 0
  nu : u ≠ 0
  sr : v r < 1
  su : v u < 1
  nk : K ≠ 0
  base : HasLimit v k K
  pos : 0 < a
  lu : HasLimit v (r * u * (h.diff u / u)) K
  lr : HasLimit v (r * u * (h.diff r / r)) (-(-(a : ℂ) * K))
  lt : HasLimit v (r * u * (h.diff (r * u) / (r * u))) (-(-((a : ℂ) + 1) * K))

theorem Motion.polar (m : Motion h n x p Y) (hv : IsPlace v)
    (hk : v k = 1) (hx : v x ≤ 1) (hp : 1 < v p) :
    ∃ u : F, ∃ K : ℂ, ∃ a : ℚ, PolarScale h v p⁻¹ u K a := by
  obtain ⟨K, hK, hn⟩ := residue_unit h hv hk
  obtain ⟨u, hu, hu0, he⟩ := h.center hv hk
  have hr := inv_ne_zero (pole_ne hp)
  have hr' := limit_zero.mp (limit_inv_pole hp)
  have hl : HasLimit v (p⁻¹ * u * (h.diff u / u)) K := by
    rw [he, m.speed, mul_assoc, mul_div_cancel₀ _ hu, mul_left_comm, mul_sub,
      inv_mul_cancel₀ (pole_ne hp)]
    have hs := mul_small hx hr'
    rw [mul_comm] at hs
    simpa using hK.mul ((limit_one v).sub (limit_zero.mpr hs)) hv
  have ho := (ord_pos hu).mpr hu0
  have l := h.scale hv (mul_ne_zero hr hu) (mul_small hr'.le hu0) hu ho.ne' (hl.reg hv)
  let a := ord v p⁻¹ / ord v u
  have ha : 0 < a := div_pos ((ord_pos hr).mpr hr') ho
  have hrl : HasLimit v (p⁻¹ * u * (h.diff p⁻¹ / p⁻¹)) (-(-(a : ℂ) * K)) := by
    have hh := l.log hu ho.ne' hl hr
    unfold a
    rw [Rat.cast_div, neg_mul, neg_neg, mul_comm _ K]
    exact hh
  refine ⟨u, K, a, l, hr, hu, hr', hu0, hn, hK, ha, hl, hrl, ?_⟩
  rw [show -(-((a : ℂ) + 1) * K) = -(-(a : ℂ) * K) + K by ring]
  exact Scale.log_mul hr hu hrl hl

theorem PolarScale.component {a : ℚ} (z : PolarScale h v r u K a) (hw : w ≠ 0) :
    HasLimit v (r * u * (h.diff (r⁻¹ * w⁻¹) / (r⁻¹ * w⁻¹)))
      (-(((a : ℂ) + ((ord v w / ord v u : ℚ) : ℂ)) * K)) := by
  have hw' := z.scale.log z.nu ((ord_pos z.nu).mpr z.su).ne' z.lu hw
  have he := Scale.log_mul (inv_ne_zero z.nr) (inv_ne_zero hw)
    (h.log_inv z.nr z.lr) (h.log_inv hw hw')
  rw [Rat.cast_div, show ∀ a b : ℂ, -((a + b) * K) = - -(-a * K) + -(K * b) from
    by intros; ring]
  exact he

end QS.PressurePlace
