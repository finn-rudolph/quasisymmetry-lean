module

public import QS.Lib.ParticularPlaceEdges

/-! Assembly over finite, nonzero curvature. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {r : PressureProfiles}

namespace FiniteTests

variable (e : FiniteTests h r v x p Y) (m : Motion h (r.n : ℂ) x p Y)
    (hq : Rows.QIdentity h r x p Y) (hv : IsPlace v) (hk : v k = 1)
    (hgn : p ^ 2 + Y ^ 2 ≠ 0)

include e

theorem bounded_tilt (hv : IsPlace v) (hx : v x ≤ 1) (hg : v (p ^ 2 + Y ^ 2) ≤ 1) :
    v p ≤ 1 ∧ v Y ≤ 1 := by
  have hp : v p ≤ 1 := by
    by_contra! hp
    obtain ⟨j, hj, hy⟩ := h.signed_residue hv (limit_zero.mp (limit_inv_pole hp))
      (limit_inv_mul v (pole_ne hp)) hg
    exact e.polar hx hp j hj hy hg
  exact ⟨hp, reg_of_sq (by simpa using v.map_sub_le hg (reg_pow hp 2))⟩

include m hq hv hk hgn

theorem unbounded_tilt (hx : 1 < v x) (l : Scale h v x⁻¹) : False := by
  have hp := l.same_rate m hk (limit_inv_mul v (pole_ne hx))
  obtain ⟨μ, hd⟩ := h.residue hv (l.log_reg x)
  have hμ : μ = 1 := by
    by_contra hne
    exact no_quadratic (hq.finite_quadratic m l hk hx hd hne) (e.quadratic l hx hp μ hd hne)
  subst μ
  have hg : v (p ^ 2 + Y ^ 2) ≤ 1 := by
    by_contra! hg
    exact e.not_resonant l hk m.nn hx hp hd (hq.finite_resonance m l hk hx hg hd)
  obtain ⟨j, hj, hy⟩ := h.signed_residue hv l.small hp hg
  obtain ⟨g, hg'⟩ := h.residue hv hg
  obtain ⟨K, hk'⟩ := h.residue hv (unit_square hk).le
  have hn : K ≠ 0 := by
    rintro rfl
    exact (limit_zero.mp hk').ne (unit_square hk)
  obtain ⟨hc, hm, hN⟩ := e.signed l hx hp hd j K g hj hy hk' hg'
  exact finite_signed_inconsistent hn (hq.finite_signed m l hk hx hg' hk' hgn hd hy) hc hm hN

theorem finish : v x ≤ 1 ∧ v p ≤ 1 ∧ v Y ≤ 1 := by
  obtain ⟨u, hu, hu0, _⟩ := h.center hv hk
  by_cases h1 : 1 < v (h.diff u / u) ∧ v x < v (h.diff u / u)
  · have hg := hq.dominant_norm m hv hk hu hu0 h1.1 h1.2
    have hx := m.dominant_tilt hv hk hu hu0 h1.1 h1.2 hg
    exact ⟨hx, e.bounded_tilt hv hx hg⟩
  by_cases hx : v x ≤ 1
  · have hl : v (h.diff u / u) ≤ 1 := le_of_not_gt fun hh => h1 ⟨hh, hx.trans_lt hh⟩
    exact ⟨hx, m.stationary hv hk hu hu0 hx hl⟩
  have hx' := lt_of_not_ge hx
  have hl : v (h.diff u / u) ≤ v x := le_of_not_gt fun hh => h1 ⟨hx'.trans hh, hh⟩
  have hl' : v (x⁻¹ * (h.diff u / u)) ≤ 1 := by
    rw [← div_eq_inv_mul, map_div₀, div_le_one₀ (zero_lt_one.trans hx')]
    exact hl
  have l := h.scale hv (inv_ne_zero (pole_ne hx')) (limit_zero.mp (limit_inv_pole hx')) hu
    ((ord_pos hu).mpr hu0).ne' hl'
  exact (e.unbounded_tilt m hq hv hk hgn hx' l).elim

end FiniteTests

end QS.PressurePlace
