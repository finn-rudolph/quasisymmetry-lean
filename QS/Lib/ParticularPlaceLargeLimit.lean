module

public import QS.Lib.ParticularPlaceLargeChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {t : F} {r : PressureProfiles} {u : ℕ → ℂ} {a : ℚ}

open Face Rows Cert

/-- Natural normalization at a pole of the tilt. All derivatives
are measured against L = Dk/k. -/
structure High (h : Curve F k) (v : Valuation F ℤᵐ⁰) (x p t : F) (a : ℚ) : Prop where
  scale : Scale h v t
  pole : 1 < v x
  rel : a = ord v x / ord v k
  same : v (p - x) = v x
  tilt : HasLimit v (t * x) a
  rate : HasLimit v (t * p) ((a : ℂ) + 1)
  height : HasLimit v (t * k⁻¹ ^ 2) 0
  log : HasLimit v (t * (h.diff t / t)) (-(a : ℂ))
  vel : HasLimit v (t * (h.diff k / k)) 1

theorem high_limit (m : Motion h (r.n : ℂ) x p Y) (hi : u 2 = r.n)
    (hq : QIdentity h r x p Y) (hq' : eval (jet h x p Y u) rowQ = 0)
    (hc : CIdentity h u x p Y) (hg : p ^ 2 + Y ^ 2 ≠ 0)
    (hv : IsPlace v) (hk : v k < 1 ∨ 1 < v k)
    (hx : 1 < v x) (hh : v (k⁻¹ ^ 2) < v x)
    (ha : a < -2 ∨ 0 < a) (hr : a = ord v x / ord v k) :
    High h v x p (p - x)⁻¹ a := by
  have hk' : ord v k ≠ 0 := fun he => hk.elim
    (fun h₀ => ((ord_pos m.nk).mpr h₀).ne he.symm) (fun h₁ => ord_ne_of_pole h₁ he)
  have hl := large_speed_bound m hq hg hv hk' hx hh
  have nx := pole_ne hx
  have hx' := limit_inv_mul v nx
  have hh' : HasLimit v (x⁻¹ * k⁻¹ ^ 2) 0 := limit_zero.mpr (by
    rw [← div_eq_inv_mul, map_div₀, div_lt_one₀ (zero_lt_one.trans hx)]; exact hh)
  have hv' : v (x⁻¹ * (h.diff k / k)) ≤ 1 := by
    rw [m.log_k, ← div_eq_inv_mul, map_div₀, div_le_one₀ (zero_lt_one.trans hx)]
    exact hl
  obtain ⟨V, hV⟩ := h.residue hv hv'
  have l := h.scale hv (inv_ne_zero nx) (limit_zero.mp (limit_inv_pole hx)) m.nk hk' hv'
  have ht := h.log_inv nx (l.log m.nk hk' hV nx)
  have hd := large_log l m.nk hV ht
  have hy := l.riccati m ht hx' hh'
  rw [m.log_k] at hV
  have hp := hx'.add hV
  rw [← mul_add, add_sub_cancel] at hp
  have he := large_compare hq' hc m.nk hx' l hk (limit_zero.mp hh') rfl ht hd hp hy ha
    (by rw [hr, Rat.cast_div, mul_comm]) (by rw [hi]; field_simp [m.nn]; ring)
  have hv₁ : V ≠ 0 := by rintro rfl; simp at he
  have hs := hV.unit hv hv₁
  rw [← div_eq_inv_mul, map_div₀, div_eq_one_iff_eq (ne_of_gt (zero_lt_one.trans hx))] at hs
  have hL := hx.trans_eq hs.symm
  have nL := pole_ne hL
  have h1 : HasLimit v ((p - x)⁻¹ * x) a := by
    have h2 := hV.inv hv hv₁
    rw [mul_inv, inv_inv, mul_comm] at h2
    have h3 : V⁻¹ = (a : ℂ) := by
      rw [hr, Rat.cast_div]
      exact ((mul_eq_one_iff_eq_inv₀ hv₁).mp ((mul_comm _ _).trans he)).symm
    rwa [h3] at h2
  have h2 := h1.add (limit_inv_mul v nL)
  rw [← mul_add, add_sub_cancel] at h2
  have h3 : HasLimit v ((p - x)⁻¹ * (h.diff k / k)) 1 := by
    rw [m.log_k]; exact limit_inv_mul v nL
  have l' := h.scale hv (inv_ne_zero nL) (limit_zero.mp (limit_inv_pole hL)) m.nk hk' (h3.reg hv)
  refine ⟨l', hx, hr, hs, h1, h2, limit_zero.mpr ?_, ?_, h3⟩
  · rw [← div_eq_inv_mul, map_div₀, div_lt_one₀ (zero_lt_one.trans hL), hs]; exact hh
  have hd' := h.log_inv nL (l'.log m.nk hk' h3 nL)
  rw [one_mul, show ord v (p - x) = ord v x by unfold ord; rw [hs]] at hd'
  rwa [hr, Rat.cast_div]

end QS.PressurePlace
