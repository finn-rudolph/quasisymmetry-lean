module

public import QS.Lib.ParticularPlaceResonance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The signed residue at a finite tilt pole. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {t : F} {r : PressureProfiles} {g K : ℂ}

theorem Curve.signed_residue (h : Curve F k) (hv : IsPlace v) (ht : v t < 1)
    (hp : HasLimit v (t * p) 1) (hg : v (p ^ 2 + Y ^ 2) ≤ 1) :
    ∃ j : ℂ, j ^ 2 = -1 ∧ HasLimit v (t * Y) (-j) := by
  obtain ⟨y, hy⟩ := h.residue hv (scaled_spin_reg ht.le (hp.reg hv) hg)
  have hs : v ((t * p) ^ 2 + (t * Y) ^ 2) < 1 := by
    rw [mul_pow, mul_pow, ← mul_add, mul_comm]
    exact mul_small hg (sq_zero ht)
  have he := ((hp.pow hv 2).add (hy.pow hv 2)).unique (limit_zero.mpr hs) hv
  rw [one_pow] at he
  exact ⟨-y, by rw [neg_sq]; exact eq_neg_of_add_eq_zero_right he, by rwa [neg_neg]⟩

theorem Rows.QIdentity.finite_signed (hq : Rows.QIdentity h r x p Y)
    (m : Motion h (r.n : ℂ) x p Y) (l : Scale h v x⁻¹) (hk : v k = 1)
    (hx : 1 < v x) (hg : HasLimit v (p ^ 2 + Y ^ 2) g) (hk' : HasLimit v (k ^ 2) K)
    (hgn : p ^ 2 + Y ^ 2 ≠ 0)
    (hd : HasLimit v (x⁻¹ * (h.diff x / x)) 1) (hy : HasLimit v (x⁻¹ * Y) (-J)) :
    -4 * g + 4 * ((r.I₂ : ℂ) ^ 2 - 3 * J * (r.b 1 1 : ℂ)) + (dCoef r - 4) * K = 0 := by
  have hu := limit_inv_mul v (pole_ne hx)
  have ht := h.log_inv (pole_ne hx) hd
  have hh := l.inv_k hk
  have hb : HasLimit v (x⁻¹ * (h.diff 1 / 1)) 0 := by
    have h1 : h.diff 1 = 0 := by simpa using h.diff_const 1
    simp [h1, HasLimit]
  have hc : HasLimit v (1 * (p ^ 2 + Y ^ 2)) g := by rwa [one_mul]
  have ha : HasLimit v (x⁻¹ * 1 * Y) (-J) := by rwa [mul_one]
  have hr : HasLimit v (k ^ 2 * 1) K := by rwa [mul_one]
  obtain ⟨u, he⟩ := l.det_limit hgn (hc.reg l.place)
  have e := hq.balance l one_ne_zero ht hb (limit_one v) hu (l.same_rate m hk hu) hh
    (l.riccati m ht hu hh) ha hr hc he
  unfold Rows.weighted at e
  linear_combination e

theorem no_quadratic {μ : ℂ} (hq : 40 * μ ^ 2 - 23 * μ + 1 = 0)
    (hc : 80 * μ ^ 2 - 77 * μ + 2 = 0) : False := by
  have he : μ = 0 := by
    linear_combination (2 * hq - hc) / 31
  rw [he] at hq
  norm_num at hq

end QS.PressurePlace
