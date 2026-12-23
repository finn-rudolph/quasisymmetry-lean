module

public import QS.Lib.ParticularPlaceNLimit
public import QS.Lib.ParticularPlaceRaw
public import QS.Lib.ParticularPlaceInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Bounded speed does not require a small scale factor for D.
Track arbitrary growth of the spin by a separate denominator. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {u : ℕ → ℂ} {A B T : ℂ} {g : F}

open Face Rows

theorem Motion.jet_regular (m : Motion h n x p Y)
    (hv : IsPlace v) (hk : 1 < v k) (hl : v (p - x) ≤ 1)
    (hg : g ≠ 0) (hd : HasLimit v (h.diff g / g) B)
    (hy : HasLimit v (Y / g) T) (i : ℕ) :
    HasLimit v (h.diff^[i] Y / g) (rise 0 B T i) := by
  induction i with
  | zero => exact hy
  | succ i ih =>
    have he := limit_zero.mpr (m.small_deriv hv hk hl (ih.reg hv))
    have h1 := h.diff_mul g (h.diff^[i] Y / g)
    rw [mul_div_cancel₀ _ hg] at h1
    have zz := (hd.mul ih hv).add he
    rw [Function.iterate_succ_apply', rise, mul_zero, zero_add, h1, add_div, mul_div_cancel_left₀ _ hg]
    rwa [div_mul_eq_mul_div, add_zero] at zz

theorem Motion.log_factor (m : Motion h n x p Y)
    (hv : IsPlace v) (hk : 1 < v k) (hl : HasLimit v (p - x) A)
    (hg : g ≠ 0) :
    HasLimit v (h.diff g / g) (A * (ord v g / (ord v k : ℂ))) := by
  obtain ⟨hd, he⟩ := h.euler hv m.nk (ord_ne_of_pole hk) hg
  rw [m.log_k] at he
  have h1 := hl.mul he hv
  rw [mul_div_cancel₀ _ (by rw [← m.log_k]; exact div_ne_zero hd m.nk)] at h1
  exact h1

theorem Motion.spin_chart (m : Motion h n x p Y) (u : ℕ → ℂ)
    (hv : IsPlace v) (hk : 1 < v k) (hl : v (p - x) ≤ 1)
    {X P : ℂ} (hx : HasLimit v x X) (hp : HasLimit v p P)
    {s : F} {y z : ℤ} (hs : s ≠ 0) (hs' : v s < 1) (hg : g ≠ 0)
    (he : k⁻¹ ^ y * s ^ z = g⁻¹) (hd : HasLimit v (h.diff g / g) B)
    (hy : HasLimit v (Y / g) T) :
    Chart v k⁻¹ s (weight 1 0 y) (weight 0 0 z) (jet h x p Y u)
      (amplitudes u 1 X P T 0 B) := by
  have ht := limit_zero.mp (limit_inv_pole hk)
  refine ⟨hv, inv_ne_zero m.nk, hs, ht, hs', fun i => ?_⟩
  have hP := m.jet_small hv hk hl (hp.reg hv)
  have hT (j : ℕ) : HasLimit v (k⁻¹ ^ y * (s ^ z * h.diff^[j] Y)) (rise 0 B T j) := by
    rw [← mul_assoc, he, mul_comm, ← div_eq_mul_inv]
    exact m.jet_regular hv hk hl hg hd hy j
  match i with
  | 0 => simpa [cap, weight, jet, amplitudes] using limit_inv_mul v m.nk
  | 1 => simpa [cap, weight, jet, amplitudes] using limit_mul_inv v m.nk
  | 2 | 3 => simp [cap, weight, jet, amplitudes, HasLimit]
  | 4 => simpa [cap, weight, jet, amplitudes] using hx
  | 5 => simpa [cap, weight, jet, amplitudes] using hp
  | 6 => simpa [cap, weight, jet, amplitudes, rise] using hP 0
  | 7 => simpa [cap, weight, jet, amplitudes, rise] using hP 1
  | 8 => simpa [cap, weight, jet, amplitudes, rise] using hP 2
  | 9 => simpa [cap, weight, jet, amplitudes, rise] using hP 3
  | 10 => simpa [cap, weight, jet, amplitudes, rise] using hP 4
  | 11 => simpa [cap, weight, jet, amplitudes, rise] using hP 5
  | 12 => simpa [cap, weight, jet, amplitudes, rise] using hT 0
  | 13 => simpa [cap, weight, jet, amplitudes, Function.iterate_succ_apply'] using hT 1
  | 14 => simpa [cap, weight, jet, amplitudes, Function.iterate_succ_apply'] using hT 2
  | 15 => simpa [cap, weight, jet, amplitudes, Function.iterate_succ_apply'] using hT 3
  | 16 => simpa [cap, weight, jet, amplitudes, Function.iterate_succ_apply'] using hT 4
  | 17 => simpa [cap, weight, jet, amplitudes, Function.iterate_succ_apply'] using hT 5
  | 18 => simpa [cap, weight, jet, amplitudes, Function.iterate_succ_apply'] using hT 6
  | 19 | 20 | 21 | 22 | 23 | 24 => simp [cap, jet, amplitudes, HasLimit]
  | i + 25 =>
    have hi : ¬i + 25 < 19 := by omega
    simp only [cap, hi, ↓reduceIte, zpow_zero, one_mul]
    exact limit_const v (u (i + 25))

end QS.PressurePlace
