module

public import QS.Lib.ParticularPlaceSpinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {u : ℕ → ℂ} {t r E : ℂ}

open Face Cert Rows

theorem Face.good_right {w u : ℕ → ℤ} {A B : ℤ} {P : CPoly} (hg : good w u A B P = true) :
    good u flat B 0 P = true := by
  apply good_left (w := u) (u := w) (B := A)
  simp only [good, List.all_eq_true, decide_eq_true_eq] at hg ⊢
  exact fun i hi => (hg i hi).symm

theorem Face.NIdentity.spinning_limit (hn : NIdentity h u x p Y)
    (l : Chart v k⁻¹ k⁻¹ (spinW 1) flat (jet h x p Y u) (spinning u J r t 1)) :
    eval (spinning u J r t 1) (top (spinW 1) flat 4 0 rowN) = 0 := by
  obtain ⟨e, R, _, hg, hz⟩ := hn
  exact l.vanish_lower (A := 3) (l.tail e) spinN_bound (good_right hg) hz

theorem Motion.spinning_chart (m : Motion h (u 2) x p Y) (hv : IsPlace v) (hk : 1 < v k)
    (hx : HasLimit v x (J * u 2)) (hl : HasLimit v (p - x) (J * u 2 * r))
    (hy : HasLimit v (Y / k) t) :
    Chart v k⁻¹ k⁻¹ (spinW 1) flat (jet h x p Y u) (spinning u J r t 1) := by
  have hp := hl.add hx
  rw [sub_add_cancel,
    show J * u 2 * r + J * u 2 = J * u 2 * (r + 1) by ring] at hp
  have hd : HasLimit v (h.diff k / k) (J * u 2 * r * 1) := by rwa [m.log_k, mul_one]
  rw [flat_eq]
  exact m.spin_chart u hv hk (hl.reg hv) hx hp (y := 1) (z := 0)
    (inv_ne_zero m.nk) (limit_zero.mp (limit_inv_pole hk)) m.nk (by simp) hd hy

theorem Motion.no_smaller (m : Motion h (u 2) x p Y) (hv : IsPlace v) (hk : 1 < v k)
    (hc : CIdentity h u x p Y) (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (hx : HasLimit v x (J * u 2)) (hl : HasLimit v (p - x) (J * u 2 * r))
    (hy : 1 < v Y) (hy' : HasLimit v (Y / k) 0)
    (hu : u 27 = u 25 + E + J * u 26) (hd : spinGap E r 0 = 0)
    (hp : spinPoly r (0 ^ 2) = 0) : False := by
  have hY := pole_ne hy
  have hk' := m.nk
  have hs := limit_zero.mp (limit_inv_pole hy)
  have hP := hl.add hx
  rw [sub_add_cancel, show J * u 2 * r + J * u 2 = J * u 2 * (r + 1) by ring] at hP
  have l := m.spin_chart u hv hk (hl.reg hv) hx hP (y := 0) (z := 1)
    (inv_ne_zero hY) hs hY (by simp) (m.log_factor hv hk hl hY)
    (T := 1) (by rw [div_self hY]; simpa using limit_const v 1)
  have hb : v (k⁻¹ ^ (1 : ℤ) / Y⁻¹) < 1 := by
    rw [zpow_one, div_inv_eq_mul, ← div_eq_inv_mul]
    exact limit_zero.mp hy'
  have h1 := (ord_neg hk').mpr hk
  have h2 := (ord_neg hY).mpr hy
  have hd' : ord v Y / ord v k < 1 := by
    rw [div_lt_iff_of_neg h1, one_mul, ord_lt hk' hY]
    have ht := limit_zero.mp hy'
    rwa [map_div₀, div_lt_one₀ (zero_lt_one.trans hk)] at ht
  apply spin_small_impossible hn hj hu hd hp _ (div_pos_of_neg_of_neg h2 h1) hd'
  simpa only [spinning, Rat.cast_div, fixedW, spinZ] using l.interval hb spinCO_bound hc

theorem Motion.spin_L (m : Motion h (u 2) x p Y)
    (hq : eval (jet h x p Y u) rowQ = 0) (hc : CIdentity h u x p Y)
    (hm : eval (jet h x p Y u) rowM = 0) (hn : NIdentity h u x p Y) (hi : u 2 * u 3 = 1)
    (hv : IsPlace v) (hk : 1 < v k)
    (hx : v x ≤ 1) (hl : v (p - x) ≤ 1) (hy : 1 < v Y) :
    ∃ J r t : ℂ, J ^ 2 = -1 ∧ HasLimit v x (J * u 2) ∧ HasLimit v (p - x) (J * u 2 * r) ∧
      HasLimit v (Y / k) t ∧ t ≠ 0 ∧
      u 27 - u 25 = 1 / 2 + r + J * u 26 + (1 + 4 * r) * t ^ 2 ∧
      (r = -1 ∨ r = -2 / 3 ∧ t ^ 2 = -1 ∨ r = -7 / 16 ∧ t ^ 2 = 1 / 32) := by
  obtain ⟨X, hX⟩ := h.residue hv hx
  obtain ⟨L, hL⟩ := h.residue hv hl
  obtain ⟨ht, hX2⟩ := m.spin_bound hq hc hm hv hk hX hL
  obtain ⟨j, hj, rfl⟩ := sign_of_sq m.nn hX2
  obtain ⟨t, ht⟩ := h.residue hv (show v (Y / k) ≤ 1 by
    rw [map_div₀, div_le_one₀ (zero_lt_one.trans hk)]; exact ht)
  let r := L / (j * u 2)
  have hl' : HasLimit v (p - x) (j * u 2 * r) := by
    unfold r; rwa [mul_div_cancel₀ _ (mul_ne_zero (sign_ne hj) m.nn)]
  have l := m.spinning_chart hv hk hX hl' ht
  let E := u 27 - u 25 - j * u 26
  have he : u 27 = u 25 + E + j * u 26 := by unfold E; ring
  have hd := spin_gap hi hj he (l.vanish spinQ_bound hq)
  have hp := spin_poly hi hj he hd (l.vanish spinM_bound hm) (hn.spinning_limit l)
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact m.no_smaller hv hk hc hi hj hX hl' hy ht he hd hp
  refine ⟨j, r, t, hj, hX, hl', ht, ht0, ?_,
    spin_root ht0 (spin_choice hi hj he hd (l.vanish spinC_bound hc)) hp⟩
  unfold spinGap E at hd
  linear_combination hd / 2

end QS.PressurePlace
