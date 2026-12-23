module

public import QS.Proofs.PlaceZeroSignedJets
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a one-sided edge R has a pole of order a in (0,2), q is O(k²),
and the sign of the tilt is e times the sign J of the large component. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero

open scoped LaurentSeries WithZero
open Face Cert Rows

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y R q t s g : F} {h : Curve F k}
  {u : ℕ → ℂ} {v : Valuation F ℤᵐ⁰} {J : ℂ}

variable {a : ℚ} {e i : ℤ} {X T : ℂ}

structure Edge (h : Curve F k) (v : Valuation F ℤᵐ⁰) (R q : F) (X : ℂ) (a : ℚ) : Prop where
  nk : k ≠ 0
  small : v k < 1
  scale : Scale h v (k ^ 2)
  speed : HasLimit v (k ^ 2 * (h.diff k / k)) (-X)
  big : 1 < v R
  low : v (k ^ 2 * R) < 1
  high : v q ≤ v (k ^ 2)
  order : a = ord v R⁻¹ / ord v k

def baseW (b : ℤ) := wt (-1) 0 2 0 (-b)
def rateW (i : ℤ) := wt 0 i 0 1 0
def smallW := wt 0 0 0 0 1

noncomputable def atEdge (u : ℕ → ℂ) (J X T a b Z : ℂ) :=
  values u J T 1 Z (2*X) (X*a) (-(X*b))

namespace Edge

variable (c : Edge h v R q X a)

include c

theorem hR : R ≠ 0 := pole_ne c.big

theorem hk : 0 < ord v k := (ord_pos c.nk).mpr c.small

theorem hri : v R⁻¹ < 1 := limit_zero.mp (limit_inv_pole c.big)

theorem sub : ord v R⁻¹ < 2 * ord v k := by
  have hh := (ord_pos (mul_ne_zero c.scale.ne c.hR)).mpr c.low
  rw [(ord_isOrder v).mul _ _ c.scale.ne c.hR, (ord_isOrder v).pow c.nk] at hh
  rw [(ord_isOrder v).inv c.hR]
  norm_num at hh
  linarith only [hh]

theorem bounds : 0 < a ∧ a < 2 := by
  rw [c.order]
  exact ⟨div_pos ((ord_pos (inv_ne_zero c.hR)).mpr c.hri) c.hk, (div_lt_iff₀ c.hk).mpr c.sub⟩

theorem interval : v (k ^ (2 : ℤ) / R⁻¹) < 1 := by simpa using c.low

theorem deriv : HasLimit v (k ^ 2 * (h.diff (k ^ 2) / k ^ 2)) (-(2*X)) := by
  have hz := Scale.log_mul c.nk c.nk c.speed c.speed
  rwa [← sq, ← neg_add, ← two_mul] at hz

theorem rate : HasLimit v (k ^ 2 * (h.diff R⁻¹ / R⁻¹)) (-(X*a)) := by
  rw [c.order, Rat.cast_div, ← neg_mul]
  exact c.scale.log c.nk c.hk.ne' c.speed (inv_ne_zero c.hR)

theorem boundary (u : ℕ → ℂ) (J : ℂ) (b : ℕ)
    (ht : HasLimit v (R⁻¹ ^ i * t) T) (hb : v q ≤ v (k ^ b)) :
    ∃ Z : ℂ, HasLimit v ((k ^ b)⁻¹ * q) Z ∧
      Chart v k R⁻¹ (baseW b) (rateW i) (inputs h u J t R q)
        (atEdge u J X T a b Z) := by
  have nk := pow_ne_zero b c.nk
  obtain ⟨Z, hz⟩ := h.residue c.scale.place (show v ((k ^ b)⁻¹ * q) ≤ 1 by
    rw [← div_eq_inv_mul, map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr nk))]
    exact hb)
  have hl := h.log_inv nk (c.scale.log c.nk c.hk.ne' c.speed nk)
  rw [← Rat.cast_div, (ord_isOrder v).pow c.nk, mul_div_cancel_right₀ _ c.hk.ne', Rat.cast_natCast, neg_mul] at hl
  refine ⟨Z, hz, jet_chart₂ u J (D := k ^ 2) (W := R⁻¹) (V := (k ^ b)⁻¹)
    c.nk (inv_ne_zero c.hR) c.small c.hri ?_ ?_ ?_ c.scale c.deriv c.rate hl ?_
    (limit_inv_mul v c.hR) hz⟩
  · simp
  · simp
  · simp
  · simpa using ht

theorem interior (u : ℕ → ℂ) (J : ℂ)
    (ht : HasLimit v (R⁻¹ ^ i * t) T) (hb : v (k ^ 4) < v q) :
    ∃ (b : ℚ) (g : F), 2 ≤ b ∧ b < 4 ∧ g ≠ 0 ∧ v g < 1 ∧ ord v g < 4 * ord v k ∧
      Chart v k R⁻¹ (baseW 4) (rateW i) (shift g smallW (inputs h u J t R q))
        (atEdge u J X T a b 1) := by
  have nq := v.ne_zero_iff.mp (ne_of_gt (zero_le.trans_lt hb))
  have nk := pow_ne_zero 4 c.nk
  have h2 := (ord_le c.scale.ne nq).mpr c.high
  have h4 := (ord_lt nq nk).mpr hb
  rw [(ord_isOrder v).pow c.nk] at h2 h4
  norm_num at h2 h4
  let b := ord v q / ord v k
  let g := k ^ 4 / q
  have ng := div_ne_zero nk nq
  have hl := h.log_inv nq (c.scale.log c.nk c.hk.ne' c.speed nq)
  rw [← Rat.cast_div, neg_mul] at hl
  refine ⟨b, g, (le_div_iff₀ c.hk).mpr h2, (div_lt_iff₀ c.hk).mpr h4,
    ng, ?_, ?_, jet_chart u J (D := k ^ 2) (W := R⁻¹) (V := q⁻¹)
      c.nk c.nk (inv_ne_zero c.hR) ng c.small c.hri rfl ?_ ?_ ?_ c.scale c.deriv c.rate hl ?_
      (limit_inv_mul v c.hR) (limit_inv_mul v nq)⟩
  · rw [map_div₀, div_lt_one₀ (zero_le.trans_lt hb)]
    exact hb
  · rw [(ord_isOrder v).div nk nq, (ord_isOrder v).pow c.nk]
    norm_num
    linarith only [h2, c.hk]
  · simp
  · simp
  · norm_num [g]
    field_simp [c.nk]
  · simpa using ht

end Edge

end QS.PressurePlace.SignedZero
