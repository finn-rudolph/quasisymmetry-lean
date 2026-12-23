module

public import QS.Lib.ParticularPlaceSigned
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Scaled differentiation. At scale t the derivation tD is bounded on
every fractional ideal and induces zero on the residue field. -/

@[expose] public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {t g f w : F} {b a c : ℂ}

structure Scale (h : Curve F k) (v : Valuation F ℤᵐ⁰) (t : F) : Prop where
  place : IsPlace v
  ne : t ≠ 0
  small : v t < 1
  bound : ∀ z : F, v (t * h.diff z) ≤ v z
  kills : ∀ {z : F}, v z ≤ 1 → v (t * h.diff z) < 1

theorem Curve.scale (h : Curve F k) (hv : IsPlace v) (ht : t ≠ 0) (ht' : v t < 1)
    (hg : g ≠ 0) (ho : ord v g ≠ 0) (hl : v (t * (h.diff g / g)) ≤ 1) : Scale h v t := by
  rw [map_mul] at hl
  refine ⟨hv, ht, ht', fun z => ?_, fun {z} hz => ?_⟩
  · rw [map_mul]
    apply (mul_le_mul_right (h.log_le hv hg ho z) (v t)).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left zero_le hl
  · rw [map_mul]
    exact (mul_lt_mul_of_pos_left (h.log_lt_of_reg hv hg ho hz)
      (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr ht))).trans_le hl

namespace Scale

variable (l : Scale h v t)
include l

theorem zero : HasLimit v t 0 := limit_zero.mpr l.small

theorem log_reg (z : F) : v (t * (h.diff z / z)) ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz]
  rw [← mul_div_assoc, map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hz))]
  exact l.bound z

theorem log (hg : g ≠ 0) (ho : ord v g ≠ 0) (hl : HasLimit v (t * (h.diff g / g)) b)
    (hf : f ≠ 0) :
    HasLimit v (t * (h.diff f / f)) (b * (ord v f / (ord v g : ℂ))) := by
  obtain ⟨hd, he⟩ := h.euler l.place hg ho hf
  have hh := hl.mul he l.place
  rwa [mul_assoc, mul_div_cancel₀ _ (div_ne_zero hd hg)] at hh

omit l in
theorem log_mul (hf : f ≠ 0) (hw : w ≠ 0)
    (hf' : HasLimit v (t * (h.diff f / f)) a) (hw' : HasLimit v (t * (h.diff w / w)) b) :
    HasLimit v (t * (h.diff (f * w) / (f * w))) (a + b) := by
  rw [h.diff_mul, show t * ((h.diff f * w + f * h.diff w) / (f * w)) =
    t * (h.diff f / f) + t * (h.diff w / w) by field_simp]
  exact hf'.add hw'

theorem deriv (hw : w ≠ 0) (hl : HasLimit v (t * (h.diff w / w)) b)
    (hf : HasLimit v (w * f) a) :
    HasLimit v (t * w * h.diff f) (-b * a) := by
  have he := (limit_zero.mpr (l.kills (hf.reg l.place))).sub (hl.mul hf l.place)
  rw [h.diff_mul, show t * (h.diff w * f + w * h.diff f) - t * (h.diff w / w) * (w * f) =
    t * w * h.diff f by field_simp; ring, zero_sub, ← neg_mul] at he
  exact he

theorem deriv_two (hw : w ≠ 0) (hl : HasLimit v (t * (h.diff w / w)) b)
    (ht : HasLimit v (t * (h.diff t / t)) c) (hf : HasLimit v (w * f) a) :
    HasLimit v (t * (t * w) * h.diff (h.diff f)) (-(c + b) * (-b * a)) :=
  l.deriv (mul_ne_zero l.ne hw) (log_mul l.ne hw ht hl) (l.deriv hw hl hf)

theorem det_reg (hg : p ^ 2 + Y ^ 2 ≠ 0) :
    v (t * (Y * h.diff p - p * h.diff Y) / (p ^ 2 + Y ^ 2)) ≤ 1 := by
  let i := algebraMap ℂ F Complex.I
  let R := p + i * Y
  let q := p - i * Y
  have he : p ^ 2 + Y ^ 2 = R * q := norm_factor Complex.I_sq _ _
  rw [he] at hg ⊢
  have hi : h.diff i = 0 := h.diff_const _
  have hR := left_ne_zero_of_mul hg
  have hq := right_ne_zero_of_mul hg
  have h2 : v (2 * i) = 1 := l.place.two_n Complex.I_ne_zero
  have heq : 2 * i * (t * (Y * h.diff p - p * h.diff Y) / (R * q)) =
      t * (h.diff q / q) - t * (h.diff R / R) := by
    have hdq : h.diff q = h.diff p - i * h.diff Y := by
      unfold q; rw [h.diff_sub, h.diff_mul, hi, zero_mul, zero_add]
    have hdR : h.diff R = h.diff p + i * h.diff Y := by
      unfold R; rw [h.diff_add, h.diff_mul, hi, zero_mul, zero_add]
    rw [hdq, hdR]
    field_simp
    unfold R q
    ring
  have hh := v.map_sub_le (l.log_reg q) (l.log_reg R)
  rwa [← heq, map_mul, h2, one_mul] at hh

end Scale

end QS.PressurePlace
