module

public import QS.Proofs.PlaceZeroSignedBoundary
public import QS.Proofs.PlaceZeroSignedTilt
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The only remaining one-sided candidate has opposite tilt, exponent one,
three fixed profile conditions, and leading terms in all three variables. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero

open scoped LaurentSeries WithZero
open Face Cert Rows

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y R q t s g : F} {h : Curve F k}
  {u : ℕ → ℂ} {v : Valuation F ℤᵐ⁰} {J : ℂ}

structure Exceptional (h : Curve F k) (v : Valuation F ℤᵐ⁰) (u : ℕ → ℂ)
    (J : ℂ) (x R q : F) (A : ℂ) : Prop where
  sign : J ^ 2 = -1
  slope : HasLimit v (k ^ 2 * (h.diff k / k)) (J * u 2)
  hb : u 26 = 0
  hi : u 35 = 0
  ha : strength u = 0
  nz : A ≠ 0
  tilt : HasLimit v (k * (x - algebraMap ℂ F (-J * u 2) / k ^ 2)) (4 * A)
  rate : HasLimit v (k * R) A
  small : HasLimit v ((k ^ 4)⁻¹ * q) (-J * u 3 / 168)

theorem exceptional_of_edge
    (c : Edge h v R q (-J * u 2) 1) (hj : J ^ 2 = -1)
    (hb : u 26 = 0) (hi : u 35 = 0) (ha : strength u = 0)
    (ht : HasLimit v (R⁻¹ * (x - algebraMap ℂ F (-J * u 2) / k ^ 2)) 4)
    (hq : HasLimit v ((k ^ 4)⁻¹ * q) (-J * u 3 / 168)) :
    ∃ A : ℂ, Exceptional h v u J x R q A := by
  have hv := c.scale.place
  have ho := (div_eq_iff c.hk.ne').mp c.order.symm
  rw [(ord_isOrder v).inv c.hR, one_mul] at ho
  have hn := mul_ne_zero c.nk c.hR
  have hz : ord v (k * R) = 0 := by
    rw [(ord_isOrder v).mul _ _ c.nk c.hR]
    linarith
  obtain ⟨A, hA⟩ := h.residue hv (le_of_not_gt <| fun hh => (ord_ne_of_pole hh) hz)
  have hnA : A ≠ 0 := by
    rintro rfl
    exact ((ord_pos hn).mpr (limit_zero.mp hA)).ne' hz
  refine ⟨A,hj,?_,hb,hi,ha,hnA,?_,hA,hq⟩
  · simpa only [neg_mul, neg_neg] using c.speed
  · have hh := ht.mul hA hv
    convert hh using 1
    field_simp [c.hR]

theorem pos_poly {P : CPoly} (hz : eval (inputs h u J t R q) (moved 1 P) = 0) :
    eval (inputs h u J t R q) (poly 1 P) = 0 := by
  rw [poly, ite_eq_left rfl]
  exact hz

theorem neg_poly {P : CPoly} (hb : u 26 = 0) (hi : u 35 = 0)
    (hz : eval (inputs h u J t R q) (moved (-1) P) = 0) :
    eval (inputs h u J t R q) (poly (-1) P) = 0 := by
  rw [poly, ite_eq_right (by decide), cut_inputs hb hi, hz]

theorem one_sided (m : Motion h (u 2) x p Y) (hn : u 2 * u 3 = 1)
    (hr : Raw (jet h x p Y u)) (hv : IsPlace v) (hk : v k < 1)
    (hp : v (k ^ 2 * p) < 1) (hy : v (k ^ 2 * Y) < 1)
    (hj : J ^ 2 = -1) (hq : v (p - algebraMap ℂ F J * Y) ≤ v (k ^ 2))
    (realK : u 35 ^ 2 - 3 * J * u 26 = 0 → u 26 = 0 ∧ u 35 = 0)
    (ex : ∀ R q A, R + q = p → q + q = p - algebraMap ℂ F J * Y →
      Exceptional h v u J x R q A → False) :
    v (p + algebraMap ℂ F J * Y) ≤ 1 := by
  by_contra! hh
  let R := (p + algebraMap ℂ F J * Y) / 2
  let q := (p - algebraMap ℂ F J * Y) / 2
  have he : R + q = p := by unfold R q; ring
  have h1 : R + R = p + algebraMap ℂ F J * Y := by unfold R; ring
  have h2 : q + q = p - algebraMap ℂ F J * Y := by unfold q; ring
  have hR : 1 < v R := by unfold R; rwa [map_div₀, hv.two, div_one]
  have hq' : v q ≤ v (k ^ 2) := by unfold q; rwa [map_div₀, hv.two, div_one]
  have hl : v (k ^ 2 * R) < 1 := by
    unfold R
    rw [← mul_div_assoc, map_div₀, hv.two, div_one, mul_add,
      mul_left_comm _ (algebraMap ℂ F J)]
    exact v.map_add_lt hp (mul_small (hv.const_le J) hy)
  obtain ⟨X, hx⟩ := h.residue hv (m.zero_bound hv hk hp.le hy.le)
  have hsq : X ^ 2 = (J * u 2) ^ 2 := by
    rw [mul_pow, hj]
    linear_combination -m.zero_leading hv hk hx (limit_zero.mpr hp) (limit_zero.mpr hy)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
  · rw [heq] at hx
    let t := x - algebraMap ℂ F (J * u 2) / k ^ 2
    have ht : t = x - ((1 : ℤ) : F) * algebraMap ℂ F (J * u 2) / k ^ 2 := by simp [t]
    have c := prepare_edge m hv hk hp hx hR hl hq'
    have hu := c.speed.unit hv (neg_ne_zero.mpr (mul_ne_zero (sign_ne hj) m.nn))
    rw [m.log_k] at hu
    obtain ⟨T,hT⟩ := h.residue hv (m.shift_reg hv hk hj hx hu (hq.trans (sq_zero hk).le)).1
    exact positive_end hn hj (by simpa using c : Edge h v R q ((1 : ℤ) * (J * u 2) : ℂ) (ord v R⁻¹ / ord v k))
      (T := T) (t := t) (by simpa [idx, t] using hT)
      (pos_poly (P := rowQ) (moved_zero (P := rowQ) (e := 1) m.nk hn hj ht he h2 sign_Q ok_plus_q hr.1))
      (pos_poly (P := rowC32) (moved_zero (P := rowC32) (e := 1) m.nk hn hj ht he h2 sign_C32 ok_plus_c hr.2.1))
      (pos_poly (P := rowQ3) (moved_zero (P := rowQ3) (e := 1) m.nk hn hj ht he h2 sign_Q3 ok_plus_h hr.2.2))
  rw [heq, ← neg_mul] at hx
  let t := x - algebraMap ℂ F (-J * u 2) / k ^ 2
  have ht : t = x - ((-1 : ℤ) : F) * algebraMap ℂ F (J * u 2) / k ^ 2 := by
    simp [t, neg_mul]
  have c := prepare_edge m hv hk hp hx hR hl hq'
  have c' : Edge h v R q ((-1 : ℤ) * (J * u 2) : ℂ) (ord v R⁻¹ / ord v k) := by
    simpa [neg_mul] using c
  obtain ⟨T,hT,hT'⟩ := opposite_shift m hj hx h1 c
  have hT₁ : HasLimit v (R⁻¹ ^ (1 : ℤ) * t) T := by simpa [t] using hT
  have hQ := moved_zero m.nk hn hj ht he h2 sign_Q ok_minus_q hr.1
  have hC := moved_zero m.nk hn hj ht he h2 sign_C32 ok_minus_c hr.2.1
  have hH := moved_zero m.nk hn hj ht he h2 sign_Q3 ok_minus_h hr.2.2
  obtain ⟨hb,hi⟩ := realK (first_test hn hj c' hT₁ hQ hC)
  obtain ⟨ha,hA,hZ⟩ := negative_end hn hj c' hT₁ hT'
    (neg_poly hb hi hQ) (neg_poly hb hi hC) (neg_poly hb hi hH)
  rw [ha] at c hT'
  norm_num at hT'
  rw [hT'] at hT
  obtain ⟨A,hx'⟩ := exceptional_of_edge c hj hb hi hA hT hZ
  exact ex R q A he h2 hx'

end QS.PressurePlace.SignedZero
