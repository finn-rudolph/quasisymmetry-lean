module

public import QS.Proofs.PlaceAffineJet
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two affine models. In the first model Z = x. In the second Z = z, with z² = yK − c and
K(x−z) = ez. Slots 5–10 store the constants t, y, c, e, be, bn before scaling. -/

@[expose] public section

namespace QS.PressurePlace.Affine

open Cert Formula
open scoped LaurentSeries WithZero

noncomputable section

def extra (w : ℕ → ℂ) (t y c e f g : ℂ) : ℕ → ℂ
  | 5 => t
  | 6 => y
  | 7 => c
  | 8 => e
  | 9 => f
  | 10 => g
  | i => w i

theorem extra_const (w : ℕ → ℂ) (t y c e f g : ℂ) :
    ∀ i, i = 2 ∨ i = 3 ∨ 25 ≤ i → extra w t y c e f g i = w i := by
  rintro i (rfl | rfl | hi)
  · rfl
  · rfl
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm]; rfl

def double : Model :=
  let Z := x 4
  let H := mul (x 1) (x 1)
  let n := x 2
  let t := x 5
  let yK := mul (x 6) (mul (x 0) (x 0))
  let a := mul (mul n t) H
  let b := mul (mul n n) (mul H H)
  { tilt := Z
    speed := mul (c 2) Z
    spin := add t (mul (mul (c 2) n) H)
    logK := Z
    rateZ := add yK (add a (mul (c 2) b))
    squareZ := add yK (mul (c (-1)) (add (mul n n) (add a b))) }

def linear : Model :=
  let Z := x 4
  let H := mul (x 1) (x 1)
  let y := x 6
  let yK := mul y (mul (x 0) (x 0))
  let J := add (x 9) (mul (c (-1)) (x 8))
  { tilt := mul Z (add (c 1) (mul (x 8) H))
    speed := mul Z (add (c 2) (mul (x 9) H))
    spin := add (x 5) (mul (x 10) H)
    logK := mul Z (add (c 1) (mul J H))
    rateZ := add yK (mul J y)
    squareZ := add yK (mul (c (-1)) (x 7)) }

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k X P T Z : F} {h : Curve F k}
  {w : ℕ → ℂ} {v : Valuation F ℤᵐ⁰} {y t b c₀ e : ℂ}

theorem double_fit (m : Motion h (w 2) X P T)
    (ht : k ^ 2 * (T - algebraMap ℂ F t) = algebraMap ℂ F 2 * algebraMap ℂ F (w 2))
    (hp : P = 2 * X)
    (hx : X ^ 2 = algebraMap ℂ F y * k ^ 2 - algebraMap ℂ F (w 2) ^ 2 -
      algebraMap ℂ F (w 2) * algebraMap ℂ F t / k ^ 2 -
      algebraMap ℂ F (w 2) ^ 2 / (k ^ 2) ^ 2) :
    double.Fits h X X P T (extra w t y 0 0 0 0) w := by
  have hn := m.nk
  rw [map_ofNat] at ht
  have hs : T = algebraMap ℂ F t + 2 * algebraMap ℂ F (w 2) * (k⁻¹ * k⁻¹) := by
    field_simp
    linear_combination ht
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, extra_const _ _ _ _ _ _ _, by decide +kernel⟩
  all_goals norm_num [double, val, point, extra]
  · exact hp.symm
  · exact hs.symm
  · rw [hp]; ring
  · rw [m.tilt, hs, hx]
    field_simp
    ring
  rw [hx]
  field_simp
  ring

theorem linear_unit (hv : IsPlace v) (hk : 1 < v k) (hu : v (X / k) = 1)
    (hx : k ^ 2 * (X - Z) = algebraMap ℂ F e * Z) : v (Z / k) = 1 := by
  have hn := v.ne_zero_iff.mp (zero_lt_one.trans hk).ne'
  have hf : v (algebraMap ℂ F e / k ^ 2) < 1 :=
    small_of_reg_div_pole (hv.const_le _) (by rw [map_pow]; exact one_lt_pow₀ hk (by decide))
  have hg : v (1 + algebraMap ℂ F e / k ^ 2) = 1 := by
    rw [v.map_add_eq_of_lt_left (by rwa [map_one]), map_one]
  rw [show X / k = Z / k * (1 + algebraMap ℂ F e / k ^ 2) by
        field_simp; linear_combination hx, map_mul, hg, mul_one] at hu
  exact hu

theorem linear_fit (m : Motion h (w 2) X P T) (hz : Z ≠ 0)
    (ht : k ^ 2 * (T - algebraMap ℂ F t) = algebraMap ℂ F b * algebraMap ℂ F (w 2))
    (hp : P - algebraMap ℂ F b * X = (2 - algebraMap ℂ F b) * Z)
    (hk : Z ^ 2 = algebraMap ℂ F y * k ^ 2 - algebraMap ℂ F c₀)
    (hx : k ^ 2 * (X - Z) = algebraMap ℂ F e * Z) :
    linear.Fits h Z X P T (extra w t y c₀ e (b * e) (b * w 2)) w := by
  have hn := m.nk
  have hd := congrArg h.diff hk
  rw [h.diff_sq, h.diff_sub, h.diff_mul, h.diff_const, h.diff_const, m.speed_sq] at hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, extra_const _ _ _ _ _ _ _, by decide +kernel⟩
  all_goals norm_num [linear, val, point, extra, map_mul]
  · field_simp
    linear_combination -hx
  · field_simp
    linear_combination -k ^ 2 * hp - algebraMap ℂ F b * hx
  · field_simp
    linear_combination -ht
  · field_simp
    linear_combination -k ^ 2 * hp + (1 - algebraMap ℂ F b) * hx
  · apply mul_left_cancel₀ hz
    linear_combination -hd / 2 - algebraMap ℂ F y * k ^ 2 * hp +
      (1 - algebraMap ℂ F b) * algebraMap ℂ F y * hx
  linear_combination -hk

end

end QS.PressurePlace.Affine
