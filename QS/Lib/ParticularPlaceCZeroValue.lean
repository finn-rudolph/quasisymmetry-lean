module

public import QS.Lib.ParticularPlaceMZero
public import QS.Lib.ParticularPlaceCTest
public import QS.Lib.ParticularPlaceResidues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace.Face

open Cert Formula Rows
open scoped LaurentSeries WithZero

variable {X P b : ℂ} {u : ℕ → ℂ}

private noncomputable def arg (u : ℕ → ℂ) (X P b : ℂ) : ℕ → ℂ
  | 2 => u 2 / 2
  | 4 => X
  | 5 => P - X
  | i => amplitudes u 1 (X * u 2) (P * u 2) (b * u 2)
      (-2 * (P - X) * u 2) (-2 * (P - X) * u 2) i

private theorem model_tail (i : ℕ) :
    zeroModel (i + 3) =
    let Z := x 2
    let N := mul (c 2) Z
    let X := x 4
    let L := x 5
    let T := mul Z (add (c 1) (mul (c (-1)) (mul X (add X (mul (c 2) L)))))
    let a := mul (mul (c (-4)) Z) L
    model (mul N X) (mul N (add X L)) T a a (i + 3) := rfl

private theorem arg_val (he : (2 * P - X) * X - 1 + 2 * b = 0) (u : ℕ → ℂ) :
    (fun i => (zeroModel i).val (arg u X P b)) =
      amplitudes u 1 (X * u 2) (P * u 2) (b * u 2) (-2 * (P - X) * u 2)
        (-2 * (P - X) * u 2) := by
  have hs : u 2 / 2 * (1 + -1 * (X * (X + 2 * (P - X)))) = b * u 2 := by
    linear_combination -u 2 * he / 2
  funext i
  match i with
  | 3 | 9 | 10 | 11 | _ + 16 => rfl
  | 0 | 1 => norm_num [zeroModel, val, amplitudes]
  | 2 =>
    change ((2 : ℤ) : ℂ) * (u 2 / 2) = u 2
    norm_num
    ring
  | 4 | 5 | 6 | 7 | 8 =>
    rw [model_tail _]
    simp only [model, val]
    norm_num only [arg, amplitudes, rise]
    ring
  | 12 =>
    rw [model_tail _]
    simp only [model, val]
    norm_num only [arg, amplitudes, rise]
    rw [hs]
  | 13 | 14 | 15 =>
    rw [model_tail _]
    simp only [model, val]
    norm_num only [arg, amplitudes, rise]
    rw [hs]
    ring

theorem c_zero_value (he : (2 * P - X) * X - 1 + 2 * b = 0) :
    eval (amplitudes u 1 (X * u 2) (P * u 2) (b * u 2) (-2 * (P - X) * u 2)
      (-2 * (P - X) * u 2)) (top (weight (-1) 2 2) flat 10 0 rowC) =
    -16 * (u 2 / 2) ^ 5 * ((X ^ 2 + 1) * ((X + 2 * (P - X)) ^ 2 + 1) * coC X (P - X)) := by
  have h := check_ok c_zero (arg u X P b)
  rw [arg_val he] at h
  rw [h]
  have e : (cFactor (x 4) (x 5)).val (arg u X P b) = coC X (P - X) := by
    norm_num only [cFactor, power, val, arg, coC]
    ring
  unfold zeroResult
  simp only [val]
  rw [e]
  norm_num only [power, val, arg]
  ring

theorem m_zero_value (he : (2 * P - X) * X - 1 + 2 * b = 0) :
    eval (amplitudes u 1 (X * u 2) (P * u 2) (b * u 2) (-2 * (P - X) * u 2)
      (-2 * (P - X) * u 2)) (top (weight (-1) 2 2) flat 14 0 rowM) =
    32 * (u 2 / 2) ^ 6 * ((X ^ 2 + 1) * ((X + 2 * (P - X)) ^ 2 + 1) * coM X (P - X)) := by
  have h := check_ok m_zero (arg u X P b)
  rw [arg_val he] at h
  rw [h]
  have e : (mFactor (x 4) (x 5)).val (arg u X P b) = coM X (P - X) := by
    norm_num only [mFactor, power, val, arg, coM]
    ring
  unfold mZeroResult
  simp only [val]
  rw [e]
  norm_num only [power, val, arg]
  ring

end QS.PressurePlace.Face

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}

open Face Rows

theorem zero_CM_initial {X P b : ℂ} {u : ℕ → ℂ} (hc : CIdentity h u x p Y)
    (hm : Cert.eval (jet h x p Y u) rowM = 0)
    (m : Motion h (u 2) x p Y) (hv : IsPlace v) (hk : v k < 1)
    (hz : ZeroData v (u 2) k x p Y X P b)
    (hne : (X ^ 2 + 1) * ((X + 2 * (P - X)) ^ 2 + 1) ≠ 0) :
    coC X (P - X) = 0 ∧ coM X (P - X) = 0 := by
  have hl := hz.rate.sub hz.tilt
  rw [← mul_sub] at hl
  have hn := pow_ne_zero 2 m.nk
  have l := h.scale hv hn (sq_zero hk) m.nk ((ord_pos m.nk).mpr hk).ne'
    (by rw [m.log_k]; exact hl.reg hv)
  let a := -2 * (P - X) * u 2
  have ht : HasLimit v (k ^ 2 * (h.diff (k ^ 2) / k ^ 2)) (-a) := by
    rw [m.speed_sq, mul_div_cancel₀ _ hn, mul_assoc]
    unfold a
    rw [show -(-2 * (P - X) * u 2) = 2 * (P * u 2 - X * u 2) by ring]
    exact (limit_two v).mul hl hv
  have hu : Chart v k k (weight (-1) 2 2) flat (jet h x p Y u)
      (amplitudes u 1 (X * u 2) (P * u 2) (b * u 2) a a) := by
    rw [flat_eq]
    apply chart u m.nk m.nk hk hk
    · simpa using l
    · simpa using ht
    · simpa using ht
    · simpa using limit_inv_mul v m.nk
    · exact one_ne_zero
    · simpa using hz.tilt
    · simpa using hz.rate
    · simpa using hz.spin
  have he := hu.vanish c_bound_zero hc
  have hf := hu.vanish m_bound_zero hm
  unfold a at he hf
  rw [c_zero_value hz.eqn] at he
  rw [m_zero_value hz.eqn] at hf
  constructor
  · exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num)
      (pow_ne_zero 5 (div_ne_zero m.nn two_ne_zero))))).resolve_left hne
  · exact (mul_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (mul_ne_zero (by norm_num)
      (pow_ne_zero 6 (div_ne_zero m.nn two_ne_zero))))).resolve_left hne

end QS.PressurePlace
