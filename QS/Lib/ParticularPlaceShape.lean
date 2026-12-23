module

public import QS.Lib.ParticularPlacePolynomial
public import QS.Lib.ParticularPlaceTiltGlobal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Coefficients of the Riccati and norm equations under the linear parametrization. The constants
e,f used here multiply z,1 in K(x-z), so the corresponding numerator is y(ez+f). -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {z : F} {a b c d e f : ℂ}

theorem Curve.coeff5 (hz : h.diff z ≠ 0)
    (he : algebraMap ℂ F a * z ^ 5 + algebraMap ℂ F b * z ^ 4 +
      algebraMap ℂ F c * z ^ 3 + algebraMap ℂ F d * z ^ 2 + algebraMap ℂ F e * z +
      algebraMap ℂ F f = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have nz : z ≠ 0 := by rintro rfl; exact hz h.diff_zero
  obtain ⟨v, hv, ht⟩ := h.takes hz 0
  have hf (s : ℂ) (j : ℕ) := (limit_const v s).mul (ht.pow hv j) hv
  have hu := (((((hf a 5).add (hf b 4)).add (hf c 3)).add (hf d 2)).add
    ((limit_const v e).mul ht hv)).add (limit_const v f)
  rw [he] at hu
  have h0 := hu.unique (limit_zero.mpr (by simp)) hv
  simp at h0
  rw [h0, map_zero, add_zero] at he
  have hh := Curve.coeff4 (a := a) (b := b) (c := c) (d := d) (e := e) hz (by
    apply mul_right_cancel₀ nz
    linear_combination he)
  exact ⟨hh.1, hh.2.1, hh.2.2.1⟩

namespace Tilt

variable {E : Type*} [Field E] {K X P T L Z n b c e f y t M : E}

theorem scaled_norm (hk : Z ^ 2 = y * K - c) (hp : P - b * X = (2 - b) * Z)
    (hx : K * (X - Z) = e * Z + f) (ht : K * (T - t) = b * n)
    (hg : P ^ 2 + T ^ 2 - 4 * y * K = M) :
    (t ^ 2 - M - 4 * c) * (Z ^ 2 + c) ^ 2 +
    (4 * b * Z * (e * Z + f) + 2 * b * n * t) * y * (Z ^ 2 + c) +
    (b * y) ^ 2 * ((e * Z + f) ^ 2 + n ^ 2) = 0 := by
  rw [hk, sub_add_cancel]
  have hP : K * P = 2 * K * Z + b * (e * Z + f) := by linear_combination K * hp + b * hx
  have hT : K * T = K * t + b * n := by linear_combination ht
  have he : (2 * K * Z + b * (e * Z + f)) ^ 2 + (K * t + b * n) ^ 2 =
      K ^ 2 * (M + 4 * y * K) := by
    rw [← hP, ← hT]
    linear_combination K ^ 2 * hg
  linear_combination y ^ 2 * he - 4 * (y * K) ^ 2 * hk

theorem scaled_riccati {DX DZ : E}
    (hk : Z ^ 2 = y * K - c) (hp : L + X - b * X = (2 - b) * Z)
    (hx : K * (X - Z) = e * Z + f)
    (hd : Z * DZ = y * K * L) (he : K * (DX - DZ) + 2 * K * L * (X - Z) = e * DZ)
    (hr : K ^ 2 * DX = (K * X) ^ 2 + n ^ 2 * (K ^ 2 + (2 * b - 1)) + 2 * n * t * K) :
    ((Z ^ 2 + c + y * e) * (Z ^ 2 + c) - 2 * Z * y * (e * Z + f)) *
      (Z * (Z ^ 2 + c) + (b - 1) * y * (e * Z + f)) =
    Z * ((Z * (Z ^ 2 + c) + y * (e * Z + f)) ^ 2 +
      n ^ 2 * ((Z ^ 2 + c) ^ 2 + (2 * b - 1) * y ^ 2) + 2 * n * t * y * (Z ^ 2 + c)) := by
  have hL : Z * K + (b - 1) * (e * Z + f) = K * L := by
    linear_combination -K * hp - (b - 1) * hx
  rw [hk, sub_add_cancel, ← hx]
  have hL' : Z * (y * K) + (b - 1) * y * (K * (X - Z)) = y * (K * L) := by
    rw [← hx] at hL
    linear_combination y * hL
  rw [hL']
  linear_combination y ^ 2 * (Z * hr - Z * K * he - (K + e) * K * hd)

end Tilt

end QS.PressurePlace
