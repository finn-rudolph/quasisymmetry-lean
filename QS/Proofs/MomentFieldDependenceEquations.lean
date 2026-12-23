module

public import QS.Proofs.MomentFieldState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The chart equations on a mixed arc

With `r = x² + y²`, `Y = 2wy`, `N = w' = 2wx`, the dot derivative `ḟ = f'/r'` and a square root
`i` of `-1` with `i' = 0`, `ζ = m - i/w`:

* `r' = -w x/2`, `Ẏ = -4h`, `A = -i N r Ÿ = -16 i r h'`;
* `Ȧ N = 64 i Φ` (first chart equation);
* `J = K + A + Ẏ(Y - rẎ) + σ(Y - rẎ) + μ r Ẏ = 16 w (T + ζ a)` with `K = 16g`,
  `σ = -4λ - 8C`, `μ = -8C`, `a = S' = r h'`, hence `(J/w)˙ N = -64 W + i e A N` with
  `W = T' + ζ Φ` and `e = ζ̇` (second chart equation);
* `e w² N = -4 (Y + i N)`.

All identities are in the field `K`; they are stated in the form used by `false_of_subfield`.
-/

@[expose] public section

namespace QS.PeriodicMoment

open QS.MomentField

variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K] {D : K → K}
  {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ} {w x y m h : K}

/-- `r' = -w x/2`. -/
theorem IsMixedArcState.deriv_r (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) :
    D (x ^ 2 + y ^ 2) = -(w * x) / 2 := by
  have hD := hs.deriv
  rw [hD.add, hD.sq, hD.sq, hs.x_deriv, hs.y_deriv]
  simp only [map_inv₀, map_ofNat]
  ring

/-- `Ẏ = -4h`. -/
theorem IsMixedArcState.dot_Y (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h)
    (hx : x ≠ 0) : D (2 * w * y) / D (x ^ 2 + y ^ 2) = -4 * h := by
  have hD := hs.deriv
  have hw := hs.w_ne
  rw [hs.deriv_r, hD.mul, hD.mul, hD.ofNat, hs.sys.w_deriv, hs.y_deriv]
  field_simp
  ring

/-- `A = -i N r Ÿ = -16 i r h'`. -/
theorem IsMixedArcState.chartA_eq (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h)
    (hx : x ≠ 0) (I : K) :
    -I * (2 * w * x) * (x ^ 2 + y ^ 2) *
        (D (D (2 * w * y) / D (x ^ 2 + y ^ 2)) / D (x ^ 2 + y ^ 2)) =
      -16 * I * ((x ^ 2 + y ^ 2) * D h) := by
  have hD := hs.deriv
  have hw := hs.w_ne
  rw [hs.dot_Y hx, hD.mul, hD.neg, hD.ofNat, hs.deriv_r]
  field_simp
  ring

/-- The first chart equation: `Ȧ N = 64 i Φ`. -/
theorem IsMixedArcState.chart_A_eq (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h)
    (hx : x ≠ 0) {I : K} (hDI : D I = 0) :
    D (-I * (2 * w * x) * (x ^ 2 + y ^ 2) *
        (D (D (2 * w * y) / D (x ^ 2 + y ^ 2)) / D (x ^ 2 + y ^ 2))) / D (x ^ 2 + y ^ 2) *
        (2 * w * x) =
      64 * I * phiForce (algebraMap ℝ K α) (algebraMap ℝ K p₁) (algebraMap ℝ K p₂)
        (algebraMap ℝ K p₃) w m := by
  have hD := hs.deriv
  have hw := hs.w_ne
  have hΦ : D ((x ^ 2 + y ^ 2) * D h) = phiForce (algebraMap ℝ K α) (algebraMap ℝ K p₁)
      (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m := by
    rw [← hs.dS_eq]
    exact hs.sys.first
  rw [hs.chartA_eq hx, hD.mul, hΦ, hD.mul, hD.neg, hD.ofNat, hDI, hs.deriv_r]
  field_simp
  ring

/-- `e w² N = -4 (Y + i N)` for `e = ζ̇`, `ζ = m - i/w`. -/
theorem IsMixedArcState.chart_e_eq (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h)
    (hx : x ≠ 0) {I : K} (hDI : D I = 0) :
    D (m - I * w⁻¹) / D (x ^ 2 + y ^ 2) * (w ^ 2 * (2 * w * x)) =
      -4 * (2 * w * y + I * (2 * w * x)) := by
  have hD := hs.deriv
  have hw := hs.w_ne
  rw [hD.sub, hD.mul, hDI, hD.inv hw, hs.sys.w_deriv, hs.sys.m_deriv, hs.deriv_r]
  field_simp
  ring

/-- The second chart equation: `(J/w)˙ N = -64 W + i e A N`, `W = T' + ζ Φ`. -/
theorem IsMixedArcState.chart_J_eq (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h)
    (hx : x ≠ 0) {I : K} (hI : I ^ 2 = -1) (hDI : D I = 0) :
    D ((algebraMap ℝ K (16 * g) + -I * (2 * w * x) * (x ^ 2 + y ^ 2) *
        (D (D (2 * w * y) / D (x ^ 2 + y ^ 2)) / D (x ^ 2 + y ^ 2)) +
        D (2 * w * y) / D (x ^ 2 + y ^ 2) *
          (2 * w * y - (x ^ 2 + y ^ 2) * (D (2 * w * y) / D (x ^ 2 + y ^ 2))) +
        algebraMap ℝ K (-4 * lam - 8 * Cc) *
          (2 * w * y - (x ^ 2 + y ^ 2) * (D (2 * w * y) / D (x ^ 2 + y ^ 2))) +
        algebraMap ℝ K (-8 * Cc) * (x ^ 2 + y ^ 2) * (D (2 * w * y) / D (x ^ 2 + y ^ 2))) / w) /
        D (x ^ 2 + y ^ 2) * (2 * w * x) =
      -64 * (D (fT D E g lam Cc w x y m) + (m - I * w⁻¹) *
          phiForce (algebraMap ℝ K α) (algebraMap ℝ K p₁) (algebraMap ℝ K p₂)
            (algebraMap ℝ K p₃) w m) +
        I * (D (m - I * w⁻¹) / D (x ^ 2 + y ^ 2)) *
          (-I * (2 * w * x) * (x ^ 2 + y ^ 2) *
            (D (D (2 * w * y) / D (x ^ 2 + y ^ 2)) / D (x ^ 2 + y ^ 2))) * (2 * w * x) := by
  have hD := hs.deriv
  have hw := hs.w_ne
  have hΦ : D ((x ^ 2 + y ^ 2) * D h) = phiForce (algebraMap ℝ K α) (algebraMap ℝ K p₁)
      (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m := by
    rw [← hs.dS_eq]
    exact hs.sys.first
  rw [hs.chartA_eq hx, hs.dot_Y hx]
  -- `J = 16 w (T + ζ a)`
  have hT : fT D E g lam Cc w x y m = (algebraMap ℝ K g - (h + algebraMap ℝ K lam) *
      ((x ^ 2 + y ^ 2) * h + w * y * algebraMap ℝ K 2⁻¹)) * w⁻¹ - algebraMap ℝ K Cc * y -
      m * ((x ^ 2 + y ^ 2) * D h) := by
    unfold fT
    rw [hs.dS_eq, hs.G_eq, hs.S_eq]
  have hJw : (algebraMap ℝ K (16 * g) + -16 * I * ((x ^ 2 + y ^ 2) * D h) +
      -4 * h * (2 * w * y - (x ^ 2 + y ^ 2) * (-4 * h)) +
      algebraMap ℝ K (-4 * lam - 8 * Cc) * (2 * w * y - (x ^ 2 + y ^ 2) * (-4 * h)) +
      algebraMap ℝ K (-8 * Cc) * (x ^ 2 + y ^ 2) * (-4 * h)) / w =
      16 * (fT D E g lam Cc w x y m + (m - I * w⁻¹) * ((x ^ 2 + y ^ 2) * D h)) := by
    rw [hT]
    simp only [map_mul, map_sub, map_neg, map_ofNat, map_inv₀]
    field_simp
    ring
  rw [hJw, hD.mul, hD.ofNat, hD.add, hD.mul, hΦ, hs.deriv_r]
  have k1 : ∀ X : K, X / (-(w * x) / 2) * (2 * w * x) = -4 * X := fun X => by
    field_simp
    ring
  have k2 : ∀ X Y Z : K, X * (Y / (-(w * x) / 2)) * Z * (2 * w * x) = -4 * (X * Y * Z) :=
    fun X Y Z => by
      field_simp
      ring
  rw [k1, k2]
  linear_combination (-64 * D (m - I * w⁻¹) * ((x ^ 2 + y ^ 2) * D h)) * hI

end QS.PeriodicMoment
