module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! An integrating factor estimate for the two amplitudes and the absorption inequality needed at
fixed frequency. -/

public section

namespace QS.FlatFixedCases

open Set Real

/-- **The integrating factor**. If `f' = a f + g` and `E' = a E` on `[0, l]` with `E(0) = 1`,
`|E| ≤ B₁`, `|E⁻¹| ≤ B₂` and `|g| ≤ G`, then `|f(t) - E(t) f(0)| ≤ B₁ B₂ G t` on `[0, l]`. -/
theorem integrating_factor {f E a g : ℝ → ℂ} {l B₁ B₂ G : ℝ}
    (hf : ∀ t ∈ Icc 0 l, HasDerivAt f (a t * f t + g t) t)
    (hE : ∀ t ∈ Icc 0 l, HasDerivAt E (a t * E t) t) (hE0 : E 0 = 1)
    (hEne : ∀ t ∈ Icc 0 l, E t ≠ 0) (hB₁ : ∀ t ∈ Icc 0 l, ‖E t‖ ≤ B₁)
    (hB₂ : ∀ t ∈ Icc 0 l, ‖(E t)⁻¹‖ ≤ B₂) (hG : ∀ t ∈ Icc 0 l, ‖g t‖ ≤ G) :
    ∀ t ∈ Icc 0 l, ‖f t - E t * f 0‖ ≤ B₁ * B₂ * G * t := by
  -- `w = f / E` has `w' = g / E`
  have hw : ∀ t ∈ Icc 0 l, HasDerivAt (fun s => f s * (E s)⁻¹) (g t * (E t)⁻¹) t := by
    intro t ht
    have hinv : HasDerivAt (fun s => (E s)⁻¹) (-(a t * E t) / (E t) ^ 2) t :=
      (hE t ht).inv (hEne t ht)
    have h := (hf t ht).mul hinv
    convert h using 1
    field_simp [hEne t ht]
    ring
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 l := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hbound : ∀ s ∈ Ico 0 t, ‖g s * (E s)⁻¹‖ ≤ G * B₂ := by
    intro s hs
    have hs' := hsub (Ico_subset_Icc_self hs)
    rw [norm_mul]
    exact mul_le_mul (hG s hs') (hB₂ s hs') (norm_nonneg _) ((norm_nonneg _).trans (hG s hs'))
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s => f s * (E s)⁻¹) (f' := fun s => g s * (E s)⁻¹)
    (fun s hs => (hw s (hsub hs)).hasDerivWithinAt) hbound t ⟨ht.1, le_rfl⟩
  have hw0 : f 0 * (E 0)⁻¹ = f 0 := by rw [hE0, inv_one, mul_one]
  rw [hw0, sub_zero] at hmv
  have hEt := hEne t ht
  have hid : f t - E t * f 0 = E t * (f t * (E t)⁻¹ - f 0) := by
    field_simp
  rw [hid, norm_mul]
  have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ t ht)
  calc ‖E t‖ * ‖f t * (E t)⁻¹ - f 0‖ ≤ B₁ * (G * B₂ * t) :=
        mul_le_mul (hB₁ t ht) hmv (norm_nonneg _) hB₁0
    _ = B₁ * B₂ * G * t := by ring

/-- **Absorption**. -/
theorem absorb {V c K : ℝ} (hc : c ≤ 1 / 2) (hV : 0 ≤ V) (h : V ≤ c * V + K) : V ≤ 2 * K := by
  nlinarith

end QS.FlatFixedCases

end
