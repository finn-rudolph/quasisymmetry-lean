module

public import QS.Proofs.CoreZeroScale
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The transverse crossing controls (N + iL)α. This avoids a scalar Hessian calculation. -/

public section

namespace QS.CoreZero

open Filter Asymptotics Scale

variable {a s n z F H W U V J : Scalar}

/-- First-order transverse compatibility at (N,L) from the undifferentiated
polynomial form of closedness. The data are normalized by χ(x) = 1. -/
theorem transverse_crossing
    (ha : a =O[atTop] (1 : Scalar)) (hne : ∀ᶠ j in atTop, a j ≠ 0)
    (hn : n =O[atTop] (1 : Scalar)) (hz : z =O[atTop] (1 : Scalar))
    (hf : F =O[atTop] (1 : Scalar)) (hf0 : (1 : Scalar) =O[atTop] F)
    (hh : H =O[atTop] (1 : Scalar))
    (hi : (H - (fun _ : ℕ => Complex.I) * F) =O[atTop] a)
    (hw : W =O[atTop] (1 : Scalar))
    (hu : U =O[atTop] (a * a)) (hv : V =O[atTop] (a * a))
    (hj : J =O[atTop] (1 : Scalar))
    (eq : a * (a * W - 2 * n * H + 2 * z * F) =
      (F + 2 * a * n) * V - (H + 2 * a * z) * U - a * a * J) :
    (n + (fun _ : ℕ => Complex.I) * z) =O[atTop] a := by
  let i : Scalar := fun _ => Complex.I
  have r : (a * W - 2 * n * H + 2 * z * F) =O[atTop] a := by
    apply Scale.cancel hne
    rw [mul_comm _ a, eq]
    exact Scale.sub (Scale.sub (left (Scale.add hf (left (double ha) hn)) hv)
      (left (Scale.add hh (left (double ha) hz)) hu))
      (right (Scale.refl _) hj)
  have ii : i * i = -1 := by
    funext j
    exact Complex.I_mul_I
  have e : (2 * (i * (F * (n + i * z)))) =O[atTop] a := by
    have h := Scale.sub (Scale.sub (right (Scale.refl a) hw) (left (double hn) hi)) r
    change (a * W - 2 * n * (H - i * F) - _) =O[atTop] a at h
    convert h using 1
    linear_combination 2 * F * z * ii
  have e2 : (1 : Scalar) =O[atTop] (2 : Scalar) := by
    apply IsBigO.of_bound' (Eventually.of_forall _)
    intro j
    change ‖(1 : ℂ)‖ ≤ ‖(2 : ℂ)‖
    norm_num
  exact (unscale hf0).trans ((i_le _).trans ((unscale e2).trans e))

/-- The two contractions recover both derivatives without a loss. -/
theorem transverse_slots
    (h : (n + (fun _ : ℕ => Complex.I) * z) =O[atTop] s)
    (hs : s =O[atTop] (n - (fun _ : ℕ => Complex.I) * z)) :
    n =O[atTop] (n - (fun _ : ℕ => Complex.I) * z) ∧
    z =O[atTop] (n - (fun _ : ℕ => Complex.I) * z) := by
  let i : Scalar := fun _ => Complex.I
  have e2 : (1 : Scalar) =O[atTop] (2 : Scalar) := by
    apply IsBigO.of_bound' (Eventually.of_forall _)
    intro j
    change ‖(1 : ℂ)‖ ≤ ‖(2 : ℂ)‖
    norm_num
  have hn := Scale.add (h.trans hs) (Scale.refl (n - i * z))
  have hz := Scale.sub (h.trans hs) (Scale.refl (n - i * z))
  change (n + i * z + (n - i * z)) =O[atTop] _ at hn
  change (n + i * z - (n - i * z)) =O[atTop] _ at hz
  rw [show n + i * z + (n - i * z) = 2 * n by ring] at hn
  rw [show n + i * z - (n - i * z) = 2 * (i * z) by ring] at hz
  exact ⟨(unscale e2).trans hn, (i_le z).trans ((unscale e2).trans hz)⟩

end QS.CoreZero
