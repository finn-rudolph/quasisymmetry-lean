module

public import QS.Proofs.CoreTraceRellich
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-! Pointwise divergence form of the weighted inequality. The proof avoids a spherical harmonic
expansion. The extra factor exp(s) convexifies the logarithmic weight, allowing arbitrarily
large integers. -/

public section
noncomputable section
namespace QS.CoreTrace.Radial
open CoreVariation
open scoped ContDiff

theorem weight_deriv (n : ℕ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (weight n) (-h n s * weight n s / s) s := by
  have h₁ := (Real.hasDerivAt_exp s).fun_div (hasDerivAt_id' s) hs
  cases n with
  | zero =>
    simp only [weight, pow_zero, Nat.cast_zero, h, zero_mul, neg_zero, zero_div]
    exact hasDerivAt_const _ _
  | succ n =>
    refine (h₁.pow (n+1)).congr_deriv ?_
    simp only [weight, h, Nat.add_sub_cancel, pow_succ]
    field_simp
    ring

theorem lower_deriv (n : ℕ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (lower n)
      (weight n s * ((-h n s - 1) * c n s + s * dc n s) / s ^ 2) s := by
  have h₁ := (weight_deriv n hs).mul (c_at n s)
  refine (h₁.fun_div (hasDerivAt_id' s) hs).congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

variable {f : E3 → ℝ} {x y : E3}

private theorem prod_div {a : ℝ → ℝ} {a' : ℝ}
    (ha : HasDerivAt a a' (radius x y)) {F : Fin 3 → E3 → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (F i)) :
    (∑ i, pd i (fun z => a (radius x z) * F i z) y) =
      2 * a' * (∑ i, coord x i y * F i y) + a (radius x y) * (∑ i, pd i (F i) y) := by
  obtain ⟨hd,hd'⟩ := radial_deriv ha
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [pd_mul hd ((hf i).differentiable (by simp) y), hd', mul_assoc (2 * a')]

/-- The scalar divergence of the weighted vector multiplier. -/
@[expose] def fluxDiv (x : E3) (n : ℕ) (f : E3 → ℝ) (y : E3) : ℝ :=
  ∑ i, pd i (flux x n f i) y

private theorem split_div (n : ℕ) (hf : ContDiff ℝ ∞ f) (hne : y ≠ x) :
    fluxDiv x n f y =
      (∑ i, pd i (fun z => weight n (radius x z) * mainFlux x n f i z) y) +
      (∑ i, pd i (fun z => lower n (radius x z) * endFlux x f i z) y) := by
  have hs := (radius_pos hne).ne'
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    pd_add ((radial_deriv (x := x) (y := y) (weight_deriv n hs)).1.fun_mul
      ((smooth_main x n hf i).differentiable (by simp) y))
      ((radial_deriv (x := x) (y := y) (lower_deriv n hs)).1.fun_mul
        ((smooth_end x hf i).differentiable (by simp) y)) i

private theorem bulk_identity (n s W f L G D : ℝ) (hs : s ≠ 0) :
    s * (2 * (-h n s * W / s) * (2 * (L + d n s * f) * L - s * G) +
        W * (2 * (L + d n s * f) * D + (2 * d n s - 1) * G + 4 * (n - 1) * L * f) +
       (2 * (W * ((-h n s - 1) * c n s + s * dc n s) / s ^ 2) * (s * f ^ 2) +
        (W * c n s / s) * (3 * f ^ 2 + 2 * L * f))) =
    W * bulk n s f L G D := by
  unfold bulk d u
  field_simp
  ring

theorem div_flux (n : ℕ) (hf : ContDiff ℝ ∞ f) (hne : y ≠ x) :
    radius x y * fluxDiv x n f y =
    weight n (radius x y) *
      bulk n (radius x y) (f y) (euler x f y) (gradSq f y) (lap f y) := by
  have hs := (radius_pos hne).ne'
  rw [split_div n hf hne, prod_div (weight_deriv n hs) (smooth_main x n hf),
    prod_div (lower_deriv n hs) (smooth_end x hf), div_main x y n hf, div_end x y hf,
    dot_main, dot_end]
  exact bulk_identity _ _ _ _ _ _ _ hs

theorem carleman {n : ℕ} (hn : 2 ≤ (n : ℝ)) (hf : ContDiff ℝ ∞ f) (hne : y ≠ x)
    (hs : radius x y ≤ 1 / 2) :
    (n : ℝ) * fluxDiv x n f y +
        (radius x y * weight n (radius x y)) * (2 * n * (gradSq f y + f y ^ 2)) ≤
      (radius x y * weight n (radius x y)) * lap f y ^ 2 := by
  have hp := radius_pos hne
  have hw : 0 ≤ weight n (radius x y) := pow_nonneg (div_nonneg (Real.exp_pos _).le hp.le) _
  have he := mul_le_mul_of_nonneg_left
    (bulk_le hn hp.le hs (f y) (euler x f y) (gradSq f y) (lap f y)) hw
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add, mul_left_comm (radius x y) (n : ℝ), div_flux n hf hne]
  linarith only [he]

end QS.CoreTrace.Radial
end
