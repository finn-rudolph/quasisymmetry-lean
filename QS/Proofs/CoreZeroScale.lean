module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Elementary estimates on a sequence of orbits. All contractions, including real scales, are
viewed in ℂ, so multiplication is pointwise and the implicit constants are independent of the
shear. The cancellation lemmas state their nonvanishing hypotheses explicitly. -/

@[expose] public section

namespace QS.CoreZero

open Asymptotics Filter

/-- Sequences of scalar values or of fixed directional derivatives. -/
abbrev Scalar := ℕ → ℂ

namespace Scale

variable {u v w t : Scalar}

theorem refl (u : Scalar) : u =O[atTop] u := isBigO_refl _ _

theorem add (hu : u =O[atTop] t) (hv : v =O[atTop] t) : (u + v) =O[atTop] t :=
  hu.add hv

theorem sub (hu : u =O[atTop] t) (hv : v =O[atTop] t) : (u - v) =O[atTop] t :=
  hu.sub hv

theorem mul (hu : u =O[atTop] v) (hw : w =O[atTop] t) : (u * w) =O[atTop] (v * t) :=
  hu.mul hw

theorem left (hu : u =O[atTop] (1 : Scalar)) (hw : w =O[atTop] t) : (u * w) =O[atTop] t := by
  simpa only [one_mul] using mul hu hw

theorem right (hu : u =O[atTop] v) (hw : w =O[atTop] (1 : Scalar)) : (u * w) =O[atTop] v := by
  simpa only [mul_one] using mul hu hw

theorem double (hu : u =O[atTop] t) : (2 * u) =O[atTop] t := by
  rw [two_mul]
  exact add hu hu

theorem absorb (hu : (u - v) =o[atTop] u) : u =O[atTop] v := by
  have h : u =O[atTop] (u - (u - v)) := hu.right_isBigO_sub
  simpa only [sub_sub_cancel] using h

theorem small_cancel (hw : ∀ᶠ n in atTop, w n ≠ 0)
    (h : (u * w) =o[atTop] (v * w)) : u =o[atTop] v := by
  refine IsLittleO.of_bound fun c hc => ?_
  filter_upwards [h.bound hc, hw] with n hn hnw
  simp only [Pi.mul_apply, norm_mul, ← mul_assoc] at hn
  exact le_of_mul_le_mul_right hn (norm_pos_iff.mpr hnw)

theorem cancel (hw : ∀ᶠ n in atTop, w n ≠ 0)
    (h : (u * w) =O[atTop] (v * w)) : u =O[atTop] v := by
  obtain ⟨c, hc⟩ := h.bound
  refine IsBigO.of_bound c ?_
  filter_upwards [hc, hw] with n hn hnw
  simp only [Pi.mul_apply, norm_mul, ← mul_assoc] at hn
  exact le_of_mul_le_mul_right hn (norm_pos_iff.mpr hnw)

theorem ne_of_bound (hu : ∀ᶠ n in atTop, u n ≠ 0) (h : u =O[atTop] v) :
    ∀ᶠ n in atTop, v n ≠ 0 := by
  obtain ⟨_, hc⟩ := h.bound
  filter_upwards [hu, hc] with n hn he hv
  rw [hv, norm_zero, mul_zero] at he
  exact (norm_pos_iff.mpr hn).not_ge he

theorem impossible (hu : ∀ᶠ n in atTop, u n ≠ 0) (h : u =o[atTop] u) : False := by
  obtain ⟨n, hn, he⟩ := (hu.and (h.bound (show (0 : ℝ) < 1/2 by norm_num))).exists
  linarith [norm_pos_iff.mpr hn]

/-- Multiplying by i is an isometry. -/
theorem imag (hu : u =O[atTop] t) : ((fun _ : ℕ => Complex.I) * u) =O[atTop] t := by
  refine IsBigO.trans (g := u) (IsBigO.of_bound' ?_) hu
  exact Eventually.of_forall fun n => by simp

theorem i_le (u : Scalar) : u =O[atTop] ((fun _ : ℕ => Complex.I) * u) := by
  exact IsBigO.of_bound' (Eventually.of_forall fun n => by simp)

theorem unscale (hu : (1 : Scalar) =O[atTop] u) : w =O[atTop] (u * w) := by
  simpa only [one_mul] using mul hu (refl w)

end Scale

end QS.CoreZero
