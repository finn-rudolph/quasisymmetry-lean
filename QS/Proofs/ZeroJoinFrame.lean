module

public import QS.Proofs.ZeroJoinSlab
public import QS.Proofs.ZeroJoinEstimates
import QS.Lib.FrenetCross
import QS.Proofs.ZeroJoinTorus
import QS.Proofs.PropagateFlow
import QS.Proofs.ZeroJoinMean
import QS.Proofs.ZeroJoinReference
import Mathlib.Analysis.Calculus.MeanValue
import QS.Lib.Vector3
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Module

/-! `ZeroPairingJoin` (`statements/ZeroPairingJoin.md`). Modes in a rotation-equivariant
frame. Write `v = aT + dN + uR` in the rotation-invariant frame and work with the
scalar modes of `a, d, u`. If `W(Rot_φ x) = Q_φ W(x)` along the orbit, the rotating pullback of
`f W` is `f(Rot_φ x) W(x)`, so the Cartesian modes of `f₁W₁ + f₂W₂ + f₃W₃` at `x` are
`Σ (f_k)_n W_k(x)` (`azimuthalMode_frame`). Equivariance holds for `R`, for gradients of
rotation-invariant functions (`gradient_equivariant`), in particular `∇ψ` on every collar, and
is preserved by invariant scalar factors and by cross products (`Q_φ(a × b) = Q_φa × Q_φb`). So
the frame `E = R/ρ`, `N = ∇ψ/|∇ψ|`, `T = E × N` is equivariant on the collar. The transfer to
`azimuthalMode` is used in both the fixed and high frequency bounds. -/

public section

namespace QS

open Real

/-- `Q_{-φ} Q_φ = id`. -/
theorem rotateVector_neg_rotateVector {e : E3} (he : ‖e‖ = 1) (φ : ℝ) (w : E3) :
    rotateVector e (-φ) (rotateVector e φ w) = w := by
  have h := rotatePoint_add he 0 (-φ) φ w
  simp only [neg_add_cancel, rotatePoint_zero] at h
  simpa [rotatePoint] using h.symm

theorem rotateVector_smul (e : E3) (φ c : ℝ) (y : E3) :
    rotateVector e φ (c • y) = c • rotateVector e φ y := by
  simp only [rotateVector, cross_smul_right', inner_smul_left, RCLike.conj_to_real]
  module

theorem rotateVector_add (e : E3) (φ : ℝ) (y z : E3) :
    rotateVector e φ (y + z) = rotateVector e φ y + rotateVector e φ z := by
  simp only [rotateVector, cross_add_right', inner_add_left]
  module

/-- A field equivariant along the rotation orbit of `x`. -/
@[expose] def IsEquivariantAlong (o e : E3) (W : E3 → E3) (x : E3) : Prop :=
  ∀ φ, W (rotatePoint o e φ x) = rotateVector e φ (W x)

/-- Fourier coefficients over `[0, 2π]` are additive on continuous functions. -/
theorem fourierCoeffOn_add_of_continuous {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (n : ℤ) :
    fourierCoeffOn two_pi_pos (fun φ => f φ + g φ) n =
      fourierCoeffOn two_pi_pos f n + fourierCoeffOn two_pi_pos g n := by
  have hc : Continuous fun φ : ℝ => fourier (-n) (φ : AddCircle (2 * π - 0)) :=
    (fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)
  have i1 : IntervalIntegrable (fun φ : ℝ => fourier (-n) (φ : AddCircle (2 * π - 0)) • f φ)
      MeasureTheory.volume 0 (2 * π) := (hc.smul hf).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun φ : ℝ => fourier (-n) (φ : AddCircle (2 * π - 0)) • g φ)
      MeasureTheory.volume 0 (2 * π) := (hc.smul hg).intervalIntegrable _ _
  simp only [fourierCoeffOn_eq_integral, smul_add]
  rw [intervalIntegral.integral_add i1 i2, smul_add]

/-- Three-term linearity of the coefficients on continuous functions. -/
theorem fourierCoeffOn_add3 {g₁ g₂ g₃ : ℝ → ℂ} (k₁ : Continuous g₁) (k₂ : Continuous g₂)
    (k₃ : Continuous g₃) (a₁ a₂ a₃ : ℂ) (n : ℤ) :
    fourierCoeffOn two_pi_pos (fun φ => a₁ * g₁ φ + a₂ * g₂ φ + a₃ * g₃ φ) n =
      a₁ * fourierCoeffOn two_pi_pos g₁ n + a₂ * fourierCoeffOn two_pi_pos g₂ n +
        a₃ * fourierCoeffOn two_pi_pos g₃ n := by
  have m₁ : Continuous fun φ => a₁ * g₁ φ := continuous_const.mul k₁
  have m₂ : Continuous fun φ => a₂ * g₂ φ := continuous_const.mul k₂
  have m₃ : Continuous fun φ => a₃ * g₃ φ := continuous_const.mul k₃
  have e1 := fourierCoeffOn_add_of_continuous (f := fun φ => a₁ * g₁ φ + a₂ * g₂ φ)
    (g := fun φ => a₃ * g₃ φ) (m₁.add m₂) m₃ n
  have e2 := fourierCoeffOn_add_of_continuous (f := fun φ => a₁ * g₁ φ)
    (g := fun φ => a₂ * g₂ φ) m₁ m₂ n
  beta_reduce at e1 e2
  rw [e1, e2, fourierCoeffOn.const_mul, fourierCoeffOn.const_mul, fourierCoeffOn.const_mul]

/-- **Modes in an equivariant frame.** If `W₁, W₂, W₃` are equivariant along the orbit of `x`
and `f₁, f₂, f₃` are continuous along it, then the Cartesian modes of `f₁W₁ + f₂W₂ + f₃W₃` at
`x` are `Σ_k W_k(x)_i (f_k)_n`, where `(f_k)_n` is the `n`-th coefficient of
`φ ↦ f_k(Rot_φ x)`. -/
theorem azimuthalMode_frame {o e : E3} (he : ‖e‖ = 1) {x : E3} {W₁ W₂ W₃ : E3 → E3}
    (h₁ : IsEquivariantAlong o e W₁ x) (h₂ : IsEquivariantAlong o e W₂ x)
    (h₃ : IsEquivariantAlong o e W₃ x) {f₁ f₂ f₃ : E3 → ℝ}
    (c₁ : Continuous fun φ => f₁ (rotatePoint o e φ x))
    (c₂ : Continuous fun φ => f₂ (rotatePoint o e φ x))
    (c₃ : Continuous fun φ => f₃ (rotatePoint o e φ x)) (i : Fin 3) (n : ℤ) :
    azimuthalMode o e (fun y => f₁ y • W₁ y + f₂ y • W₂ y + f₃ y • W₃ y) x i n =
      (W₁ x i : ℂ) * fourierCoeffOn two_pi_pos (fun φ => (f₁ (rotatePoint o e φ x) : ℂ)) n +
      (W₂ x i : ℂ) * fourierCoeffOn two_pi_pos (fun φ => (f₂ (rotatePoint o e φ x) : ℂ)) n +
      (W₃ x i : ℂ) * fourierCoeffOn two_pi_pos (fun φ => (f₃ (rotatePoint o e φ x) : ℂ)) n := by
  have hpb : ∀ φ, rotatingPullback o e (fun y => f₁ y • W₁ y + f₂ y • W₂ y + f₃ y • W₃ y) x φ =
      f₁ (rotatePoint o e φ x) • W₁ x + f₂ (rotatePoint o e φ x) • W₂ x +
        f₃ (rotatePoint o e φ x) • W₃ x := by
    intro φ
    simp only [rotatingPullback, h₁ φ, h₂ φ, h₃ φ, rotateVector_add, rotateVector_smul,
      rotateVector_neg_rotateVector he]
  have hfun : (fun φ => ((rotatingPullback o e
      (fun y => f₁ y • W₁ y + f₂ y • W₂ y + f₃ y • W₃ y) x φ i : ℝ) : ℂ)) =
      fun φ => ((W₁ x i : ℂ) * (f₁ (rotatePoint o e φ x) : ℂ) +
        (W₂ x i : ℂ) * (f₂ (rotatePoint o e φ x) : ℂ)) +
        (W₃ x i : ℂ) * (f₃ (rotatePoint o e φ x) : ℂ) := by
    funext φ
    rw [hpb]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [azimuthalMode, hfun]
  exact fourierCoeffOn_add3 (Complex.continuous_ofReal.comp c₁)
    (Complex.continuous_ofReal.comp c₂) (Complex.continuous_ofReal.comp c₃) _ _ _ n

private theorem inner_cross_add_inner_cross' (e u w : E3) :
    inner ℝ (cross e u) w + inner ℝ u (cross e w) = 0 := by
  simp only [inner_eq_coords, cross_coord0, cross_coord1, cross_coord2]
  ring

/-- `Q_φ` commutes with `e ×`. -/
theorem rotateVector_cross_left (e : E3) (φ : ℝ) (y : E3) :
    rotateVector e φ (cross e y) = cross e (rotateVector e φ y) := by
  apply eq_of_coords <;>
    simp only [rotateVector, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross_coord0,
      cross_coord1, cross_coord2, inner_eq_coords] <;> ring

/-- **`R` is equivariant** along every orbit. -/
theorem rotationField_equivariant (o e x : E3) : IsEquivariantAlong o e (rotationField o e) x := by
  intro φ
  simp only [rotationField, rotatePoint, add_sub_cancel_left, rotateVector_cross_left]

/-- `Q_φ` is orthogonal: `⟨Q_φ a, b⟩ = ⟨a, Q_{-φ} b⟩`. -/
theorem inner_rotateVector_left (e : E3) (φ : ℝ) (y z : E3) :
    inner ℝ (rotateVector e φ y) z = inner ℝ y (rotateVector e (-φ) z) := by
  simp only [rotateVector, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, Real.cos_neg, Real.sin_neg, neg_smul, inner_neg_right]
  have h := inner_cross_add_inner_cross' e y z
  linear_combination Real.sin φ * h + (1 - Real.cos φ) * inner ℝ y e * real_inner_comm z e

/-- **Gradients of rotation-invariant functions are equivariant.** -/
theorem gradient_equivariant {o e : E3} (he : ‖e‖ = 1) {ψ : E3 → ℝ} {x : E3} {φ : ℝ}
    (hinv : ∀ y, ψ (rotatePoint o e φ y) = ψ y) (hd : DifferentiableAt ℝ ψ (rotatePoint o e φ x)) :
    gradient ψ (rotatePoint o e φ x) = rotateVector e φ (gradient ψ x) := by
  have hcomp : (fun y => ψ (rotatePoint o e φ y)) = ψ := funext hinv
  have hchain := hd.hasFDerivAt.comp x (hasFDerivAt_rotatePoint o e φ x)
  have hfd : fderiv ℝ ψ x = (fderiv ℝ ψ (rotatePoint o e φ x)).comp (rotateCLM e φ) := by
    have h2 := hchain.fderiv
    have h3 : (ψ ∘ rotatePoint o e φ) = ψ := hcomp
    rw [h3] at h2
    exact h2
  refine ext_inner_right ℝ fun z => ?_
  have h1 := congrArg (fun L => L (rotateVector e (-φ) z)) hfd
  simp only [ContinuousLinearMap.comp_apply, rotateCLM_apply] at h1
  have hzz : rotateVector e φ (rotateVector e (-φ) z) = z := by
    simpa using rotateVector_neg_rotateVector he (-φ) z
  rw [hzz, fderiv_eq_inner_gradient, fderiv_eq_inner_gradient] at h1
  rw [← h1, inner_rotateVector_left]

/-- The Jacobi identity for `e ×`. -/
private theorem cross_jacobi (e A B : E3) :
    cross e (cross A B) = cross A (cross e B) + cross (cross e A) B := by
  apply eq_of_coords <;>
    simp only [PiLp.add_apply, cross_coord0, cross_coord1, cross_coord2] <;> ring

private theorem hasDerivAt_rotateVector_angle {e : E3} (he : ‖e‖ = 1) (y : E3) (φ : ℝ) :
    HasDerivAt (fun w => rotateVector e w y) (cross e (rotateVector e φ y)) φ := by
  have h := hasDerivAt_rotatePoint (o := 0) he y φ
  simpa [rotatePoint, rotationField] using h

private theorem rotateVector_zero_vec (e : E3) (φ : ℝ) : rotateVector e φ 0 = 0 := by
  simpa using rotateVector_smul e φ 0 0

/-- **`Q_φ` preserves cross products** (for unit `e`). -/
theorem rotateVector_cross {e : E3} (he : ‖e‖ = 1) (φ : ℝ) (a b : E3) :
    rotateVector e φ (cross a b) = cross (rotateVector e φ a) (rotateVector e φ b) := by
  set G : ℝ → E3 := fun w => cross (rotateVector e w a) (rotateVector e w b) with hG
  have hGd : ∀ w, HasDerivAt G (cross e (G w)) w := by
    intro w
    have h := hasDerivAt_cross (hasDerivAt_rotateVector_angle he a w)
      (hasDerivAt_rotateVector_angle he b w)
    refine h.congr_deriv ?_
    simp only [hG]
    exact (cross_jacobi e _ _).symm
  have hFd : ∀ w, HasDerivAt (fun w => rotateVector e (-w) (G w)) 0 w := by
    intro w
    have h := hasDerivAt_rotateVector_neg he (hGd w)
    rw [sub_self, rotateVector_zero_vec] at h
    exact h
  have hconst := is_const_of_deriv_eq_zero (fun w => (hFd w).differentiableAt)
    (fun w => (hFd w).deriv) φ 0
  simp only [neg_zero, rotateVector_zero, hG] at hconst
  have := congrArg (rotateVector e φ) hconst
  rw [show rotateVector e φ (rotateVector e (-φ) (G φ)) = G φ by
    simpa using rotateVector_neg_rotateVector he (-φ) (G φ)] at this
  rw [← this]

/-- Equivariance is preserved by cross products. -/
theorem IsEquivariantAlong.cross {o e : E3} (he : ‖e‖ = 1) {W₁ W₂ : E3 → E3} {x : E3}
    (h₁ : IsEquivariantAlong o e W₁ x) (h₂ : IsEquivariantAlong o e W₂ x) :
    IsEquivariantAlong o e (fun y => cross (W₁ y) (W₂ y)) x := fun φ => by
  simp only [h₁ φ, h₂ φ, rotateVector_cross he]

/-- Equivariance is preserved by multiplication with an invariant scalar. -/
theorem IsEquivariantAlong.smul {o e : E3} {W : E3 → E3} {x : E3} {f : E3 → ℝ}
    (hW : IsEquivariantAlong o e W x) (hf : ∀ φ, f (rotatePoint o e φ x) = f x) :
    IsEquivariantAlong o e (fun y => f y • W y) x := fun φ => by
  simp only [hW φ, hf φ, rotateVector_smul]

end QS
