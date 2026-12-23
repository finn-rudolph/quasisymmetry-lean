module

public import QS.Proofs.ZeroMomentCore
import QS.Lib.FrenetCross
import QS.Proofs.ZeroMomentFrenet
import QS.Proofs.ZeroMomentFrame
import QS.Proofs.AngularDefectCurrent
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The shear closes up over one turn.

Take the solution `ξ` of the variational equation with `ξ(0) = N(0)` from the identity linear
return of `PrimitiveRanks`. Its normal components `a₁ = ⟨ξ, N⟩`, `b₁ = ⟨ξ, L⟩` satisfy
`a₁' = -x a₁` and `b₁' = -2y a₁ + x b₁` by `frame_core` and the Frenet equations, so
`u = k a₁ = k(0)` is constant and `(b₁/k)' = -k(0)·2y/w`. Return modulo `B` gives
`b₁(P) = b₁(0) = 0`, hence `∫₀ᴾ 2y/w = 0`. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff
open Set

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {A₀ Ψ₀ σ : ℝ}

/-- `DB(T) = kN` along the core. -/
theorem fderiv_field_tangent (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
    (hη : IsAxisParam Γ B η P) (l : ℝ) :
    fderiv ℝ B (η l) (deriv η l) = Frenet.curvature η l • Frenet.normal η l := by
  have hx := H.subset (hη.mem l)
  have h := (H.equilibrium.differentiableAt_field hx).hasFDerivAt.comp_hasDerivAt l
    (hη.hasDerivAt l)
  have hT : deriv η = B ∘ η := funext hη.velocity
  rw [← Frenet3.deriv_deriv_eq (H.curvature_pos hη) l, hT, h.deriv]
  rfl

/-- `∫₀ᴾ 2y/w = 0`. -/
theorem shear_closes (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
    (hη : IsAxisParam Γ B η P) {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam) :
    ∫ l in (0 : ℝ)..P, 2 * yf η lam l / wf η l = 0 := by
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  obtain ⟨ξ, hξ0, hξ, c, hξP⟩ := H.zeroRank.linear_return η P hη.curve hη.range hη.velocity
    (Frenet.normal η 0)
  set k := Frenet.curvature η with hk_def
  set N := Frenet.normal η with hN_def
  set L := Frenet.binormal η with hL_def
  set τ := Frenet.torsion η with hτ_def
  set a₁ : ℝ → ℝ := fun t => inner ℝ (ξ t) (N t) with ha₁
  set b₁ : ℝ → ℝ := fun t => inner ℝ (ξ t) (L t) with hb₁
  have hNN : ∀ t, inner ℝ (N t) (N t) = 1 := fun t => by
    rw [real_inner_self_eq_norm_sq, Frenet3.norm_normal hk t, one_pow]
  have hNL : ∀ t, inner ℝ (N t) (L t) = 0 := Frenet3.inner_normal_binormal
  have hdec : ∀ t, ξ t = inner ℝ (ξ t) (deriv η t) • deriv η t + a₁ t • N t + b₁ t • L t :=
    fun t => eq_frame_sum (hu t) (Frenet3.norm_normal hk t) (Frenet3.inner_tangent_normal hs hu hk t)
      (ξ t)
  have hDB : ∀ t, fderiv ℝ B (η t) (ξ t) =
      inner ℝ (ξ t) (deriv η t) • (k t • N t) + a₁ t • fderiv ℝ B (η t) (N t) +
        b₁ t • fderiv ℝ B (η t) (L t) := fun t => by
    conv_lhs => rw [hdec t]
    rw [map_add, map_add, map_smul, map_smul, map_smul, fderiv_field_tangent H hη t]
  have hDN : ∀ t, inner ℝ (fderiv ℝ B (η t) (ξ t)) (N t) =
      inner ℝ (ξ t) (deriv η t) * k t - xf η t * a₁ t - τ t * b₁ t := fun t => by
    obtain ⟨f1, -, f3, -⟩ := frame_core H hη hlam t
    rw [hDB t, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, hNN, f1, f3]
    ring
  have hDL : ∀ t, inner ℝ (fderiv ℝ B (η t) (ξ t)) (L t) =
      a₁ t * (lam - τ t) + b₁ t * xf η t := fun t => by
    obtain ⟨-, f2, -, f4⟩ := frame_core H hη hlam t
    rw [hDB t, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, hNL, f2, f4]
    ring
  have ha : ∀ t, HasDerivAt a₁ (-(xf η t) * a₁ t) t := fun t => by
    have h := (hξ t).inner ℝ (Frenet3.hasDerivAt_normal hs hu hk t)
    convert h using 1
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hDN t]
    ring
  have hb : ∀ t, HasDerivAt b₁ (-2 * yf η lam t * a₁ t + xf η t * b₁ t) t := fun t => by
    have h := (hξ t).inner ℝ (Frenet3.hasDerivAt_binormal hs hu hk t)
    convert h using 1
    rw [real_inner_smul_right, hDL t]
    simp only [yf, ha₁]
    ring
  have hkd : ∀ t, HasDerivAt k (deriv k t) t := fun t =>
    ((contDiff_curvature hs hk).differentiable (by simp) t).hasDerivAt
  have hu' : ∀ t, HasDerivAt (fun t => k t * a₁ t) 0 t := fun t => by
    have h := (hkd t).mul (ha t)
    convert h using 1
    simp only [xf, ← hk_def]
    field_simp [(hk t).ne']
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hu' t).differentiableAt)
    (fun t => (hu' t).deriv)
  have ha0 : a₁ 0 = 1 := by
    simp only [ha₁, hξ0]
    exact hNN 0
  have hku : ∀ t, k t * a₁ t = k 0 := fun t => by
    rw [hconst t 0, ha0, mul_one]
  have hq : ∀ t, HasDerivAt (fun t => b₁ t / k t) (-(k 0) * (2 * yf η lam t / wf η t)) t :=
    fun t => by
    have h := (hb t).div (hkd t) (hk t).ne'
    convert h using 1
    rw [← hku t]
    simp only [xf, wf, ← hk_def]
    field_simp [(hk t).ne']
    ring
  have hg : Continuous (fun t => -(k 0) * (2 * yf η lam t / wf η t)) :=
    continuous_const.mul ((continuous_const.mul (contDiff_yf hs hk lam).continuous).div
      (contDiff_wf hs hk).continuous fun t => (pow_pos (hk t) 2).ne')
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hq t)
    (hg.intervalIntegrable 0 P)
  rw [intervalIntegral.integral_const_mul] at hint
  have hq0 : b₁ 0 / k 0 = 0 := by
    simp only [hb₁, hξ0, hNL 0, zero_div]
  have hqP : b₁ P / k P = 0 := by
    have hLP : L P = L 0 := by
      have := periodic_binormal hη.curve.periodic 0
      rwa [zero_add] at this
    have hξP' : ξ P = N 0 + c • B (η 0) := sub_eq_iff_eq_add'.1 hξP
    have hTL : inner ℝ (B (η 0)) (L 0) = 0 := by
      rw [← hη.velocity 0, real_inner_comm]
      exact Frenet3.inner_binormal_tangent 0
    simp only [hb₁, hLP, hξP', inner_add_left, real_inner_smul_left, hNL 0, hTL]
    simp
  rw [hqP, hq0, sub_zero] at hint
  have hk0 := (hk 0).ne'
  have : (∫ l in (0 : ℝ)..P, 2 * yf η lam l / wf η l) * k 0 = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_right hk0

end QS.ZeroMoment
