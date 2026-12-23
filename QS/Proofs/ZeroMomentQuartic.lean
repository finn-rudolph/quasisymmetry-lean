module

public import QS.Proofs.ZeroMomentCore
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import QS.Proofs.PrimitiveRankCubic
import QS.Proofs.ZeroMomentFrenet
import QS.Proofs.ZeroMomentFrame
import QS.Proofs.ZeroMomentReturn
import QS.Proofs.ZeroMomentJets
import QS.Proofs.ZeroMomentJetTransport
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The transported quartic.

For a solution `ξ` of the variational equation along the core, `a = ⟨ξ, N⟩`, `b = ⟨ξ, L⟩`
satisfy `a' = -x a`, `b' = -2y a + x b` (`variational_frame`, from `frame_core`), so
`u = k a` and `v = b/k + m u` are conserved when `m' = 2y/w`. The diagonal fourth jet of `Ψ` is
constant on `ξ` and ignores the tangent (`ZeroMomentJets`; `dΨ(B) = 0` and the jets of orders
one to three vanish on `Γ` at rank zero). Starting from `ξ(0) = u e₁ + v e₂` with
`e₁ = N(0)/k(0) - k(0) m(0) L(0)`, `e₂ = k(0) L(0)`, the jet at `η l` in the direction
`a₁ N + b₁ L` with `k a₁ = u`, `b₁/k + m u = v` is the binary quartic of the jet at `η 0`. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff
open Set

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {A₀ Ψ₀ σ : ℝ}

namespace Setting

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ)
include H

/-- `dΨ(B) = 0`, since `∇Ψ = B × K`. -/
theorem invariant_primitive : ∀ y ∈ U, fderiv ℝ Ψ y (B y) = 0 := by
  intro y hy
  rw [fderiv_eq_inner_gradient, H.core.extended.primitive.gradient_eq y hy]
  exact inner_cross_self_left _ _

/-- The jets of `Ψ` of orders one to three vanish on the core at rank zero. -/
theorem jets_vanish {x : E3} (hx : x ∈ Γ) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → iteratedFDeriv ℝ j Ψ x = 0 := by
  intro j h1 h3
  interval_cases j
  · rw [← norm_eq_zero, norm_iteratedFDeriv_one, H.core.critical x hx, norm_zero]
  · ext m
    rw [iteratedFDeriv_two_apply,
      PrimitiveRank.hessian_zero_of_rank H.filling H.core H.signature hx]
    rfl
  · exact H.zeroRank.cubic x hx

/-- The third jet of `Ψ`, zero along the core, is stationary along `B` there. -/
theorem cubic_stationary {η : ℝ → E3} {P : ℝ} (hη : IsAxisParam Γ B η P) (l : ℝ) :
    fderiv ℝ (iteratedFDeriv ℝ 3 Ψ) (η l) (B (η l)) = 0 := by
  have hx := H.subset (hη.mem l)
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 3 Ψ) (η l) :=
    ((H.core.extended.primitive.smooth.contDiffAt (H.equilibrium.isOpen.mem_nhds hx)).iteratedFDeriv_right
      (m := 1) (i := 3) (by simp)).differentiableAt (by simp)
  have h1 := hd.hasFDerivAt.comp_hasDerivAt l (hη.hasDerivAt l)
  have h0 : (iteratedFDeriv ℝ 3 Ψ ∘ η) = fun _ => 0 :=
    funext fun t => H.zeroRank.cubic _ (hη.mem t)
  rw [h0] at h1
  exact h1.unique (hasDerivAt_const l _)

end Setting

/-- Frame components of a solution of the variational equation along the core. -/
theorem variational_frame (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
    (hη : IsAxisParam Γ B η P) {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam)
    {ξ : ℝ → E3} (hξ : ∀ t, HasDerivAt ξ (fderiv ℝ B (η t) (ξ t)) t) (t : ℝ) :
    HasDerivAt (fun t => inner ℝ (ξ t) (Frenet.normal η t))
        (-(xf η t) * inner ℝ (ξ t) (Frenet.normal η t)) t ∧
      HasDerivAt (fun t => inner ℝ (ξ t) (Frenet.binormal η t))
        (-2 * yf η lam t * inner ℝ (ξ t) (Frenet.normal η t) +
          xf η t * inner ℝ (ξ t) (Frenet.binormal η t)) t := by
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  set k := Frenet.curvature η with hk_def
  set N := Frenet.normal η with hN_def
  set L := Frenet.binormal η with hL_def
  set τ := Frenet.torsion η with hτ_def
  have hNN : inner ℝ (N t) (N t) = 1 := by
    rw [real_inner_self_eq_norm_sq, Frenet3.norm_normal hk t, one_pow]
  have hNL : inner ℝ (N t) (L t) = 0 := Frenet3.inner_normal_binormal t
  have hdec : ξ t = inner ℝ (ξ t) (deriv η t) • deriv η t + inner ℝ (ξ t) (N t) • N t +
      inner ℝ (ξ t) (L t) • L t :=
    eq_frame_sum (hu t) (Frenet3.norm_normal hk t) (Frenet3.inner_tangent_normal hs hu hk t)
      (ξ t)
  have hDB : fderiv ℝ B (η t) (ξ t) =
      inner ℝ (ξ t) (deriv η t) • (k t • N t) + inner ℝ (ξ t) (N t) • fderiv ℝ B (η t) (N t) +
        inner ℝ (ξ t) (L t) • fderiv ℝ B (η t) (L t) := by
    conv_lhs => rw [hdec]
    rw [map_add, map_add, map_smul, map_smul, map_smul, fderiv_field_tangent H hη t]
  obtain ⟨f1, f2, f3, f4⟩ := frame_core H hη hlam t
  have hDN : inner ℝ (fderiv ℝ B (η t) (ξ t)) (N t) =
      inner ℝ (ξ t) (deriv η t) * k t - xf η t * inner ℝ (ξ t) (N t) -
        τ t * inner ℝ (ξ t) (L t) := by
    rw [hDB, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, hNN, f1, f3]
    ring
  have hDL : inner ℝ (fderiv ℝ B (η t) (ξ t)) (L t) =
      inner ℝ (ξ t) (N t) * (lam - τ t) + inner ℝ (ξ t) (L t) * xf η t := by
    rw [hDB, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, hNL, f2, f4]
    ring
  refine ⟨?_, ?_⟩
  · have h := (hξ t).inner ℝ (Frenet3.hasDerivAt_normal hs hu hk t)
    convert h using 1
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hDN]
    ring
  · have h := (hξ t).inner ℝ (Frenet3.hasDerivAt_binormal hs hu hk t)
    convert h using 1
    rw [real_inner_smul_right, hDL]
    simp only [yf]
    ring

/-- The quartic of `Ψ` in the transported coordinates `u = k a₁`, `v = b₁/k + m u` has constant
coefficients. -/
theorem exists_quartic (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
    (hη : IsAxisParam Γ B η P) {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam)
    {m : ℝ → ℝ} (hm : ∀ l, HasDerivAt m (2 * yf η lam l / wf η l) l) :
    ∃ a₄ b₄ c₄ d₄ e₄ : ℝ, Moments.HasQuartic Ψ η m a₄ b₄ c₄ d₄ e₄ := by
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  have hU := H.equilibrium.isOpen
  have hΨ := H.core.extended.primitive.smooth
  have hB := H.equilibrium.field_smooth
  have hinv := H.invariant_primitive
  obtain ⟨c₀, c₁, c₂, c₃, c₄, hc⟩ := multilinear_four_quartic (iteratedFDeriv ℝ 4 Ψ (η 0))
    ((Frenet.curvature η 0)⁻¹ • Frenet.normal η 0 -
      (Frenet.curvature η 0 * m 0) • Frenet.binormal η 0)
    (Frenet.curvature η 0 • Frenet.binormal η 0)
  refine ⟨c₄ / 24, c₃ / 96, c₂ / 144, c₁ / 96, c₀ / 24, fun l a₁ b₁ => ?_⟩
  dsimp only
  set k := Frenet.curvature η with hk_def
  set N := Frenet.normal η with hN_def
  set L := Frenet.binormal η with hL_def
  set u := k l * a₁ with hu_def
  set v := b₁ / k l + m l * u with hv_def
  have hNN : ∀ t, inner ℝ (N t) (N t) = 1 := fun t => by
    rw [real_inner_self_eq_norm_sq, Frenet3.norm_normal hk t, one_pow]
  have hLL : ∀ t, inner ℝ (L t) (L t) = 1 := fun t => by
    rw [real_inner_self_eq_norm_sq, Frenet3.norm_binormal hs hu hk t, one_pow]
  have hNL : ∀ t, inner ℝ (N t) (L t) = 0 := Frenet3.inner_normal_binormal
  have hLN : ∀ t, inner ℝ (L t) (N t) = 0 := fun t => by
    rw [real_inner_comm]
    exact hNL t
  obtain ⟨ξ, hξ0, hξ, -⟩ := H.zeroRank.linear_return η P hη.curve hη.range hη.velocity
    (u • ((k 0)⁻¹ • N 0 - (k 0 * m 0) • L 0) + v • (k 0 • L 0))
  set a' : ℝ → ℝ := fun t => inner ℝ (ξ t) (N t) with ha'
  set b' : ℝ → ℝ := fun t => inner ℝ (ξ t) (L t) with hb'
  have hA : ∀ t, HasDerivAt a' (-(xf η t) * a' t) t := fun t =>
    (variational_frame H hη hlam hξ t).1
  have hBd : ∀ t, HasDerivAt b' (-2 * yf η lam t * a' t + xf η t * b' t) t := fun t =>
    (variational_frame H hη hlam hξ t).2
  have hkd : ∀ t, HasDerivAt k (deriv k t) t := fun t =>
    ((contDiff_curvature hs hk).differentiable (by simp) t).hasDerivAt
  have hu' : ∀ t, HasDerivAt (fun t => k t * a' t) 0 t := fun t => by
    have h := (hkd t).mul (hA t)
    convert h using 1
    simp only [xf, ← hk_def]
    field_simp [(hk t).ne']
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hu' t).differentiableAt)
    (fun t => (hu' t).deriv)
  have ha0 : a' 0 = u / k 0 := by
    simp only [ha', hξ0, inner_add_left, inner_sub_left, real_inner_smul_left, hNN 0, hLN 0]
    field_simp [(hk 0).ne']
    ring
  have hku : ∀ t, k t * a' t = u := fun t => by
    rw [hconst t 0, ha0]
    field_simp [(hk 0).ne']
  have hv' : ∀ t, HasDerivAt (fun t => b' t / k t + m t * (k t * a' t)) 0 t := fun t => by
    have h := ((hBd t).div (hkd t) (hk t).ne').add ((hm t).mul (hu' t))
    convert h using 1
    simp only [xf, wf, ← hk_def]
    field_simp [(hk t).ne']
    ring
  have hconst' := is_const_of_deriv_eq_zero (fun t => (hv' t).differentiableAt)
    (fun t => (hv' t).deriv)
  have hb0 : b' 0 = k 0 * (v - m 0 * u) := by
    simp only [hb', hξ0, inner_add_left, inner_sub_left, real_inner_smul_left, hNL 0, hLL 0]
    ring
  have hal : a' l = a₁ := by
    have h := hku l
    rw [hu_def] at h
    exact mul_left_cancel₀ (hk l).ne' h
  have hbl : b' l = b₁ := by
    have h := hconst' l 0
    simp only [hku, hb0] at h
    have h0 : k 0 * (v - m 0 * u) / k 0 + m 0 * u = v := by
      field_simp [(hk 0).ne']
      ring
    rw [h0, hv_def] at h
    have h' : b' l / k l = b₁ / k l := by linarith
    field_simp [(hk l).ne'] at h'
    exact h'
  -- the variational vector at `l` is the given direction modulo the tangent
  have hdec : ξ l = inner ℝ (ξ l) (deriv η l) • B (η l) + (a₁ • N l + b₁ • L l) := by
    have h := eq_frame_sum (hu l) (Frenet3.norm_normal hk l)
      (Frenet3.inner_tangent_normal hs hu hk l) (ξ l)
    rw [← hη.velocity l, ← add_assoc, ← hal, ← hbl]
    exact h
  -- the diagonal jet is transported
  have hQ : ∀ t, HasDerivAt (fun t => iteratedFDeriv ℝ 4 Ψ (η t) (fun _ => ξ t)) 0 t :=
    fun t => hasDerivAt_iteratedFDeriv_four_variational hU hΨ hB hinv
      (H.subset (hη.mem t)) (H.jets_vanish (hη.mem t)) (hη.hasDerivAt t) (hξ t)
  have hQc := is_const_of_deriv_eq_zero (fun t => (hQ t).differentiableAt)
    (fun t => (hQ t).deriv)
  have htan := iteratedFDeriv_four_add_field hU hΨ hB hinv (H.subset (hη.mem l))
    (H.jets_vanish (hη.mem l)) (H.cubic_stationary hη l) (inner ℝ (ξ l) (deriv η l))
    (a₁ • N l + b₁ • L l)
  rw [← htan, ← hdec, hQc l 0, hξ0, hc u v]
  ring

end QS.ZeroMoment
