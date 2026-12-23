module

public import QS.Proofs.ZeroMomentCore
public import QS.Proofs.ZeroMomentTraceField
import QS.Proofs.MomentForcingAlgebra
import QS.Proofs.MomentForcingJet
import QS.Proofs.ZeroMomentQuartic
import QS.Proofs.ZeroMomentJets
import QS.Proofs.ZeroMomentBracket
import QS.Proofs.ZeroMomentBracketCubic
import QS.Proofs.ZeroMomentFrame
import QS.Proofs.ZeroMomentFrenet
import QS.Proofs.ZeroMomentTraceCore
import QS.Proofs.ZeroMomentTraceCurrent
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.AxialStrengthAxis
import QS.Proofs.AngularDefectCurrent
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-! The quartic forcing in both zero-rank moment equations.

Notation: `ζ = ⟨D_B B, B⟩ = BF/2`, `A = ⟨B, K⟩`, `D = D⁴Ψ(x)` at a core point `x = η l`,
`(T, N, L)` the Frenet frame of `η` at `l`, `k` its curvature, `w = k²`, `V = kL`,
`W = N/k`, `Z = W - m V`.

* `accel_mul_pairing`: `ζ A = dΨ(Y)` on `U` with `Y = ½ ∇F × B` (`forcingField`), from
  `A·BF = dF(B × ∇Ψ)` (`PrimitiveRank.pairing_mul_strength_deriv`) and the triple product.
* `forcingField_core`: `Y = -V` on `Γ` (`∇F = 2 D_T T` there).
* `fderiv_three_accel_field`: `A₀ D³ζ(x)(a, b, c) = -D⁴Ψ(x)(a, b, c, V)` on `Γ`. Both sides of
  `ζ A = dΨ(Y)` have a factor flat to second order at `x` (`ζ` by `PrimitiveRanks`, `dΨ` by
  rank zero), so only the third derivative of that factor survives (`MomentForcingJet`).
* `fderiv_four_field`: `D⁴Ψ(x)(a, b, c, B) = 0` on `Γ` (`iteratedFDeriv_four_last`).
* `quartic_diag`: `D(uZ + vV)⁴ = 24 Q(u, v)` from `HasQuartic`, for every real `u, v`.
* `fderiv_frameTrace_accel`: the derivative at `η l` along any `v` of the frame sum
  `Σ_u D²ζ(u, u)` (any oriented orthonormal frame `(t, n, t × n)`, the left side of
  `laplacian_accel_field`) is `-(Σ_{u ∈ (T, N, L)} D(v, u, u, V)) / A₀`.
* `quartic_forcing_V`, `quartic_forcing_Z`: along `V` and `Z = W - mV` the derivative
  is `-8 w (p₁ + 2p₂m + p₃(m² + w⁻²))`, resp. `-8 w (p₀ + 2p₁m + p₂(m² + w⁻²))`, with
  `(p₀, p₁, p₂, p₃) = 3/A₀ (b₄, c₄, d₄, e₄)`. Any `m` with `HasQuartic` (the general change of
  frame), any `A₀ > 0`; all five coefficients may vanish. -/

public section

namespace QS.MomentForcing

open scoped ContDiff Topology
open Set Filter
open ZeroMoment

/-- `Y = ½ ∇F × B`: on `U`, `⟨D_B B, B⟩ ⟨B, K⟩ = dΨ(Y)`. -/
@[expose] noncomputable def forcingField (B : E3 → E3) (z : E3) : E3 :=
  (1 / 2 : ℝ) • cross (gradient (strengthSq B) z) (B z)

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {A₀ Ψ₀ σ : ℝ}

section Field

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ)
include H

theorem contDiffOn_forcingField : ContDiffOn ℝ ∞ (forcingField B) U := by
  have hE := H.equilibrium
  show ContDiffOn ℝ ∞ (fun z => (1 / 2 : ℝ) • cross (gradient (strengthSq B) z) (B z)) U
  exact (contDiffOn_cross (contDiffOn_gradient hE.contDiffOn_strengthSq hE.isOpen)
    hE.field_smooth).const_smul (1 / 2 : ℝ)

/-- `ζ A = dΨ(Y)` on `U`: `A·BF = dF(B × ∇Ψ) = ⟨∇F × B, ∇Ψ⟩` and `ζ = BF/2`. -/
theorem accel_mul_pairing {y : E3} (hy : y ∈ U) :
    inner ℝ (fieldAccel B y) (B y) * angularPairing B K y = fderiv ℝ Ψ y (forcingField B y) := by
  have hE := H.equilibrium
  have h := PrimitiveRank.pairing_mul_strength_deriv H.filling H.core hy
  rw [fderiv_eq_inner_gradient, ← inner_cross_eq, real_inner_comm] at h
  rw [inner_fieldAccel_field hE hy, fderiv_eq_inner_gradient, forcingField, inner_smul_right]
  linear_combination h / 2

/-- On the unit-strength core `Y = -V`, since `∇F = 2 D_T T` and `T = B`. -/
theorem forcingField_core {x : E3} (hx : x ∈ Γ) : forcingField B x = -Moments.V B x := by
  rw [forcingField, H.core.axial.gradient_eq x hx, Moments.V,
    IsAxisParam.fieldTangent_eq H.unit hx, cross_smul_left, smul_smul, cross_swap]
  norm_num

/-- `D⁴Ψ` vanishes with `B` in the last slot on the core. -/
theorem fderiv_four_field {x : E3} (hx : x ∈ Γ) (a b c : E3) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ))) x a b c (B x) = 0 := by
  have hE := H.equilibrium
  have h := iteratedFDeriv_four_last hE.isOpen H.core.extended.primitive.smooth hE.field_smooth
    H.invariant_primitive (H.subset hx) (H.jets_vanish hx) ![a, b, c, B x] rfl
  rw [iteratedFDeriv_four_eq] at h
  exact h

/-- `ζ = BF/2` vanishes at core points with its first two derivatives (`PrimitiveRanks`). -/
theorem accel_field_flat {x : E3} (hx : x ∈ Γ) :
    ∀ j : ℕ, j ≤ 2 → iteratedFDeriv ℝ j (fun z => inner ℝ (fieldAccel B z) (B z)) x = 0 := by
  have hz := H.flat_accel_field hx
  intro j hj
  interval_cases j
  · ext m
    rw [iteratedFDeriv_zero_apply, hz.zero]
    rfl
  · ext m
    rw [iteratedFDeriv_one_apply, hz.fderiv_eq]
    rfl
  · ext m
    rw [iteratedFDeriv_two_apply, H.fderiv_fderiv_accel_field hx]
    rfl

/-- The third derivative of `ζ` on the core: `A₀ D³ζ(x)(a, b, c) = -D⁴Ψ(x)(a, b, c, V)`. -/
theorem fderiv_three_accel_field {x : E3} (hx : x ∈ Γ) (a b c : E3) :
    A₀ * fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => inner ℝ (fieldAccel B z) (B z)))) x a b c =
      -fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ))) x a b c (Moments.V B x) := by
  have hE := H.equilibrium
  have hxU := H.subset hx
  have hζ : ContDiffOn ℝ ∞ (fun z => inner ℝ (fieldAccel B z) (B z)) U :=
    (contDiffOn_fieldAccel hE).inner ℝ hE.field_smooth
  have hA : ContDiffOn ℝ ∞ (angularPairing B K) U :=
    hE.field_smooth.inner ℝ H.core.extended.action.generator_smooth
  have hev : (fun y => inner ℝ (fieldAccel B y) (B y) * angularPairing B K y) =ᶠ[𝓝 x]
      fun y => fderiv ℝ Ψ y (forcingField B y) := by
    filter_upwards [hE.isOpen.mem_nhds hxU] with y hy
    exact accel_mul_pairing H hy
  have h3 : iteratedFDeriv ℝ 3 (fun y => inner ℝ (fieldAccel B y) (B y) * angularPairing B K y)
      x ![a, b, c] = iteratedFDeriv ℝ 3 (fun y => fderiv ℝ Ψ y (forcingField B y)) x ![a, b, c] := by
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) 3).eq_of_nhds]
  rw [iteratedFDeriv_three_mul_flat hE.isOpen hζ hA hxU (accel_field_flat H hx),
    iteratedFDeriv_three_apply_flat hE.isOpen H.core.extended.primitive.smooth
      (contDiffOn_forcingField H) hxU (H.jets_vanish hx) a b c,
    forcingField_core H hx, map_neg, smul_apply,
    iteratedFDeriv_three_apply, H.core.pairing x hx, smul_eq_mul] at h3
  exact h3

end Field

section Core

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
  (hη : IsAxisParam Γ B η P)
include H hη

/-- The transported quartic as the diagonal of `D⁴Ψ` on `span(Z, V)`:
`D(uZ + vV)⁴ = 24 (a₄u⁴ + 4b₄u³v + 6c₄u²v² + 4d₄uv³ + e₄v⁴)`, with `Z = W - mV`. -/
theorem quartic_diag {m : ℝ → ℝ} {a₄ b₄ c₄ d₄ e₄ : ℝ}
    (hQ : Moments.HasQuartic Ψ η m a₄ b₄ c₄ d₄ e₄) (l u v : ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ))) (η l)
        (u • (Moments.W η l - m l • Moments.V B (η l)) + v • Moments.V B (η l))
        (u • (Moments.W η l - m l • Moments.V B (η l)) + v • Moments.V B (η l))
        (u • (Moments.W η l - m l • Moments.V B (η l)) + v • Moments.V B (η l))
        (u • (Moments.W η l - m l • Moments.V B (η l)) + v • Moments.V B (η l)) =
      24 * (a₄ * u ^ 4 + 4 * b₄ * u ^ 3 * v + 6 * c₄ * u ^ 2 * v ^ 2 + 4 * d₄ * u * v ^ 3 +
        e₄ * v ^ 4) := by
  have hk : Frenet.curvature η l ≠ 0 := (H.curvature_pos hη l).ne'
  have hd := hQ l (u / Frenet.curvature η l) (Frenet.curvature η l * (v - m l * u))
  simp only at hd
  have e1 : Frenet.curvature η l * (u / Frenet.curvature η l) = u := by field_simp
  have e2 : Frenet.curvature η l * (v - m l * u) / Frenet.curvature η l + m l * u = v := by
    field_simp
    ring
  have ed : (u / Frenet.curvature η l) • Frenet.normal η l +
      (Frenet.curvature η l * (v - m l * u)) • Frenet.binormal η l =
        u • (Moments.W η l - m l • Moments.V B (η l)) + v • Moments.V B (η l) := by
    rw [V_eq H hη l, Moments.W]
    module
  rw [e1, e2, ed, iteratedFDeriv_four_eq] at hd
  linarith

/-- The derivative along any `v` of the frame sum of `D²ζ` at `η l`, for any oriented
orthonormal frame `(t, n, t × n)`: `-(Σ_{u ∈ (T, N, L)} D⁴Ψ(v, u, u, V)) / A₀`. -/
theorem fderiv_frameTrace_accel (l : ℝ) {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : inner ℝ t n = 0) (v : E3) :
    fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ (fun y => inner ℝ (fieldAccel B y) (B y))) z t t +
        fderiv ℝ (fderiv ℝ (fun y => inner ℝ (fieldAccel B y) (B y))) z n n +
        fderiv ℝ (fderiv ℝ (fun y => inner ℝ (fieldAccel B y) (B y))) z (cross t n) (cross t n))
      (η l) v =
    -(fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ))) (η l) v (deriv η l) (deriv η l)
          (Moments.V B (η l)) +
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ))) (η l) v (Frenet.normal η l)
          (Frenet.normal η l) (Moments.V B (η l)) +
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ))) (η l) v (cross (deriv η l) (Frenet.normal η l))
          (cross (deriv η l) (Frenet.normal η l)) (Moments.V B (η l))) / A₀ := by
  have hE := H.equilibrium
  have hx := hη.mem l
  have hxU := H.subset hx
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  have hA₀ : A₀ ≠ 0 := H.core.pairing_pos.ne'
  have hζ : ContDiffAt ℝ 3 (fun y => inner ℝ (fieldAccel B y) (B y)) (η l) :=
    (((contDiffOn_fieldAccel hE).inner ℝ hE.field_smooth).contDiffAt
      (hE.isOpen.mem_nhds hxU)).of_le (by simp)
  have e : ∀ u : E3, fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => inner ℝ (fieldAccel B y) (B y))))
      (η l) v u u = -fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ))) (η l) v u u
        (Moments.V B (η l)) / A₀ := fun u => by
    rw [eq_div_iff hA₀, mul_comm, fderiv_three_accel_field H hx]
  rw [fderiv_frame_trace hζ t n (cross t n) v, e t, e n, e (cross t n),
    ← sum_frame_four _ v (Moments.V B (η l)) ht hn htn (hu l) (Frenet3.norm_normal hk l)
      (Frenet3.inner_tangent_normal hs hu hk l)]
  ring

/-- The frame identities `N = k(Z + mV)` and `L = V/k` at `η l`, and `D⁴Ψ(·, ·, ·, T) = 0`. -/
theorem frame_core (m : ℝ) (l : ℝ) :
    Frenet.normal η l = Frenet.curvature η l •
        ((Moments.W η l - m • Moments.V B (η l)) + m • Moments.V B (η l)) ∧
      cross (deriv η l) (Frenet.normal η l) = (Frenet.curvature η l)⁻¹ • Moments.V B (η l) ∧
      ∀ a b c : E3, fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ))) (η l) a b c (deriv η l) = 0 := by
  have hk : Frenet.curvature η l ≠ 0 := (H.curvature_pos hη l).ne'
  refine ⟨?_, ?_, fun a b c => ?_⟩
  · rw [sub_add_cancel, Moments.W, smul_smul, mul_inv_cancel₀ hk, one_smul]
  · rw [V_eq H hη l, smul_smul, inv_mul_cancel₀ hk, one_smul]
    rfl
  · rw [hη.velocity l]
    exact fderiv_four_field H (hη.mem l) a b c

/-- Along `V`: the derivative at `η l` of the frame sum of `D²ζ` in the direction `V` is
`-8 w (p₁ + 2p₂m + p₃(m² + w⁻²))`, `(p₁, p₂, p₃) = 3/A₀ (c₄, d₄, e₄)`. -/
theorem quartic_forcing_V {m : ℝ → ℝ} {a₄ b₄ c₄ d₄ e₄ : ℝ}
    (hQ : Moments.HasQuartic Ψ η m a₄ b₄ c₄ d₄ e₄) (l : ℝ) {t n : E3} (ht : ‖t‖ = 1)
    (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) :
    fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ (fun y => inner ℝ (fieldAccel B y) (B y))) z t t +
        fderiv ℝ (fderiv ℝ (fun y => inner ℝ (fieldAccel B y) (B y))) z n n +
        fderiv ℝ (fderiv ℝ (fun y => inner ℝ (fieldAccel B y) (B y))) z (cross t n) (cross t n))
      (η l) (Moments.V B (η l)) =
    -8 * (wf η l * (3 / A₀ * c₄ + 2 * (3 / A₀ * d₄) * m l +
      3 / A₀ * e₄ * (m l ^ 2 + (wf η l)⁻¹ ^ 2))) := by
  have hk : Frenet.curvature η l ≠ 0 := (H.curvature_pos hη l).ne'
  have hA₀ : A₀ ≠ 0 := H.core.pairing_pos.ne'
  have hS := isSymmFour_fderiv H.equilibrium.isOpen H.core.extended.primitive.smooth
    (H.subset (hη.mem l))
  obtain ⟨-, -, hc, hd, he⟩ := hS.coeffs _ _ (quartic_diag H hη hQ l)
  obtain ⟨hN, hL, hT⟩ := frame_core H hη (m l) l
  rw [fderiv_frameTrace_accel H hη l ht hn htn, hS.forcing_V hk hT hN hL hc hd he, wf]
  field_simp
  ring

/-- Along `Z = W - mV`: the derivative at `η l` of the frame sum of `D²ζ` in the
direction `Z` is `-8 w (p₀ + 2p₁m + p₂(m² + w⁻²))`, `(p₀, p₁, p₂) = 3/A₀ (b₄, c₄, d₄)`. -/
theorem quartic_forcing_Z {m : ℝ → ℝ} {a₄ b₄ c₄ d₄ e₄ : ℝ}
    (hQ : Moments.HasQuartic Ψ η m a₄ b₄ c₄ d₄ e₄) (l : ℝ) {t n : E3} (ht : ‖t‖ = 1)
    (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) :
    fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ (fun y => inner ℝ (fieldAccel B y) (B y))) z t t +
        fderiv ℝ (fderiv ℝ (fun y => inner ℝ (fieldAccel B y) (B y))) z n n +
        fderiv ℝ (fderiv ℝ (fun y => inner ℝ (fieldAccel B y) (B y))) z (cross t n) (cross t n))
      (η l) (Moments.W η l - m l • Moments.V B (η l)) =
    -8 * (wf η l * (3 / A₀ * b₄ + 2 * (3 / A₀ * c₄) * m l +
      3 / A₀ * d₄ * (m l ^ 2 + (wf η l)⁻¹ ^ 2))) := by
  have hk : Frenet.curvature η l ≠ 0 := (H.curvature_pos hη l).ne'
  have hA₀ : A₀ ≠ 0 := H.core.pairing_pos.ne'
  have hS := isSymmFour_fderiv H.equilibrium.isOpen H.core.extended.primitive.smooth
    (H.subset (hη.mem l))
  obtain ⟨-, hb, hc, hd, -⟩ := hS.coeffs _ _ (quartic_diag H hη hQ l)
  obtain ⟨hN, hL, hT⟩ := frame_core H hη (m l) l
  rw [fderiv_frameTrace_accel H hη l ht hn htn, hS.forcing_Z hk hT hN hL hb hc hd, wf]
  field_simp
  ring

end Core

end QS.MomentForcing
