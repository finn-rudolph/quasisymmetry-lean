module

public import QS.Proofs.ZeroMomentCore
public import QS.Proofs.ZeroMomentCurve
import QS.Proofs.MomentTransverseJets
import QS.Proofs.MomentTransverseOmega
import QS.Proofs.ZeroMomentFrenet
import QS.Proofs.ZeroMomentBracket
import QS.Proofs.ZeroMomentTraceCore
import QS.Proofs.ZeroMomentTraceField
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Module

/-! The second-order frame of `B` on the unit-strength core.

At `η l`, with the Frenet frame `(T, N, L)`, `k`, `τ`, `x = k'/k`, the core value `λ` of the
parallel current and `G₁ = dλ(N)`:
* `second_frame_tangent`: the mixed derivatives `D²B(T, ·)`, the tangential derivative of the
  first-order frame (`D²B(T, u) = (DB u)' - DB u'`).
* `second_frame_normal`: the transverse derivatives `D²B(N, N)`, `D²B(N, L)`, `D²B(L, L)`.
  Their `T` components come from `d(curl B)(a) = dλ(a) B + λ DB a` (`G`, `DG` vanish on `Γ`),
  their `N` components from `D²ζ = 0` (`ζ = ⟨β, B⟩` cubic by `PrimitiveRanks`) with the full
  symmetry of `D²β` (`β = ∇(F/2 + p)`), so that
  `⟨D²β(a, b), T⟩ = ⟨D²β(T, a), b⟩ = ⟨(Dβ a)' - Dβ a', b⟩`, and their `L` components from
  `d(div B) = 0` and the axial curl component for `a = N`. The axial curl component for
  `a = L` is then the trace identity `k dλ(L) = 4E'`. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff Topology

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {A₀ Ψ₀ σ : ℝ}

/-- Along `η`, `(DB u)' = D²B(T, u) + DB u'` for a curve of vectors `u`. -/
theorem hasDerivAt_fderiv_field_curve (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ)
    {η : ℝ → E3} {P : ℝ} (hη : IsAxisParam Γ B η P) {l : ℝ} {u : ℝ → E3} {u' : E3}
    (hu : HasDerivAt u u' l) :
    HasDerivAt (fun l => fderiv ℝ B (η l) (u l))
      (fderiv ℝ (fderiv ℝ B) (η l) (deriv η l) (u l) + fderiv ℝ B (η l) u') l := by
  have hE := H.equilibrium
  have hxU := H.subset (hη.mem l)
  have hD : DifferentiableAt ℝ (fderiv ℝ B) (η l) :=
    ((contDiffOn_fderiv_field hE).contDiffAt (hE.isOpen.mem_nhds hxU)).differentiableAt
      (by simp)
  have h := (hD.hasFDerivAt.comp_hasDerivAt l (hη.hasDerivAt l)).clm_apply hu
  rw [← hη.velocity l] at h
  exact h

/-- The mixed second derivatives `D²B(T, T)`, `D²B(T, N)`, `D²B(T, L)` on the core:
`-2k² T + 2kx N + k(2τ - λ) L`, `2kx T + (2k² - λτ + 2τ² - x') N - (2τx + τ') L`,
`2kτ T - (2τx + τ') N + (λτ - 2τ² + x') L`. Differentiate `DB T = kN`,
`DB N = kT - xN + (λ - τ)L`, `DB L = -τN + xL` along `η` and subtract
`DB T'`, `DB N'`, `DB L'` (Frenet). -/
theorem second_frame_tangent (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
    (hη : IsAxisParam Γ B η P) {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam)
    (l : ℝ) :
    fderiv ℝ (fderiv ℝ B) (η l) (deriv η l) (deriv η l) =
        (-2 * Frenet.curvature η l ^ 2) • deriv η l +
          (2 * Frenet.curvature η l * xf η l) • Frenet.normal η l +
          (Frenet.curvature η l * (2 * Frenet.torsion η l - lam)) • Frenet.binormal η l ∧
    fderiv ℝ (fderiv ℝ B) (η l) (deriv η l) (Frenet.normal η l) =
        (2 * Frenet.curvature η l * xf η l) • deriv η l +
          (2 * Frenet.curvature η l ^ 2 - lam * Frenet.torsion η l +
            2 * Frenet.torsion η l ^ 2 - deriv (xf η) l) • Frenet.normal η l +
          (-2 * Frenet.torsion η l * xf η l - deriv (Frenet.torsion η) l) • Frenet.binormal η l ∧
    fderiv ℝ (fderiv ℝ B) (η l) (deriv η l) (Frenet.binormal η l) =
        (2 * Frenet.curvature η l * Frenet.torsion η l) • deriv η l +
          (-2 * Frenet.torsion η l * xf η l - deriv (Frenet.torsion η) l) • Frenet.normal η l +
          (lam * Frenet.torsion η l - 2 * Frenet.torsion η l ^ 2 + deriv (xf η) l) •
            Frenet.binormal η l := by
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  obtain ⟨hkc, hxc, -, -, htc, -, -, -⟩ := jets_smooth hs hk
  have hk' := hasDerivAt_of_smooth hkc l
  have hx' := hasDerivAt_of_smooth hxc l
  have ht' := hasDerivAt_of_smooth htc l
  have hT' := Frenet3.hasDerivAt_tangent hs hk l
  have hN' := Frenet3.hasDerivAt_normal hs hu hk l
  have hL' := Frenet3.hasDerivAt_binormal hs hu hk l
  have hMT := fderiv_field_tangent H hη l
  have hMN := fderiv_field_normal H hη hlam l
  have hML := fderiv_field_binormal H hη hlam l
  have hkx := deriv_curvature_eq hs hk l
  -- `u = T`
  have gT := (hk'.smul hN').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun l => fderiv_field_tangent H hη l)
  have eT := (hasDerivAt_fderiv_field_curve H hη hT').unique gT
  -- `u = N`
  have gN := (((hk'.smul hT').add (hx'.neg.smul hN')).add
    ((ht'.const_sub lam).smul hL')).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun l => fderiv_field_normal H hη hlam l)
  have eN := (hasDerivAt_fderiv_field_curve H hη hN').unique gN
  -- `u = L`
  have gL := ((ht'.neg.smul hN').add (hx'.smul hL')).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun l => fderiv_field_binormal H hη hlam l)
  have eL := (hasDerivAt_fderiv_field_curve H hη hL').unique gL
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_sub_of_add_eq eT]
    simp only [map_smul, map_add, map_neg, hMT, hMN, hML, hkx]
    match_scalars <;> (try simp only [Pi.neg_apply]) <;> ring
  · rw [eq_sub_of_add_eq eN]
    simp only [map_smul, map_add, map_neg, hMT, hMN, hML, hkx]
    match_scalars <;> (try simp only [Pi.neg_apply]) <;> ring
  · rw [eq_sub_of_add_eq eL]
    simp only [map_smul, map_add, map_neg, hMT, hMN, hML, hkx]
    match_scalars <;> (try simp only [Pi.neg_apply]) <;> ring


end QS.ZeroMoment
