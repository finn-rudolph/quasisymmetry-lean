module

public import QS.Proofs.ZeroMomentCore
import QS.Lib.FrenetCross
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.ZeroMomentFields
import QS.Proofs.ZeroMomentFrenet
import QS.Proofs.ZeroMomentFrame
import QS.Proofs.ZeroMomentBracket
import QS.Proofs.ZeroMomentSecondOrder
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Transport of `V(Vλ)` and `W(Vλ)` along the core.

By the commutator identity, `B(X g) = X(B g) + g'([B, X])` for `g = Vλ`. On the core
`d(B g) = 0` (`transport_second_order`), `[B, V] = 0` (`bracket_binormal`) and
`[B, W] = -2B + (2y/w) V` with `W = N/k` (`bracket_normal`, from `frame_core` and the Frenet
equations), and `B g = 0` (`binormal_transport`). Hence `T(V(Vλ)) = 0` and
`T(W(Vλ)) = (2y/w) V(Vλ)`. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff
open Set

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {A₀ Ψ₀ σ : ℝ}

section Frame

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
  (hη : IsAxisParam Γ B η P) {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam)
include H hη hlam

/-- `[B, W] = DW·B - DB·W = -2B + (2y/w) V` on the core, for `W = N/k`. -/
theorem bracket_normal (l : ℝ) :
    fderiv ℝ (normalField B) (η l) (B (η l)) - fderiv ℝ B (η l) (normalField B (η l)) =
      (-2 : ℝ) • B (η l) + (2 * yf η lam l / wf η l) • Moments.V B (η l) := by
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  have hE := H.equilibrium
  have hxΓ := hη.mem l
  have hW : ∀ t, normalField B (η t) = (Frenet.curvature η t)⁻¹ • Frenet.normal η t :=
    fun t => (hη.W_eq hE H.subset H.unit t).symm
  -- `DW·B` along the core
  have hWd : HasDerivAt (fun t => normalField B (η t))
      (fderiv ℝ (normalField B) (η l) (B (η l))) l :=
    (H.differentiableAt_normalField hxΓ).hasFDerivAt.comp_hasDerivAt l (hη.hasDerivAt l)
  have hkd : HasDerivAt (Frenet.curvature η) (deriv (Frenet.curvature η) l) l :=
    ((contDiff_curvature hs hk).differentiable (by simp) l).hasDerivAt
  have h2 := (hkd.inv (hk l).ne').smul (Frenet3.hasDerivAt_normal hs hu hk l)
  have heq : (fun t => normalField B (η t)) =
      fun t => (Frenet.curvature η t)⁻¹ • Frenet.normal η t := funext hW
  rw [heq] at hWd
  rw [hWd.unique h2, hW l, map_smul, fderiv_field_normal H hη hlam, V_eq H hη,
    ← hη.velocity l]
  simp only [yf, wf, xf, Pi.inv_apply]
  have hk0 := (hk l).ne'
  match_scalars <;> field_simp <;> ring

/-- `T(V(Vλ)) = 0` along the core. -/
theorem first_transport_param (l : ℝ) :
    fderiv ℝ (fun z => fderiv ℝ (Moments.Vlambda B) z (Moments.V B z)) (η l) (B (η l)) = 0 := by
  have hE := H.equilibrium
  have hxΓ := hη.mem l
  have hg : ContDiffAt ℝ ∞ (Moments.Vlambda B) (η l) :=
    (contDiffOn_Vlambda hE).contDiffAt (hE.isOpen.mem_nhds (H.subset hxΓ))
  have hc := fderiv_dir_comm hg (H.differentiableAt_of_on (contDiffOn_V hE) hxΓ)
    (H.differentiableAt_of_on hE.field_smooth hxΓ)
  rw [transport_second_order H _ hxΓ, bracket_binormal H hη hlam l, map_zero] at hc
  simpa using hc

/-- `T(W(Vλ)) = (2y/w) V(Vλ)` along the core. -/
theorem second_transport (l : ℝ) :
    fderiv ℝ (fun z => fderiv ℝ (Moments.Vlambda B) z (normalField B z)) (η l) (B (η l)) =
      2 * yf η lam l / wf η l * fderiv ℝ (Moments.Vlambda B) (η l) (Moments.V B (η l)) := by
  have hE := H.equilibrium
  have hxΓ := hη.mem l
  have hg : ContDiffAt ℝ ∞ (Moments.Vlambda B) (η l) :=
    (contDiffOn_Vlambda hE).contDiffAt (hE.isOpen.mem_nhds (H.subset hxΓ))
  have hc := fderiv_dir_comm hg (H.differentiableAt_normalField hxΓ)
    (H.differentiableAt_of_on hE.field_smooth hxΓ)
  rw [transport_second_order H _ hxΓ, bracket_normal H hη hlam l, map_add, map_smul, map_smul,
    binormal_transport H _ hxΓ] at hc
  simpa using hc

end Frame

/-- `T(V(Vλ)) = 0` on the core. -/
theorem first_transport (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) :
    ∀ x ∈ Γ, fderiv ℝ (fun z => fderiv ℝ (Moments.Vlambda B) z (Moments.V B z)) x (B x) = 0 := by
  obtain ⟨η, P, hη⟩ := H.exists_param
  obtain ⟨lam, hlam⟩ := H.exists_current
  intro x hx
  rw [← hη.range] at hx
  obtain ⟨l, rfl⟩ := hx
  exact first_transport_param H hη hlam l

end QS.ZeroMoment
