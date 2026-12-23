module

public import QS.Proofs.ZeroMomentCore
import QS.Lib.FrenetCross
import QS.Proofs.AxialStrengthAxis
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.ZeroMomentFields
import QS.Proofs.ZeroMomentFrenet
import QS.Proofs.ZeroMomentFrame
import QS.Lib.Vector3
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Brackets with `B` on the core.

* `fderiv_dir_comm`: `Y(Xf) - X(Yf) = [Y, X] f` with `[Y, X] = DX·Y - DY·X`.
* Frame vectors on the core: `V = kL`, `DB·L = -τN + xL`, `DB·N = kT - xN + (λ₀ - τ)L`, and
  `DV·B = k'L - kτN` along `η` (from `frame_core` and `∇F = 2 D_T T` on `Γ`).
* `d(Bλ) = 0` on `Γ` is `Setting.fderiv_transport_current` (`ZeroMomentFrame`).
* `binormal_transport`: `T(Vλ) = 0` on `Γ`, since `[B, V] = 0` there and `d(Bλ) = 0`. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff Topology
open Set Filter

/-- `Y(Xf) - X(Yf) = f'(DX·Y - DY·X)` for `C²` (here smooth) `f`. -/
theorem fderiv_dir_comm {f : E3 → ℝ} {X Y : E3 → E3} {x : E3} (hf : ContDiffAt ℝ ∞ f x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    fderiv ℝ (fun z => fderiv ℝ f z (X z)) x (Y x) -
        fderiv ℝ (fun z => fderiv ℝ f z (Y z)) x (X x) =
      fderiv ℝ f x (fderiv ℝ X x (Y x) - fderiv ℝ Y x (X x)) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  rw [fderiv_clm_apply hdf hX, fderiv_clm_apply hdf hY]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.flip_apply, map_sub]
  rw [hf.isSymmSndFDerivAt (by simp) (Y x) (X x)]
  ring

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {A₀ Ψ₀ σ : ℝ}


section Frame

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
  (hη : IsAxisParam Γ B η P)
include H hη

/-- `V = kL` on the core. -/
theorem V_eq (l : ℝ) :
    Moments.V B (η l) = Frenet.curvature η l • Frenet.binormal η l := by
  unfold Moments.V
  rw [IsAxisParam.fieldTangent_eq H.unit (hη.mem l), fieldCurvature_eq_normal H hη,
    cross_smul_right', ← hη.velocity l]
  rfl

variable {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam)
include hlam

/-- `DB·L = -τN + xL` on the core. -/
theorem fderiv_field_binormal (l : ℝ) :
    fderiv ℝ B (η l) (Frenet.binormal η l) =
      (-Frenet.torsion η l) • Frenet.normal η l + xf η l • Frenet.binormal η l := by
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  obtain ⟨-, -, f3, f4⟩ := frame_core H hη hlam l
  have hdec := eq_frame_sum (hu l) (Frenet3.norm_normal hk l)
    (Frenet3.inner_tangent_normal hs hu hk l) (fderiv ℝ B (η l) (Frenet.binormal η l))
  have hT : inner ℝ (fderiv ℝ B (η l) (Frenet.binormal η l)) (deriv η l) = 0 := by
    rw [real_inner_comm, inner_tangent_fderiv H hη, Frenet3.inner_normal_binormal, mul_zero]
  rw [hT, zero_smul, zero_add, f3, ← Frenet3.binormal_eq, f4] at hdec
  exact hdec

/-- `DB·N = kT - xN + (λ₀ - τ)L` on the core. -/
theorem fderiv_field_normal (l : ℝ) :
    fderiv ℝ B (η l) (Frenet.normal η l) =
      Frenet.curvature η l • deriv η l + (-xf η l) • Frenet.normal η l +
        (lam - Frenet.torsion η l) • Frenet.binormal η l := by
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  obtain ⟨f1, f2, -, -⟩ := frame_core H hη hlam l
  have hdec := eq_frame_sum (hu l) (Frenet3.norm_normal hk l)
    (Frenet3.inner_tangent_normal hs hu hk l) (fderiv ℝ B (η l) (Frenet.normal η l))
  have hT : inner ℝ (fderiv ℝ B (η l) (Frenet.normal η l)) (deriv η l) =
      Frenet.curvature η l := by
    have hNN : inner ℝ (Frenet.normal η l) (Frenet.normal η l) = 1 := by
      rw [real_inner_self_eq_norm_sq, Frenet3.norm_normal hk l, one_pow]
    rw [real_inner_comm, inner_tangent_fderiv H hη, hNN, mul_one]
  rw [hT, f1, ← Frenet3.binormal_eq, f2] at hdec
  exact hdec

/-- `DV·B = k'L - kτN` along the core. -/
theorem fderiv_V_field (l : ℝ) :
    fderiv ℝ (Moments.V B) (η l) (B (η l)) =
      deriv (Frenet.curvature η) l • Frenet.binormal η l +
        Frenet.curvature η l • ((-Frenet.torsion η l) • Frenet.normal η l) := by
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  have hV : DifferentiableAt ℝ (Moments.V B) (η l) :=
    H.differentiableAt_of_on (contDiffOn_V H.equilibrium) (hη.mem l)
  have h1 := hV.hasFDerivAt.comp_hasDerivAt l (hη.hasDerivAt l)
  have hkd : HasDerivAt (Frenet.curvature η) (deriv (Frenet.curvature η) l) l :=
    ((contDiff_curvature hs hk).differentiable (by simp) l).hasDerivAt
  have h2 := hkd.smul (Frenet3.hasDerivAt_binormal hs hu hk l)
  have heq : (Moments.V B ∘ η) = fun t => Frenet.curvature η t • Frenet.binormal η t :=
    funext fun t => V_eq H hη t
  rw [heq] at h1
  rw [h1.unique h2, add_comm]

/-- `T(Vλ) = 0` on the core: `[B, V] = 0` there and `d(Bλ) = 0`. -/
theorem binormal_transport_param (l : ℝ) :
    fderiv ℝ (Moments.Vlambda B) (η l) (B (η l)) = 0 := by
  have hE := H.equilibrium
  have hx := hη.mem l
  have hlamd : ContDiffAt ℝ ∞ (parallelCurrentCoeff B) (η l) :=
    hE.contDiffOn_parallelCurrentCoeff.contDiffAt (hE.isOpen.mem_nhds (H.subset hx))
  have hc := fderiv_dir_comm hlamd (H.differentiableAt_of_on (contDiffOn_V hE) hx)
    (H.differentiableAt_of_on hE.field_smooth hx)
  have hB : fderiv ℝ (fun z => fderiv ℝ (parallelCurrentCoeff B) z (B z)) (η l) = 0 :=
    H.fderiv_transport_current hx
  have hbr : fderiv ℝ (Moments.V B) (η l) (B (η l)) - fderiv ℝ B (η l) (Moments.V B (η l)) =
      0 := by
    have hk := H.curvature_pos hη
    rw [fderiv_V_field H hη hlam, V_eq H hη, map_smul, fderiv_field_binormal H hη hlam]
    simp only [xf, smul_add, smul_smul]
    rw [mul_div_cancel₀ _ (hk l).ne']
    module
  rw [hB, hbr, map_zero] at hc
  show fderiv ℝ (fun z => fderiv ℝ (parallelCurrentCoeff B) z (Moments.V B z)) (η l) (B (η l)) = 0
  simpa using hc

end Frame

/-- `T(Vλ) = 0` on the core. -/
theorem binormal_transport (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) :
    ∀ x ∈ Γ, fderiv ℝ (Moments.Vlambda B) x (B x) = 0 := by
  obtain ⟨η, P, hη⟩ := H.exists_param
  obtain ⟨lam, hlam⟩ := H.exists_current
  intro x hx
  rw [← hη.range] at hx
  obtain ⟨l, rfl⟩ := hx
  exact binormal_transport_param H hη hlam l

end QS.ZeroMoment
