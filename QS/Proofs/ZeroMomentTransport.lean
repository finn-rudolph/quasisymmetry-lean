module

public import QS.Proofs.ZeroMomentCore
import QS.Proofs.ZeroMomentFields
import QS.Proofs.ZeroMomentPeriodic
import QS.Proofs.ZeroMomentPhysics
import QS.Proofs.ZeroMomentCurrents
import QS.Proofs.ZeroMomentBracket
import QS.Proofs.ZeroMomentFrame
import QS.Proofs.ZeroMomentFrenet
import Mathlib.Analysis.Calculus.Deriv.Inv
import QS.Proofs.AngularDefectCurrent
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-! Constants on the core from the transport identities.

* `binormal_current`: `Vλ = 0` on `Γ`. By `binormal_transport` it is a constant `c` on `Γ`; by
  `trace_core` the energy has slope `c/4` along a parametrization, and it is periodic, so
  `c = 0`.
* `exists_energy`: then `E = x² + y² + w/4` is constant along every parametrization.
* `normal_transport`: `T(Wλ) = 0` on `Γ`, from `frame_core`, `Bλ = 0` and `Vλ = 0`.
* `exists_normal_current`, `exists_first_current`: constancy on `Γ` from vanishing transport.
* `exists_second_current`: `Z(Vλ) = W(Vλ) - m V(Vλ)` has zero derivative along `η`. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff
open Set

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {A₀ Ψ₀ σ : ℝ}

/-- The energy along a parametrization is smooth. -/
theorem contDiff_energy {η : ℝ → E3} (hs : ContDiff ℝ ∞ η) (hk : ∀ l, 0 < Frenet.curvature η l)
    (lam : ℝ) : ContDiff ℝ ∞ (fun l => Moments.r (xf η) (yf η lam) l + wf η l / 4) := by
  have hx := contDiff_xf hs hk
  have hy := contDiff_yf hs hk lam
  have hw := contDiff_wf hs hk
  show ContDiff ℝ ∞ (fun l => xf η l ^ 2 + yf η lam l ^ 2 + wf η l / 4)
  fun_prop

theorem periodic_energy {η : ℝ → E3} {P : ℝ} (hper : Function.Periodic η P) (lam : ℝ) :
    Function.Periodic (fun l => Moments.r (xf η) (yf η lam) l + wf η l / 4) P := fun l => by
  simp only [Moments.r, periodic_xf hper l, periodic_yf hper lam l, periodic_wf hper l]

/-- The energy has slope `c/4` where `Vλ = c` on the core. -/
theorem hasDerivAt_energy (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
    (hη : IsAxisParam Γ B η P) {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam)
    {c : ℝ} (hc : ∀ x ∈ Γ, Moments.Vlambda B x = c) (l : ℝ) :
    HasDerivAt (fun l => Moments.r (xf η) (yf η lam) l + wf η l / 4) (c / 4) l := by
  have hd := (contDiff_energy (H.contDiff_param hη) (H.curvature_pos hη) lam).differentiable
    (by simp) l
  have ht := trace_core H hη hlam l
  rw [hc _ (hη.mem l)] at ht
  have he : deriv (fun l => Moments.r (xf η) (yf η lam) l + wf η l / 4) l = c / 4 := by
    linarith
  rw [← he]
  exact hd.hasDerivAt

/-- `Vλ = 0` on the core. -/
theorem binormal_current (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) :
    ∀ x ∈ Γ, Moments.Vlambda B x = 0 := by
  have hE := H.equilibrium
  obtain ⟨c, hc⟩ := H.exists_const_of_transport
    (fun x hx => H.differentiableAt_of_on (contDiffOn_Vlambda hE) hx) (binormal_transport H)
  obtain ⟨η, P, hη⟩ := H.exists_param
  obtain ⟨lam, hlam⟩ := H.exists_current
  have hd := hasDerivAt_energy H hη hlam hc
  have hper := periodic_energy hη.curve.periodic lam 0
  rw [zero_add] at hper
  have hmean := eq_mean_of_hasDerivAt (D := fun _ => (0 : ℝ)) (c := -(c / 4))
    hη.curve.period_pos (fun l => by simpa using hd l) continuous_const hper
  simp only [intervalIntegral.integral_zero, zero_div, neg_eq_zero] at hmean
  intro x hx
  rw [hc x hx]
  linarith

/-- `E = x² + y² + w/4` is constant along every parametrization. -/
theorem exists_energy (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
    (hη : IsAxisParam Γ B η P) {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam) :
    ∃ E : ℝ, ∀ l, Moments.r (xf η) (yf η lam) l = E - wf η l / 4 := by
  have hd := hasDerivAt_energy H hη hlam (binormal_current H)
  have hconst := is_const_of_deriv_eq_zero (fun l => (hd l).differentiableAt)
    (fun l => by rw [(hd l).deriv]; norm_num)
  refine ⟨Moments.r (xf η) (yf η lam) 0 + wf η 0 / 4, fun l => ?_⟩
  have := hconst l 0
  linarith

/-- `T(Wλ) = 0` on the core: `[B, W] = -2T + (2y/k)L` there, `Bλ = 0` and `Vλ = 0`. -/
theorem normal_transport_param (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3}
    {P : ℝ} (hη : IsAxisParam Γ B η P) {lam : ℝ}
    (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam) (l : ℝ) :
    fderiv ℝ (fun z => fderiv ℝ (parallelCurrentCoeff B) z (normalField B z)) (η l)
      (B (η l)) = 0 := by
  have hE := H.equilibrium
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  have hx := hη.mem l
  have hlamd : ContDiffAt ℝ ∞ (parallelCurrentCoeff B) (η l) :=
    hE.contDiffOn_parallelCurrentCoeff.contDiffAt (hE.isOpen.mem_nhds (H.subset hx))
  have hc := fderiv_dir_comm hlamd (H.differentiableAt_normalField hx)
    (H.differentiableAt_of_on hE.field_smooth hx)
  have hB : fderiv ℝ (fun z => fderiv ℝ (parallelCurrentCoeff B) z (B z)) (η l) = 0 :=
    H.fderiv_transport_current hx
  rw [hB, ContinuousLinearMap.zero_apply, sub_zero] at hc
  rw [hc]
  have hWeq : normalField B ∘ η = fun t => (Frenet.curvature η t)⁻¹ • Frenet.normal η t :=
    funext fun t => (hη.W_eq hE H.subset H.unit t).symm
  have hkd : HasDerivAt (Frenet.curvature η) (deriv (Frenet.curvature η) l) l :=
    ((contDiff_curvature hs hk).differentiable (by simp) l).hasDerivAt
  have h2 := (hkd.inv (hk l).ne').smul (Frenet3.hasDerivAt_normal hs hu hk l)
  have h1 := (H.differentiableAt_normalField hx).hasFDerivAt.comp_hasDerivAt l (hη.hasDerivAt l)
  rw [hWeq] at h1
  have hDW := h1.unique h2
  have hDB : fderiv ℝ B (η l) (normalField B (η l)) =
      (Frenet.curvature η l)⁻¹ • fderiv ℝ B (η l) (Frenet.normal η l) := by
    rw [← hη.W_eq hE H.subset H.unit, Moments.W, map_smul]
  rw [hDW, hDB, fderiv_field_normal H hη hlam l]
  have hT : fderiv ℝ (parallelCurrentCoeff B) (η l) (deriv η l) = 0 := by
    rw [hη.velocity]
    exact H.current_transport _ hx
  have hL : fderiv ℝ (parallelCurrentCoeff B) (η l) (Frenet.binormal η l) = 0 := by
    have h := binormal_current H _ hx
    change fderiv ℝ (parallelCurrentCoeff B) (η l) (Moments.V B (η l)) = 0 at h
    rw [V_eq H hη l, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (hk l).ne'
  simp only [map_sub, map_add, map_smul, smul_eq_mul, hT, hL, xf]
  field_simp [(hk l).ne']
  ring

/-- `T(Wλ) = 0` on the core. -/
theorem normal_transport (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) :
    ∀ x ∈ Γ, fderiv ℝ (fun z => fderiv ℝ (parallelCurrentCoeff B) z (normalField B z)) x
      (B x) = 0 := by
  obtain ⟨η, P, hη⟩ := H.exists_param
  obtain ⟨lam, hlam⟩ := H.exists_current
  intro x hx
  rw [← hη.range] at hx
  obtain ⟨l, rfl⟩ := hx
  exact normal_transport_param H hη hlam l

/-- `Wλ` is constant on the core. -/
theorem exists_normal_current (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) :
    ∃ γ : ℝ, ∀ x ∈ Γ, fderiv ℝ (parallelCurrentCoeff B) x (normalField B x) = γ :=
  H.exists_const_of_transport
    (fun _ hx => differentiableAt_dir
      (H.contDiffAt_two H.equilibrium.contDiffOn_parallelCurrentCoeff hx)
      (H.differentiableAt_normalField hx))
    (normal_transport H)

/-- `V(Vλ)` is constant on the core. -/
theorem exists_first_current (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) :
    ∃ α : ℝ, ∀ x ∈ Γ, fderiv ℝ (Moments.Vlambda B) x (Moments.V B x) / 8 = α := by
  have hE := H.equilibrium
  obtain ⟨c, hc⟩ := H.exists_const_of_transport
    (g := fun z => fderiv ℝ (Moments.Vlambda B) z (Moments.V B z))
    (fun x hx => differentiableAt_dir (H.contDiffAt_two (contDiffOn_Vlambda hE) hx)
      (H.differentiableAt_of_on (contDiffOn_V hE) hx))
    (first_transport H)
  exact ⟨c / 8, fun x hx => by rw [hc x hx]⟩

/-- `Z(Vλ)` with `Z = W - mV` is constant along the core for `m' = 2y/w`. -/
theorem exists_second_current (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3}
    {P : ℝ} (hη : IsAxisParam Γ B η P) {lam : ℝ}
    (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam) {m : ℝ → ℝ}
    (hm : ∀ l, HasDerivAt m (2 * yf η lam l / wf η l) l) :
    ∃ β : ℝ, ∀ l,
      fderiv ℝ (Moments.Vlambda B) (η l) (Moments.W η l - m l • Moments.V B (η l)) / 8 = β := by
  have hE := H.equilibrium
  obtain ⟨α, hα⟩ := exists_first_current H
  have hα' : ∀ l, fderiv ℝ (Moments.Vlambda B) (η l) (Moments.V B (η l)) = 8 * α := fun l => by
    have := hα _ (hη.mem l)
    linarith
  set g : E3 → ℝ := fun z => fderiv ℝ (Moments.Vlambda B) z (normalField B z) with hg_def
  have hf : ∀ l, fderiv ℝ (Moments.Vlambda B) (η l) (Moments.W η l - m l • Moments.V B (η l)) =
      g (η l) - m l * (8 * α) := fun l => by
    rw [hη.W_eq hE H.subset H.unit, map_sub, map_smul, smul_eq_mul, hα' l]
  have hd : ∀ l, HasDerivAt (fun l => g (η l) - m l * (8 * α)) 0 l := fun l => by
    have hgd : DifferentiableAt ℝ g (η l) :=
      differentiableAt_dir (H.contDiffAt_two (contDiffOn_Vlambda hE) (hη.mem l))
        (H.differentiableAt_normalField (hη.mem l))
    have h1 := hgd.hasFDerivAt.comp_hasDerivAt l (hη.hasDerivAt l)
    have h2 := (hm l).mul_const (8 * α)
    have h3 := h1.sub h2
    have ht := second_transport H hη hlam l
    rw [hα' l] at ht
    rw [← hg_def] at ht
    rw [ht, sub_self] at h3
    exact h3
  have hconst := is_const_of_deriv_eq_zero (fun l => (hd l).differentiableAt)
    (fun l => (hd l).deriv)
  refine ⟨(g (η 0) - m 0 * (8 * α)) / 8, fun l => ?_⟩
  rw [hf l, hconst l 0]

end QS.ZeroMoment
