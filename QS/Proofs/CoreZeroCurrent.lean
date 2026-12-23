module

public import QS.Defs.RankEstimates
import QS.Lib.Vector3
import QS.Proofs.NonzeroJoinLines
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.AngularDefect
import QS.Proofs.AngularDefectBand
import QS.Proofs.PrimitiveRankEstimates
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The mixed Hessian identity for the averaged current J. The slope is taken with respect to X =
1/F. Differentiate a minor of dJ − slope dX and dΨ. This only requires the affine relation on
nonzero-speed leaves, and no bounds on profile derivatives. The result holds with any second
slot, including N and L. -/

@[expose] public section

namespace QS.CoreZero

open Set Filter Topology
open scoped ContDiff

noncomputable section

def current (B : E3 → E3) (Φ : ℝ → E3 → E3) := actionMean Φ (parallelCurrentCoeff B)
def invF (B : E3 → E3) (x : E3) := (strengthSq B x)⁻¹
def slope (A a : ℝ → ℝ) (p s : E3 → ℝ) (x : E3) :=
  -(A (s x) * (fderiv ℝ p x (gradient s x) / ‖gradient s x‖ ^ 2) / a (s x))

/-- Second spatial derivative in two fixed directions. -/
def hess (f : E3 → ℝ) (x w v : E3) := fderiv ℝ (fderiv ℝ f) x w v

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
  {x : E3}

theorem smooth_invF (fill : IsAngularFilling U Γ B p s I) :
    ContDiffOn ℝ ∞ (invF B) U :=
  fill.equilibrium.contDiffOn_strengthSq.inv fun _ hy =>
    (fill.equilibrium.strengthSq_pos hy).ne'

theorem slope_diff (fill : IsAngularFilling U Γ B p s I)
    (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hx : x ∈ U \ Γ) (ha : a (s x) ≠ 0) :
    DifferentiableAt ℝ (slope A a p s) x := by
  have hv := fill.label.isOpen.mem_nhds hx
  have ht := fill.label.interval_open.mem_nhds (label_mem fill.band hx)
  have ds := (fill.label.smooth.contDiffAt hv).differentiableAt (by simp)
  have dA := (core.extended.regular.pairing_smooth.contDiffAt ht).differentiableAt (by simp)
  have da := (core.extended.regular.speed_smooth.contDiffAt ht).differentiableAt (by simp)
  have dg := ((contDiffOn_gradient fill.label.smooth fill.label.isOpen).contDiffAt
    hv).differentiableAt (by simp)
  have dp := ((fill.equilibrium.pressure_smooth.contDiffAt
    (fill.equilibrium.isOpen.mem_nhds hx.1)).fderiv_right
      (m := 1) (by simp)).differentiableAt (by simp)
  have dμ := (dp.clm_apply dg).mul ((dg.norm_sq ℝ).inv (PrimitiveRank.gradient_sq_ne fill hx))
  unfold slope
  simp only [div_eq_mul_inv]
  exact (((dA.comp x ds).mul dμ).mul ((da.comp x ds).inv ha)).neg

/-- The affine current law tested on a tangent vector. -/
theorem current_tangent (fill : IsAngularFilling U Γ B p s I)
    (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hx : x ∈ U \ Γ) (ha : a (s x) ≠ 0) {v : E3} (hv : fderiv ℝ s x v = 0) :
    fderiv ℝ (current B Φ) x v = slope A a p s x * fderiv ℝ (invF B) x v := by
  have hdJ : DifferentiableAt ℝ (current B Φ) x := ((PrimitiveRank.identities_solid fill core).mean_smooth.contDiffAt
    (fill.equilibrium.isOpen.mem_nhds hx.1)).differentiableAt (by simp)
  have hdX := ((smooth_invF fill).contDiffAt
    (fill.equilibrium.isOpen.mem_nhds hx.1)).differentiableAt (by simp)
  obtain ⟨X, _, _, _, hX, _⟩ := fill.angular (s x) (label_mem fill.band hx)
  obtain ⟨u, hu⟩ : x ∈ range X := hX.range_eq ▸ ⟨hx, rfl⟩
  obtain ⟨w, hw⟩ := NonzeroJoin.chart_tangent_surj fill.band hX u (z := v)
    (by rw [hu, real_inner_comm, ← fderiv_eq_inner_gradient]; exact hv)
  let b := slope A a p s x
  have hb : b = -(A (s x) * PrimitiveRank.pressureSlope p s x / a (s x)) := by
    unfold b slope
    by_cases hA : A (s x) = 0
    · rw [hA, zero_mul, zero_mul]
    rw [PrimitiveRank.pressure_fderiv_eq fill core hx hA,
      PrimitiveRank.fderiv_gradient_self, mul_div_cancel_right₀ _ (PrimitiveRank.gradient_sq_ne fill hx)]
  let f := fun y => current B Φ y - b * invF B y
  have eq : f ∘ X = fun _ => f x := by
    funext q
    have h : current B Φ x - current B Φ (X q) = b * (invF B x - invF B (X q)) := by
      rw [hb]
      exact PrimitiveRank.secant_eq fill core ha ⟨hx, rfl⟩ (NonzeroJoin.chart_mem hX q)
    change current B Φ (X q) - b * invF B (X q) = current B Φ x - b * invF B x
    linarith
  have hdf : DifferentiableAt ℝ f (X u) := by
    rw [hu]
    exact hdJ.sub (hdX.const_mul b)
  have h := fderiv_comp u hdf (hX.contDiff.differentiable (by simp) u)
  rw [eq, hu, fderiv_const_apply] at h
  have h0 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L w) h
  change 0 = fderiv ℝ f x (fderiv ℝ X u w) at h0
  rw [hw] at h0
  unfold f at h0
  rw [fderiv_fun_sub hdJ (hdX.const_mul b), fderiv_const_mul hdX b,
    sub_apply, smul_apply, smul_eq_mul] at h0
  exact sub_eq_zero.mp h0.symm

theorem current_minor (fill : IsAngularFilling U Γ B p s I)
    (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hx : x ∈ U \ Γ) (ha : a (s x) ≠ 0) (l n : E3) :
    (fderiv ℝ (current B Φ) x l - slope A a p s x * fderiv ℝ (invF B) x l) *
      fderiv ℝ Ψ x n =
    (fderiv ℝ (current B Φ) x n - slope A a p s x * fderiv ℝ (invF B) x n) *
      fderiv ℝ Ψ x l := by
  have hv : fderiv ℝ s x (fderiv ℝ Ψ x n • l - fderiv ℝ Ψ x l • n) = 0 := by
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      fderiv_primitive_eq core.extended.regular hx, fderiv_primitive_eq core.extended.regular hx]
    ring
  have h := current_tangent fill core hx ha hv
  simp only [map_sub, map_smul, smul_eq_mul] at h
  linarith

private theorem minor_deriv {J X b : E3 → ℝ} (l n w : E3)
    (hJ : ContDiffAt ℝ ∞ J x) (hX : ContDiffAt ℝ ∞ X x)
    (hΨ : ContDiffAt ℝ ∞ Ψ x) (hb : DifferentiableAt ℝ b x)
    (hl : fderiv ℝ Ψ x l = 0) (hXl : fderiv ℝ X x l = 0) (hJl : fderiv ℝ J x l = 0)
    (he : ∀ᶠ y in 𝓝 x, (fderiv ℝ J y l - b y * fderiv ℝ X y l) * fderiv ℝ Ψ y n =
      (fderiv ℝ J y n - b y * fderiv ℝ X y n) * fderiv ℝ Ψ y l) :
    (hess J x w l - b x * hess X x w l) * fderiv ℝ Ψ x n =
      (fderiv ℝ J x n - b x * fderiv ℝ X x n) * hess Ψ x w l := by
  have d {f : E3 → ℝ} (hf : ContDiffAt ℝ ∞ f x) (v : E3) :
      DifferentiableAt ℝ (fun y => fderiv ℝ f y v) x :=
    ((hf.fderiv_right (m := 1) (by simp)).differentiableAt
      (by simp)).clm_apply (differentiableAt_const v)
  have e {f : E3 → ℝ} (hf : ContDiffAt ℝ ∞ f x) (v : E3) :
      fderiv ℝ (fun y => fderiv ℝ f y v) x w = hess f x w v := by
    rw [fderiv_clm_apply ((hf.fderiv_right (m := 1)
      (by simp)).differentiableAt (by simp)) (differentiableAt_const v)]
    simp [hess]
  have he' : (fun y => (fderiv ℝ J y l - b y * fderiv ℝ X y l) * fderiv ℝ Ψ y n) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ J y n - b y * fderiv ℝ X y n) * fderiv ℝ Ψ y l := he
  have h := DFunLike.congr_fun (he'.fderiv_eq (𝕜 := ℝ)) w
  have dbX (v : E3) : DifferentiableAt ℝ (fun y => b y * fderiv ℝ X y v) x :=
    hb.mul (d hX v)
  have df (v : E3) : DifferentiableAt ℝ (fun y => fderiv ℝ J y v - b y * fderiv ℝ X y v) x :=
    (d hJ v).sub (dbX v)
  rw [fderiv_fun_mul (df l) (d hΨ n), fderiv_fun_mul (df n) (d hΨ l),
    fderiv_fun_sub (d hJ l) (dbX l), fderiv_fun_mul hb (d hX l)] at h
  simpa only [hl, hXl, hJl, mul_zero, sub_zero, zero_smul, zero_add, add_zero, add_apply,
    sub_apply, smul_apply, smul_eq_mul, e hJ, e hX, e hΨ, mul_comm] using h

/-- The current identity with a mixed second slot, including w = L. The slope derivative cancels
exactly, even at points where the slope vanishes. -/
theorem current_hessian (fill : IsAngularFilling U Γ B p s I)
    (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hx : x ∈ U \ Γ) (ha : a (s x) ≠ 0) {l : E3}
    (hl : fderiv ℝ Ψ x l = 0) (hXl : fderiv ℝ (invF B) x l = 0) (n w : E3) :
    (hess (current B Φ) x w l - slope A a p s x * hess (invF B) x w l) * fderiv ℝ Ψ x n =
      (fderiv ℝ (current B Φ) x n - slope A a p s x * fderiv ℝ (invF B) x n) *
        hess Ψ x w l := by
  have hs : fderiv ℝ s x l = 0 :=
    (mul_eq_zero.mp (by rw [← fderiv_primitive_eq core.extended.regular hx]; exact hl :
      a (s x) * fderiv ℝ s x l = 0)).resolve_left ha
  have hJl := current_tangent fill core hx ha hs
  rw [hXl, mul_zero] at hJl
  have hu := fill.equilibrium.isOpen.mem_nhds hx.1
  refine minor_deriv l n w ((PrimitiveRank.identities_solid fill core).mean_smooth.contDiffAt hu)
    ((smooth_invF fill).contDiffAt hu) (core.extended.primitive.smooth.contDiffAt hu)
    (slope_diff fill core hx ha) hl hXl hJl ?_
  have hc := (core.extended.regular.speed_smooth.continuousOn.continuousAt
    (fill.label.interval_open.mem_nhds (label_mem fill.band hx))).comp
      (fill.label.smooth.continuousOn.continuousAt (fill.label.isOpen.mem_nhds hx))
  filter_upwards [fill.label.isOpen.mem_nhds hx, hc.eventually_ne ha] with y hy hay
  exact current_minor fill core hy hay l n

end

end QS.CoreZero
