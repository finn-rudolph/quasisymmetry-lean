module

public import QS.Proofs.CoreFormalFirstJets
import QS.Proofs.AngularDefectFlow
import QS.Lib.PeriodicMean
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Two orbit integrals. The defect has a smooth angular primitive by its
zero mean. The mean height A satisfies K A = 0 and Y A = 1 on the core.
This latter normalization uses only the first shear shape, not its vanishing. -/

public section
namespace QS.CoreFormal.Input
open scoped ContDiff

variable {U Γ : Set E3} {o n : E3} {r : ℝ} {B K : E3 → E3} {Ψ h : E3 → ℝ} {Φ : ℝ → E3 → E3}
  (hin : Input U Γ o n r B K Ψ h Φ)
include hin

/-- Weighted shift, as in the proof of the defect potential identity in `AngularDefect`,
with the sign chosen so that K H = h. -/
theorem exists_potential :
    ∃ H : E3 → ℝ, ContDiffOn ℝ ∞ H U ∧ ∀ x ∈ U, fderiv ℝ H x (K x) = h x := by
  let H : E3 → ℝ := fun x => (∫ v in (0 : ℝ)..2 * Real.pi, v * h (Φ v x)) / (2 * Real.pi)
  have hs : ContDiffOn ℝ ∞ H U :=
    (hin.action.contDiffOn_weighted_integral hin.isOpen hin.defect_smooth
      (c := id) contDiff_id).div_const _
  refine ⟨H, hs, fun x hx => ?_⟩
  let g : ℝ → ℝ := fun t => h (Φ t x)
  have hgc : Continuous g := hin.action.continuous_comp hx hin.defect_smooth.continuousOn
  have hπ := Real.two_pi_pos.ne'
  have hm : (∫ v in (0 : ℝ)..2 * Real.pi, g v) = 0 := by
    have he := hin.mean x hx
    simpa [actionMean, hπ, g] using he
  have hd := hasDerivAt_weighted_shift hgc (hin.action.periodic_comp hx _) hm 0
  have h1 : HasDerivAt (fun t => H (Φ t x)) (2 * Real.pi * g 0 / (2 * Real.pi)) 0 := by
    have he : (fun t => H (Φ t x)) =
        fun t => (∫ v in (0 : ℝ)..2 * Real.pi, v * g (v+t)) / (2 * Real.pi) := by
      funext t
      simp only [H, g, hin.action.comp_apply hx]
    rw [he]
    exact hd.div_const _
  have h2 := hin.action.hasDerivAt_comp hx (f := H) (t := 0)
    ((hs.contDiffAt (hin.isOpen.mem_nhds (hin.action.mem hx 0))).differentiableAt (by simp))
  rw [hin.action.zero x hx] at h2
  rw [h2.unique h1, mul_div_cancel_left₀ _ hπ]
  simp only [g, hin.action.zero x hx]

private theorem variational {x : E3} (hx : x ∈ Γ) (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ (Φ s) x n)
      (cross n (fderiv ℝ (Φ t) x n) +
        (inner ℝ (Φ t x - o) (fderiv ℝ (Φ t) x n) * shear o n r K (Φ t x)) • n) t := by
  have hy := hin.core_orbit x hx t
  have h := hin.fderiv_W_eq hy (fderiv ℝ (Φ t) x n)
  rw [hin.fderiv_W_sub (hin.subset hy), sub_apply, crossL_apply] at h
  have hv := hin.action.hasDerivAt_fderiv_apply hin.isOpen (hin.subset hx) n t
  rw [sub_eq_iff_eq_add.mp h, add_comm] at hv
  exact hv

/-- The radial component of a transported vertical variation is constant zero. -/
private theorem radial_variation {x : E3} (hx : x ∈ Γ) (t : ℝ) :
    inner ℝ (Φ t x - o) (fderiv ℝ (Φ t) x n) = 0 := by
  have hxU := hin.subset hx
  have hd (s : ℝ) : HasDerivAt (fun u => inner ℝ (Φ u x - o) (fderiv ℝ (Φ u) x n)) 0 s := by
    have hy := hin.core_orbit x hx s
    have hv := ((hin.action.velocity x hxU s).sub_const o).inner ℝ (hin.variational hx s)
    rw [hin.core_value _ hy, rotationField, inner_add_right, real_inner_smul_right,
      perp_of_mem hin.circle hy, mul_zero, add_zero] at hv
    have he : ∀ v w, inner ℝ (cross n v) w + inner ℝ v (cross n w) = 0 := by
      intro v w
      simp only [inner_eq_coords, cross_coord0, cross_coord1, cross_coord2]
      ring
    rw [add_comm, he] at hv
    exact hv
  have h0 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [hin.action.zero _ hxU, hin.action.fderiv_zero hin.isOpen hxU, perp_of_mem hin.circle hx] at h0
  exact h0

private theorem vertical_variation {x : E3} (hx : x ∈ Γ) (t : ℝ) :
    inner ℝ n (fderiv ℝ (Φ t) x n) = 1 := by
  have hd (s : ℝ) : HasDerivAt (fun u => inner ℝ n (fderiv ℝ (Φ u) x n)) 0 s := by
    have hv := (hasDerivAt_const s n).inner ℝ (hin.variational hx s)
    rw [hin.radial_variation hx, zero_mul, zero_smul, add_zero, inner_zero_left, add_zero,
      real_inner_comm, inner_cross_self_left] at hv
    exact hv
  have h0 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [hin.action.fderiv_zero hin.isOpen (hin.subset hx), real_inner_self_eq_norm_sq, hin.circle.1,
    one_pow] at h0
  exact h0

theorem exists_invariant :
    ∃ A : E3 → ℝ, ContDiffOn ℝ ∞ A U ∧ (∀ x ∈ U, fderiv ℝ A x (K x) = 0) ∧
      ∀ x ∈ Γ, fderiv ℝ A x n = 1 := by
  let a := innerSL ℝ n
  have hs : ContDiffOn ℝ ∞ a U := a.contDiff.contDiffOn
  have hA := hin.action.contDiffOn_actionMean hin.isOpen hs
  refine ⟨actionMean Φ a, hA, ?_, ?_⟩
  · intro x hx
    have h1 := hin.action.hasDerivAt_comp hx (f := actionMean Φ a) (t := 0)
      ((hA.contDiffAt (hin.isOpen.mem_nhds (hin.action.mem hx 0))).differentiableAt (by simp))
    have he : (fun t => actionMean Φ a (Φ t x)) = fun _ => actionMean Φ a x :=
      funext (hin.action.actionMean_comp hx a)
    rw [he, hin.action.zero x hx] at h1
    exact h1.unique (hasDerivAt_const 0 _)
  · intro x hx
    rw [hin.action.fderiv_actionMean hin.isOpen hs (hin.subset hx)]
    have he (v : ℝ) : fderiv ℝ a (Φ v x) (fderiv ℝ (Φ v) x n) = 1 := by
      rw [a.hasFDerivAt.fderiv]
      exact hin.vertical_variation hx v
    simp_rw [he]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
      div_self Real.two_pi_pos.ne']

end QS.CoreFormal.Input
