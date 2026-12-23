module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
import QS.Proofs.ProfileForceFreeCurl
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-! Leaves and profiles for the force-free conclusion of `QS.Rigidity`.

* `cross_gradient_eq_zero`: if `m` and `s` are both annihilated by `B` and by the rotation
  field `K`, and `m` vanishes on every open set where `B ∥ K ≠ 0`, then `∇m ∥ ∇s` everywhere.
  Off the closed set `{B × K = 0}` this is linear algebra; on its interior `m = 0`; the rest
  (boundaries of zero-speed bands, points of the rotation line) follows by continuity.
* `eq_on_chart`: then `m` is constant along any `C¹` parametrization of a level of `s`.
* `contDiffOn_profile`: a smooth function constant on the levels of a regular smooth `s` is a
  smooth function of `s` (one-dimensional inverse function theorem along `∇s`). -/

public section

namespace QS
namespace ProfileForceFree

open Filter Topology Set
open scoped ContDiff

theorem exists_unit_cross_ne_zero {e : E3} (he : e ≠ 0) : ∃ w : E3, ‖w‖ = 1 ∧ cross e w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h0 := hcon (EuclideanSpace.single 0 1) (by simp)
  have h1 := hcon (EuclideanSpace.single 1 1) (by simp)
  apply he
  apply E3.ext3
  · have := congrArg (fun v : E3 => v 2) h1
    simpa [cross_apply_two] using this
  · have := congrArg (fun v : E3 => v 2) h0
    simpa [cross_apply_two] using this
  · have := congrArg (fun v : E3 => v 1) h0
    simpa [cross_apply_one] using this

theorem continuous_rotationField (o e : E3) : Continuous fun y : E3 => cross e (y - o) := by
  have h := contDiffOn_cross (V := Set.univ) (n := 0) (contDiffOn_const (c := e))
    ((contDiffOn_id (s := Set.univ)).sub (contDiffOn_const (c := o)))
  exact continuousOn_univ.1 h.continuousOn

/-- The gradients of two first integrals of `B` and `K` are parallel, provided `m` vanishes on
open sets where `B` is parallel to the nonvanishing rotation field. -/
theorem cross_gradient_eq_zero {V : Set E3} {B : E3 → E3} {m s : E3 → ℝ} {o e : E3}
    (hV : IsOpen V) (he : e ≠ 0) (hm : ContDiffOn ℝ ∞ m V) (hs : ContDiffOn ℝ ∞ s V)
    (hmB : ∀ x ∈ V, inner ℝ (gradient m x) (B x) = 0)
    (hmK : ∀ x ∈ V, inner ℝ (gradient m x) (cross e (x - o)) = 0)
    (hsB : ∀ x ∈ V, inner ℝ (gradient s x) (B x) = 0)
    (hsK : ∀ x ∈ V, inner ℝ (gradient s x) (cross e (x - o)) = 0)
    (hzero : ∀ W : Set E3, IsOpen W → W ⊆ V →
      (∀ y ∈ W, cross (B y) (cross e (y - o)) = 0 ∧ cross e (y - o) ≠ 0) → ∀ y ∈ W, m y = 0) :
    ∀ x ∈ V, cross (gradient m x) (gradient s x) = 0 := by
  intro x0 hx0
  by_contra hF0
  have hFc : ContinuousOn (fun x => cross (gradient m x) (gradient s x)) V :=
    (contDiffOn_cross (contDiffOn_gradient hm hV) (contDiffOn_gradient hs hV)).continuousOn
  have hev : ∀ᶠ x in 𝓝 x0, x ∈ V ∧ cross (gradient m x) (gradient s x) ≠ 0 :=
    (hV.eventually_mem hx0).and ((hFc.continuousAt (hV.mem_nhds hx0)).eventually_ne hF0)
  obtain ⟨W0, hW0sub, hW0o, hxW0⟩ := mem_nhds_iff.1 hev
  have hBK : ∀ y ∈ W0, cross (B y) (cross e (y - o)) = 0 := by
    intro y hy
    by_contra hne
    have hyV := (hW0sub hy).1
    exact (hW0sub hy).2
      (cross_eq_zero_of_perp (hmB y hyV) (hmK y hyV) (hsB y hyV) (hsK y hyV) hne)
  obtain ⟨x1, hx1, hK1⟩ : ∃ x1 ∈ W0, cross e (x1 - o) ≠ 0 := by
    by_cases hK0 : cross e (x0 - o) = 0
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW0o x0 hxW0
      obtain ⟨w, hw1, hw⟩ := exists_unit_cross_ne_zero he
      refine ⟨x0 + (ε / 2) • w, hball ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hw1, mul_one,
          Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        linarith
      · rw [show x0 + (ε / 2) • w - o = (x0 - o) + (ε / 2) • w by abel, cross_add_right', hK0,
          zero_add, cross_smul_right']
        exact smul_ne_zero (half_pos hε).ne' hw
    · exact ⟨x0, hxW0, hK0⟩
  set W1 := W0 ∩ {y | cross e (y - o) ≠ 0}
  have hW1o : IsOpen W1 := hW0o.inter (isOpen_ne_fun (continuous_rotationField o e) continuous_const)
  have hW1V : W1 ⊆ V := fun y hy => (hW0sub hy.1).1
  have hm0 := hzero W1 hW1o hW1V (fun y hy => ⟨hBK y hy.1, hy.2⟩)
  have hx1W1 : x1 ∈ W1 := ⟨hx1, hK1⟩
  have hgrad : gradient m x1 = 0 := by
    have h : m =ᶠ[𝓝 x1] fun _ => (0 : ℝ) := Filter.eventually_of_mem (hW1o.mem_nhds hx1W1) hm0
    rw [gradient, h.fderiv_eq]
    simp
  exact (hW0sub hx1).2 (by rw [hgrad, cross_zero_left])

/-- With parallel gradients, `m` is constant along a `C¹` parametrization of a level of `s`. -/
theorem eq_on_chart {V : Set E3} {s m : E3 → ℝ} {X : ℝ × ℝ → E3} {t : ℝ}
    (hV : IsOpen V) (hX : ContDiff ℝ 1 X) (hXV : ∀ u, X u ∈ V) (hsX : ∀ u, s (X u) = t)
    (hs : ContDiffOn ℝ ∞ s V) (hm : ContDiffOn ℝ ∞ m V) (hgs : ∀ x ∈ V, gradient s x ≠ 0)
    (hpar : ∀ x ∈ V, cross (gradient m x) (gradient s x) = 0) (u u' : ℝ × ℝ) :
    m (X u) = m (X u') := by
  have hXd : Differentiable ℝ X := hX.differentiable (by norm_num)
  have hmd : ∀ x ∈ V, DifferentiableAt ℝ m x := fun x hx =>
    (hm.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have hsd : ∀ x ∈ V, DifferentiableAt ℝ s x := fun x hx =>
    (hs.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have hd : Differentiable ℝ (m ∘ X) := fun u => (hmd _ (hXV u)).comp u (hXd u)
  refine is_const_of_fderiv_eq_zero hd (fun u => ?_) u u'
  refine ContinuousLinearMap.ext fun h => ?_
  rw [fderiv_comp u (hmd _ (hXV u)) (hXd u), ContinuousLinearMap.comp_apply]
  change fderiv ℝ m (X u) (fderiv ℝ X u h) = 0
  have hsX' : fderiv ℝ s (X u) (fderiv ℝ X u h) = 0 := by
    have h1 : fderiv ℝ (s ∘ X) u = 0 := by
      have : s ∘ X = fun _ => t := funext hsX
      rw [this]
      exact fderiv_const_apply t
    have h2 := fderiv_comp u (hsd _ (hXV u)) (hXd u)
    rw [h1] at h2
    have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L h) h2
    simpa using this.symm
  rw [fderiv_eq_inner_gradient] at hsX' ⊢
  rw [eq_smul_of_cross_eq_zero (hpar _ (hXV u)) (hgs _ (hXV u)), real_inner_smul_left, hsX',
    mul_zero]

/-- A smooth function constant on the levels of a regular smooth function `s` is a smooth
function of `s` on the image. -/
theorem contDiffOn_profile {V : Set E3} {s f : E3 → ℝ} (hV : IsOpen V)
    (hs : ContDiffOn ℝ ∞ s V) (hgs : ∀ x ∈ V, gradient s x ≠ 0) (hf : ContDiffOn ℝ ∞ f V)
    (hfib : ∀ y ∈ V, ∀ z ∈ V, s y = s z → f y = f z) :
    ContDiffOn ℝ ∞ (fun t => f (Function.invFunOn s V t)) (s '' V) := by
  rintro _ ⟨x0, hx0, rfl⟩
  refine ContDiffAt.contDiffWithinAt ?_
  set n := gradient s x0 with hn_def
  set ℓ : ℝ → E3 := fun τ => x0 + τ • n with hℓ_def
  have hℓ : ContDiff ℝ ∞ ℓ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hℓ0 : ℓ 0 = x0 := by simp [ℓ]
  set g : ℝ → ℝ := s ∘ ℓ with hg_def
  have hsx0 : ContDiffAt ℝ ∞ s x0 := hs.contDiffAt (hV.mem_nhds hx0)
  have hg : ContDiffAt ℝ ∞ g 0 := by
    have : ContDiffAt ℝ ∞ s (ℓ 0) := by rw [hℓ0]; exact hsx0
    exact this.comp 0 hℓ.contDiffAt
  set a : ℝ := ‖n‖ ^ 2 with ha_def
  have ha : a ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hgs x0 hx0))
  have hgd : HasDerivAt g a 0 := by
    have h1 : HasFDerivAt s (fderiv ℝ s x0) (ℓ 0) := by
      rw [hℓ0]; exact (hsx0.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt ℓ n 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add x0
      simp only [id, one_smul] at this
      exact this
    have := h1.comp_hasDerivAt (0 : ℝ) h2
    convert this using 1
    rw [fderiv_eq_inner_gradient, real_inner_self_eq_norm_sq]
  set f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha) with hf'_def
  have hg' : HasFDerivAt g (f' : ℝ →L[ℝ] ℝ) 0 := by
    have := hgd.hasFDerivAt
    convert this using 1
    refine ContinuousLinearMap.ext fun y => ?_
    simp [f', ContinuousLinearEquiv.unitsEquivAut_apply]
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set h := hg.localInverse hg' hn with hh_def
  have hhC : ContDiffAt ℝ ∞ h (g 0) := hg.to_localInverse hg' hn
  have hh0 : h (g 0) = 0 := hg.localInverse_apply_image hg' hn
  have hg0 : g 0 = s x0 := by simp [g, hℓ0]
  have hright : ∀ᶠ t in 𝓝 (g 0), g (h t) = t :=
    (hg.hasStrictFDerivAt hg' hn).eventually_right_inverse
  have hmemV : ∀ᶠ t in 𝓝 (g 0), ℓ (h t) ∈ V := by
    have hc : ContinuousAt (ℓ ∘ h) (g 0) := hℓ.continuous.continuousAt.comp hhC.continuousAt
    have hx : (ℓ ∘ h) (g 0) = x0 := by simp only [Function.comp_apply, hh0, hℓ0]
    exact hc.preimage_mem_nhds (by rw [hx]; exact hV.mem_nhds hx0)
  have hcomp : ContDiffAt ℝ ∞ (f ∘ ℓ ∘ h) (g 0) := by
    have hf1 : ContDiffAt ℝ ∞ f (ℓ (h (g 0))) := by
      rw [hh0, hℓ0]; exact hf.contDiffAt (hV.mem_nhds hx0)
    have hlh : ContDiffAt ℝ ∞ (ℓ ∘ h) (g 0) := ContDiffAt.comp (g 0) hℓ.contDiffAt hhC
    exact ContDiffAt.comp (g 0) hf1 hlh
  rw [← hg0]
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hright, hmemV] with t ht hVt
  have hex : ∃ y ∈ V, s y = t := ⟨ℓ (h t), hVt, ht⟩
  exact hfib _ (Function.invFunOn_mem hex) _ hVt ((Function.invFunOn_eq hex).trans ht.symm)

end ProfileForceFree
end QS
