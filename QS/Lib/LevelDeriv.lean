module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Level sets of a regular scalar on an open subset of `E3`.

Through every point there is a `C¹` curve, parametrized by the value of the scalar, that
crosses the levels. A function constant on the levels therefore has a derivative across the
levels, `dp(∇s)/|∇s|²`, which is the same at all points of one level. The proof uses Mathlib's
one-dimensional inverse function theorem. -/

public section

namespace QS

open scoped ContDiff

/-- A curve through `z` that crosses the levels of `s` with unit speed in the value of `s`. -/
theorem exists_level_curve {V : Set E3} (hV : IsOpen V) {s : E3 → ℝ} (hs : ContDiffOn ℝ ∞ s V)
    {z : E3} (hz : z ∈ V) (hreg : gradient s z ≠ 0) :
    ∃ c : ℝ → E3, c (s z) = z ∧ (∀ᶠ t in nhds (s z), c t ∈ V ∧ s (c t) = t) ∧
      HasDerivAt c ((‖gradient s z‖ ^ 2)⁻¹ • gradient s z) (s z) := by
  set n := gradient s z with hn
  have hsz : ContDiffAt ℝ ∞ s z := hs.contDiffAt (hV.mem_nhds hz)
  have hline : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => z + τ • n) n τ := fun τ => by
    simpa using ((hasDerivAt_id τ).smul_const n).const_add z
  set f : ℝ → ℝ := fun τ => s (z + τ • n) with hf_def
  have hf0 : f 0 = s z := by simp [f]
  have hfd : HasDerivAt f (fderiv ℝ s z n) 0 := by
    have h2 : HasFDerivAt s (fderiv ℝ s z) (z + (0 : ℝ) • n) := by
      simpa using (hsz.differentiableAt (by simp)).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) (hline 0)
  have hfc : ContDiffAt ℝ ∞ f 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun τ : ℝ => z + τ • n) 0 :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
    have h2 : ContDiffAt ℝ ∞ s (z + (0 : ℝ) • n) := by simpa using hsz
    exact h2.comp (0 : ℝ) h1
  have hnn : fderiv ℝ s z n = ‖n‖ ^ 2 := by
    rw [fderiv_eq_inner_gradient, ← hn, real_inner_self_eq_norm_sq]
  have hne : ‖n‖ ^ 2 ≠ 0 := by have := norm_pos_iff.2 hreg; positivity
  have hstrict : HasStrictDerivAt f (‖n‖ ^ 2) 0 := by
    rw [← hnn]; exact ContDiffAt.hasStrictDerivAt hfc hfd (by simp)
  set g := hstrict.localInverse f (‖n‖ ^ 2) 0 hne with hg_def
  have hg : HasStrictDerivAt g (‖n‖ ^ 2)⁻¹ (f 0) := hstrict.to_localInverse hne
  have hright := hstrict.eventually_right_inverse hne
  have hleft := hstrict.eventually_left_inverse hne
  have hg0 : g (f 0) = 0 := hleft.self_of_nhds
  rw [hf0] at hg hright hg0
  refine ⟨fun t => z + g t • n, by simp [hg0], ?_, ?_⟩
  · have hcont : ContinuousAt (fun t => z + g t • n) (s z) :=
      continuousAt_const.add (hg.hasDerivAt.continuousAt.smul continuousAt_const)
    have hmem : ∀ᶠ t in nhds (s z), z + g t • n ∈ V := by
      apply hcont.preimage_mem_nhds
      simpa [hg0] using hV.mem_nhds hz
    filter_upwards [hmem, hright] with t h1 h2
    exact ⟨h1, h2⟩
  · simpa using (hg.hasDerivAt.smul_const n).const_add z

/-- A function constant on the levels of a regular scalar has the same derivative across the levels
at any two points of one level. -/
theorem level_deriv_eq {V : Set E3} (hV : IsOpen V) {s p : E3 → ℝ} (hs : ContDiffOn ℝ ∞ s V)
    (hreg : ∀ x ∈ V, gradient s x ≠ 0) (hp : ∀ x ∈ V, DifferentiableAt ℝ p x)
    (hconst : ∀ x ∈ V, ∀ y ∈ V, s x = s y → p x = p y) {x y : E3} (hx : x ∈ V) (hy : y ∈ V)
    (hxy : s x = s y) :
    fderiv ℝ p x (gradient s x) / ‖gradient s x‖ ^ 2 =
      fderiv ℝ p y (gradient s y) / ‖gradient s y‖ ^ 2 := by
  have key : ∀ z ∈ V, ∃ c : ℝ → E3, HasDerivAt (fun t => p (c t))
      (fderiv ℝ p z (gradient s z) / ‖gradient s z‖ ^ 2) (s z) ∧
      ∀ᶠ t in nhds (s z), c t ∈ V ∧ s (c t) = t := by
    intro z hz
    obtain ⟨c, hc0, hcev, hcd⟩ := exists_level_curve hV hs hz (hreg z hz)
    refine ⟨c, ?_, hcev⟩
    have hpd : HasFDerivAt p (fderiv ℝ p z) (c (s z)) := by
      rw [hc0]; exact (hp z hz).hasFDerivAt
    have := hpd.comp_hasDerivAt (s z) hcd
    have e : fderiv ℝ p z ((‖gradient s z‖ ^ 2)⁻¹ • gradient s z) =
        fderiv ℝ p z (gradient s z) / ‖gradient s z‖ ^ 2 := by
      rw [map_smul, smul_eq_mul, div_eq_inv_mul]
    rw [← e]; exact this
  obtain ⟨cx, hqx, hevx⟩ := key x hx
  obtain ⟨cy, hqy, hevy⟩ := key y hy
  rw [hxy] at hqx hevx
  have heq : (fun t => p (cx t)) =ᶠ[nhds (s y)] fun t => p (cy t) := by
    filter_upwards [hevx, hevy] with t h1 h2
    exact hconst _ h1.1 _ h2.1 (h1.2.trans h2.2.symm)
  exact hqx.unique (hqy.congr_of_eventuallyEq heq)

end QS
