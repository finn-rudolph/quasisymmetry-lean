module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.ODE.ExistUnique

/-! # Radial integration of commuting fields (step A7)

Let `W u` be vector fields depending linearly on a parameter `u`, which
commute along the image of a smooth map `Y`. If `DY(q) q = W q (Y q)` for
all `q`, then `DY(u) v = W v (Y u)` for all `u, v`. The difference solves a
linear differential equation along each ray and vanishes at the origin.
-/

namespace QS.Analytic

open Set
open scoped ContDiff

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem linear_unique {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {z : ℝ → E}
    (hd : ∀ r, HasDerivAt z (A r (z r)) r) (h0 : z 0 = 0) : z 1 = 0 := by
  obtain ⟨r, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hA.nnNorm.continuousOn
  have H := ODE_solution_unique_of_mem_Icc_right (a := 0) (b := 1)
    (v := fun t => A t) (s := fun _ => univ) (K := ‖A r‖₊) (f := z) (g := fun _ => 0)
    (fun t ht => ((A t).lipschitzWith.weaken (hmax (Ico_subset_Icc_self ht))).lipschitzOnWith)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) (fun _ _ => trivial)
    continuousOn_const (fun t _ => by rw [map_zero]; exact hasDerivWithinAt_const _ _ _)
    (fun _ _ => trivial) h0
  exact H (right_mem_Icc.mpr zero_le_one)

variable {Y : P → E} {W : P → E → E}

/-- Differentiate the radial identity in the transverse direction `v`. -/
private theorem radial_variation (hY : ContDiff ℝ ∞ Y)
    (hW : ∀ u q, ContDiffAt ℝ 1 (W u) (Y q))
    (hlin : ∀ u v (r : ℝ) x, W (u + r • v) x = W u x + r • W v x)
    (hr : ∀ q, fderiv ℝ Y q q = W q (Y q)) (q v : P) :
    fderiv ℝ (fderiv ℝ Y) q q v + fderiv ℝ Y q v =
      fderiv ℝ (W q) (Y q) (fderiv ℝ Y q v) + W v (Y q) := by
  let c : ℝ → P := fun t => q + t • v
  have hc : HasDerivAt c v 0 := by simpa [c] using
    ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q
  have hc0 : c 0 = q := by simp [c]
  have hD : ContDiff ℝ 1 (fderiv ℝ Y) := hY.fderiv_right (by simp)
  have he := ((hD.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 hc).clm_apply hc
  have hYc := (hY.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hc
  have hw (u) := ((hW u (c 0)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hYc
  have he' := (hw q).add ((hasDerivAt_id' (0 : ℝ)).smul (hw v))
  have eq : (fun r => fderiv ℝ Y (c r) (c r)) =
      (fun r : ℝ => W q (Y (c r)) + r • W v (Y (c r))) :=
    funext fun r => (hr _).trans (hlin q v r _)
  have hs : IsSymmSndFDerivAt ℝ Y q := hY.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [hs q v]
  simp only [Function.comp_def] at he
  rw [eq] at he
  simpa only [Function.comp_apply, hc0, zero_smul, one_smul, zero_add] using he.unique he'

/-- For commuting fields that are linear in the parameter, the derivative of
`Y` in the radial direction determines its whole derivative. -/
public theorem fderiv_of_radial (hY : ContDiff ℝ ∞ Y)
    (hW : ∀ u q, ContDiffAt ℝ 1 (W u) (Y q))
    (hlin : ∀ u v (r : ℝ) x, W (u + r • v) x = W u x + r • W v x)
    (hsmul : ∀ u (r : ℝ), W (r • u) = r • W u)
    (hcomm : ∀ q u v, fderiv ℝ (W u) (Y q) (W v (Y q)) = fderiv ℝ (W v) (Y q) (W u (Y q)))
    (hr : ∀ q, fderiv ℝ Y q q = W q (Y q)) (u v : P) :
    fderiv ℝ Y u v = W v (Y u) := by
  let c : ℝ → P := fun r => r • u
  have hc (r) : HasDerivAt c u r := by simpa [c] using (hasDerivAt_id' r).smul_const u
  let A (r : ℝ) := fderiv ℝ (W u) (Y (c r))
  have hA : Continuous A := by
    refine continuous_iff_continuousAt.2 fun r => ?_
    have ha := (hW u (c r)).fderiv_right (m := 0) (by simp)
    have hy : ContinuousAt (Y ∘ c) r := hY.continuous.continuousAt.comp (hc r).continuousAt
    exact ha.continuousAt.comp (f := Y ∘ c) hy
  -- The factor r makes the initial value zero. Differentiating it cancels
  -- the extra first-order terms in radial_variation, even at r = 0.
  let z (r : ℝ) := r • (fderiv ℝ Y (c r) v - W v (Y (c r)))
  have hz (r) : HasDerivAt z (A r (z r)) r := by
    have hD : ContDiff ℝ 1 (fderiv ℝ Y) := hY.fderiv_right (by simp)
    have h1 := ((hD.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r
      (hc r)).clm_apply (hasDerivAt_const r v)
    have h2 := ((hW v (c r)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r
      ((hY.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (hc r))
    have hd := (hasDerivAt_id' r).smul (h1.sub h2)
    have he := radial_variation hY hW hlin hr (c r) v
    rw [show W (c r) = r • W u from hsmul _ _, fderiv_const_smul_field] at he
    rw [show fderiv ℝ (fderiv ℝ Y) (c r) (c r) = r • fderiv ℝ (fderiv ℝ Y) (c r) u from map_smul _ r u] at he
    simp only [smul_apply, Pi.smul_apply] at he
    have hc' : r • fderiv ℝ Y (c r) u = r • W u (Y (c r)) := by
      rw [← map_smul]
      exact (hr (c r)).trans (congrFun (hsmul u r) _)
    have hcv : r • fderiv ℝ (W v) (Y (c r)) (fderiv ℝ Y (c r) u) =
        r • fderiv ℝ (W u) (Y (c r)) (W v (Y (c r))) := by
      rw [← map_smul, hc', map_smul, hcomm]
    convert hd using 1
    · rfl
    simp only [z, A, Function.comp_apply, Pi.sub_apply, map_smul, map_sub,
      map_zero, add_zero, one_smul, smul_sub, hcv]
    rw [eq_sub_iff_add_eq.mpr he]
    abel
  have h := linear_unique hA hz (by simp [z])
  simpa [z, c, sub_eq_zero] using h

end QS.Analytic
