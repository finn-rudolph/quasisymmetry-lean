module

public import QS.Defs.NormalJets
public import QS.Proofs.RotationExampleFillings
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! Hessians and transverse ranks of the primitives in the examples of `PrimitiveRanks` and
`SingularDefectBounds` (`statements/PrimitiveRanks.md`, `statements/SingularDefectBounds.md`,
Witnesses).

* `finrank_range_zero`, `finrank_range_line`, `finrank_range_plane`: the rank of an operator on
  `E3` from its values.
* `fderiv_vec3_apply`: the derivative of a field `!₂[f₀, f₁, f₂]` from the three linear forms.
* `primitiveHessian_zero`, `primitiveRank_zero`: the flat primitive of the resonant example.
* `primitiveHessian_neg_s`, `primitiveRank_neg_s`: on `Γ` the primitive `-s` of the varying
  example has Hessian `v ↦ -(8 (v·x) x + 2 v₂ e_z)`, of rank two. -/

@[expose] public section

namespace QS.CoreExample

open FillingExample RotationExample Module

/-! ### Ranks of operators on `E3` -/

theorem finrank_range_zero {L : E3 →L[ℝ] E3} (hL : L = 0) :
    finrank ℝ (LinearMap.range L.toLinearMap) = 0 := by
  subst hL
  simp

theorem finrank_range_line {L : E3 →L[ℝ] E3} {n : E3} (hn : n ≠ 0)
    (hL : ∀ v, ∃ c : ℝ, L v = c • n) (hmem : ∃ v, L v = n) :
    finrank ℝ (LinearMap.range L.toLinearMap) = 1 := by
  have h : LinearMap.range L.toLinearMap = ℝ ∙ n := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      obtain ⟨c, hc⟩ := hL v
      exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      obtain ⟨v, hv⟩ := hmem
      exact ⟨v, hv⟩
  rw [h, finrank_span_singleton hn]

theorem finrank_range_plane {L : E3 →L[ℝ] E3} {e f : E3}
    (hind : LinearIndependent ℝ ![e, f])
    (hL : ∀ v, ∃ c d : ℝ, L v = c • e + d • f) (he : ∃ v, L v = e) (hf : ∃ v, L v = f) :
    finrank ℝ (LinearMap.range L.toLinearMap) = 2 := by
  have h : LinearMap.range L.toLinearMap = Submodule.span ℝ (Set.range ![e, f]) := by
    rw [Matrix.range_cons_cons_empty]
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      obtain ⟨c, d, hcd⟩ := hL v
      exact Submodule.mem_span_pair.2 ⟨c, d, hcd.symm⟩
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · obtain ⟨v, hv⟩ := he
        exact ⟨v, hv⟩
      · obtain ⟨v, hv⟩ := hf
        exact ⟨v, hv⟩
  rw [h, finrank_span_eq_card hind]
  simp

/-! ### Derivatives of explicit fields -/

theorem fderiv_vec3_apply {x : E3} {f0 f1 f2 : E3 → ℝ} {a0 b0 c0 a1 b1 c1 a2 b2 c2 : ℝ}
    (h0 : HasFDerivAt f0 (lin3 a0 b0 c0) x) (h1 : HasFDerivAt f1 (lin3 a1 b1 c1) x)
    (h2 : HasFDerivAt f2 (lin3 a2 b2 c2) x) (v : E3) :
    fderiv ℝ (fun y => (!₂[f0 y, f1 y, f2 y] : E3)) x v =
      !₂[a0 * v 0 + b0 * v 1 + c0 * v 2, a1 * v 0 + b1 * v 1 + c1 * v 2,
        a2 * v 0 + b2 * v 1 + c2 * v 2] := by
  have hd := differentiableAt_vec3 h0.differentiableAt h1.differentiableAt h2.differentiableAt
  apply ext3
  · rw [fderiv_apply_coord hd, vec3_apply0, ← lin3_apply]
    show fderiv ℝ f0 x v = _
    rw [h0.fderiv]
  · rw [fderiv_apply_coord hd, vec3_apply1, ← lin3_apply]
    show fderiv ℝ f1 x v = _
    rw [h1.fderiv]
  · rw [fderiv_apply_coord hd, vec3_apply2, ← lin3_apply]
    show fderiv ℝ f2 x v = _
    rw [h2.fderiv]

/-! ### The flat primitive -/

theorem gradient_zero_fun : gradient (fun _ : E3 => (0 : ℝ)) = fun _ => 0 := by
  funext x
  exact gradient_fun_const x 0

theorem primitiveHessian_zero (x : E3) : primitiveHessian (fun _ => 0) x = 0 := by
  unfold primitiveHessian
  rw [gradient_zero_fun]
  exact fderiv_const_apply 0

theorem primitiveRank_zero (x : E3) : primitiveRank (fun _ => 0) x = 0 :=
  finrank_range_zero (primitiveHessian_zero x)

/-! ### The primitive `-s` of the varying example -/

theorem hasFDerivAt_K (y : E3) :
    HasFDerivAt FillingExample.K (lin3 (8 * y 0) (8 * y 1) (4 * y 2)) y := by
  have hq := hasFDerivAt_q y
  have hz := d3_sq (hasFDerivAt_coord2 y)
  have h := d3_add (d3_mul (hasFDerivAt_lin3_const 4 y) (d3_sub hq (hasFDerivAt_lin3_const 1 y)))
    (d3_mul (hasFDerivAt_lin3_const 2 y) hz)
  refine (d3_congr h ?_ ?_ ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
  · ring
  · ring
  · ring
  · simp [FillingExample.K]

theorem gradient_neg_s_eq :
    gradient (-s) = fun y : E3 =>
      (!₂[-(y 0 * FillingExample.K y), -(y 1 * FillingExample.K y), -(2 * q y * y 2)] : E3) := by
  funext y
  exact gradient_neg_s y

theorem primitiveHessian_neg_s {x : E3} (hx : x ∈ Γ) (v : E3) :
    primitiveHessian (-s) x v =
      !₂[-(8 * x 0 * (x 0 * v 0 + x 1 * v 1)), -(8 * x 1 * (x 0 * v 0 + x 1 * v 1)),
        -(2 * v 2)] := by
  have hq : q x = 1 := hx.1
  have hz : x 2 = 0 := hx.2
  have hK : FillingExample.K x = 0 := by simp [FillingExample.K, hq, hz]
  unfold primitiveHessian
  rw [gradient_neg_s_eq]
  have h0 := d3_neg (d3_mul (hasFDerivAt_coord0 x) (hasFDerivAt_K x))
  have h1 := d3_neg (d3_mul (hasFDerivAt_coord1 x) (hasFDerivAt_K x))
  have h2 := d3_neg (d3_mul (d3_mul (hasFDerivAt_lin3_const 2 x) (hasFDerivAt_q x))
    (hasFDerivAt_coord2 x))
  rw [fderiv_vec3_apply h0 h1 h2 v]
  rw [hK, hq, hz]
  apply ext3 <;> simp <;> ring

theorem primitiveRank_neg_s {x : E3} (hx : x ∈ Γ) : primitiveRank (-s) x = 2 := by
  have hq : x 0 ^ 2 + x 1 ^ 2 = 1 := hx.1
  set e : E3 := !₂[x 0, x 1, 0]
  set f : E3 := !₂[0, 0, 1]
  have hind : LinearIndependent ℝ ![e, f] := by
    rw [LinearIndependent.pair_iff]
    intro c d hcd
    have h0 := congrArg (fun w : E3 => w 0) hcd
    have h1 := congrArg (fun w : E3 => w 1) hcd
    have h2 := congrArg (fun w : E3 => w 2) hcd
    simp [e, f] at h0 h1 h2
    refine ⟨?_, h2⟩
    have : c * (x 0 ^ 2 + x 1 ^ 2) = 0 := by
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp [h0, h1]
    rwa [hq, mul_one] at this
  refine finrank_range_plane hind (fun v => ⟨-(8 * (x 0 * v 0 + x 1 * v 1)), -(2 * v 2), ?_⟩)
    ⟨-(1 / 8 : ℝ) • e, ?_⟩ ⟨-(1 / 2 : ℝ) • f, ?_⟩
  · show primitiveHessian (-s) x v = _
    rw [primitiveHessian_neg_s hx]
    apply ext3 <;> simp [e, f] <;> ring
  · show primitiveHessian (-s) x _ = e
    rw [primitiveHessian_neg_s hx]
    apply ext3
    · simp [e]; linear_combination (x 0) * hq
    · simp [e]; linear_combination (x 1) * hq
    · simp [e]
  · show primitiveHessian (-s) x _ = f
    rw [primitiveHessian_neg_s hx]
    apply ext3 <;> simp [f]

end QS.CoreExample
