module

public import QS.Proofs.CoreVariationKit
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Passing from all ordered coordinate derivatives to the operator norm. Only small finite orders
are used. -/

public section

namespace QS.CoreZero

open CoreVariation Filter Set Topology
open scoped ContDiff

theorem norm_coord_le {v : E3} {C : ℝ} (h : ∀ i, |v i| ≤ C) :
    ‖v‖ ≤ 3 * C := by
  have he (i : Fin 3) : ‖v i • (EuclideanSpace.single i 1 : E3)‖ ≤ C := by
    simpa [norm_smul] using h i
  conv_lhs => rw [E3.eq_sum_single v]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (he 0) (he 1))) (he 2)).trans_eq (by ring))

theorem norm_linear_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E3 →L[ℝ] E} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, ‖M (EuclideanSpace.single i 1)‖ ≤ C) : ‖M‖ ≤ 3 * C := by
  refine M.opNorm_le_bound (by positivity) fun v => ?_
  have he (i : Fin 3) : ‖v i • M (EuclideanSpace.single i 1)‖ ≤ ‖v‖ * C := by
    rw [norm_smul]
    exact mul_le_mul (PiLp.norm_apply_le _ i) (h i) (norm_nonneg _) (norm_nonneg _)
  conv_lhs => rw [E3.eq_sum_single v, map_add, map_add, map_smul, map_smul, map_smul]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (he 0) (he 1))) (he 2)).trans_eq (by ring))

theorem norm_mlinear_le (n : ℕ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => E3) E3)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ l : Fin n → Fin 3,
      ∀ i, |M (fun k => EuclideanSpace.single (l k) 1) i| ≤ C) :
    ‖M‖ ≤ 3 ^ (n+1) * C := by
  induction n with
  | zero =>
    refine M.opNorm_le_bound (by positivity) fun m => ?_
    have he : m = fun k : Fin 0 => (EuclideanSpace.single (Fin.elim0 k) 1 : E3) := by
      funext k; exact k.elim0
    rw [he]
    simpa using norm_coord_le (h Fin.elim0)
  | succ n ih =>
    let A := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E3) E3
    have hl : ∀ i, ‖A M (EuclideanSpace.single i 1)‖ ≤ 3 ^ (n+1) * C := by
      intro i
      apply ih
      intro l r
      have he : Fin.cons (EuclideanSpace.single i 1 : E3)
          (fun k => (EuclideanSpace.single (l k) 1 : E3)) =
          fun k => (EuclideanSpace.single (Fin.cons (α := fun _ => Fin 3) i l k) 1 : E3) := by
        funext k
        cases k using Fin.cases <;> simp
      rw [show A M (EuclideanSpace.single i 1) (fun k => EuclideanSpace.single (l k) 1) =
          M (fun k => (EuclideanSpace.single (Fin.cons (α := fun _ => Fin 3) i l k) 1 : E3)) from congrArg M he]
      exact h _ _
    rw [← A.norm_map M]
    exact (norm_linear_le (M := A M) (by positivity) hl).trans_eq (by ring)

theorem partial_iterated {U : Set E3} {X : E3 → E3} (op : IsOpen U)
    (h : ContDiffOn ℝ ∞ X U) {n : ℕ} (l : Fin n → Fin 3) (i : Fin 3)
    {x : E3} (hx : x ∈ U) :
    pds (List.ofFn l) (comp X i) x =
      iteratedFDeriv ℝ n X x (fun k => EuclideanSpace.single (l k) 1) i := by
  induction n generalizing x with
  | zero => simp [pds_nil, comp, iteratedFDeriv_zero_apply]
  | succ n ih =>
    have hd (y : E3) (hy : y ∈ U) : DifferentiableAt ℝ (iteratedFDeriv ℝ n X) y :=
      ((h.contDiffAt (op.mem_nhds hy)).iteratedFDeriv_right (m := 1) (i := n)
        (by simp)).differentiableAt (by simp)
    let m := fun k : Fin (n+1) => (EuclideanSpace.single (l k) 1 : E3)
    let T := fun y => iteratedFDeriv ℝ n X y (Fin.tail m)
    have ht : DifferentiableAt ℝ T x :=
      (hd _ hx).continuousMultilinear_apply_const _
    have eq : pds (List.ofFn (fun j : Fin n => l j.succ)) (comp X i) =ᶠ[𝓝 x] comp T i := by
      filter_upwards [op.mem_nhds hx] with y hy
      exact ih (Fin.tail l) hy
    rw [List.ofFn_succ, pds_cons, (hd x hx).iteratedFDeriv_succ_apply_left' (m := m)]
    unfold pd
    rw [eq.fderiv_eq]
    exact pd_comp ht (l 0) i

theorem norm_deriv_le {U : Set E3} {X : E3 → E3} (op : IsOpen U)
    (h : ContDiffOn ℝ ∞ X U) {n : ℕ} {x : E3} (hx : x ∈ U)
    {C : ℝ} (hc : 0 ≤ C) (hp : ∀ l : Fin n → Fin 3,
      ∀ i, |pds (List.ofFn l) (comp X i) x| ≤ C) :
    ‖iteratedFDeriv ℝ n X x‖ ≤ 3 ^ (n+1) * C :=
  norm_mlinear_le n _ hc fun l i => by rw [← partial_iterated op h l i hx]; exact hp l i

end QS.CoreZero
