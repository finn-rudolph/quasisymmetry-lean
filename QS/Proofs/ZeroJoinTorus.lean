module

public import QS.Defs.AngularAction
public import QS.Defs.RotationJets
public import QS.Proofs.PropagateFlow
import QS.Lib.FrenetCross
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.LinearCombination

/-! `ZeroPairingJoin` (`statements/ZeroPairingJoin.md`). The joining torus.

Order zero of the flat agreement gives `K = R` on the joining leaf. The action then moves
each point of the leaf along the rotation (uniqueness for `x' = R x`), so the leaf is invariant
under every rotation `rotatePoint o e v`, and so are its thickenings, since the rotations are
isometries. The flow argument uses the lemmas of `QS/Proofs/PropagateFlow.lean`. -/

public section

namespace QS

open Filter Topology Set Metric Real
open scoped ContDiff

/-- Order zero of the flat agreement: `K = R` on the set. -/
theorem eqOn_of_matchesRotationToAllOrders {S : Set E3} {K : E3 → E3} {o e : E3}
    (h : MatchesRotationToAllOrders S K o e) : Set.EqOn K (rotationField o e) S := by
  intro x hx
  have h0 := congrArg (fun L => L (fun i => Fin.elim0 i)) (h x hx 0)
  simp only [iteratedFDeriv_zero_apply, zero_apply, Pi.sub_apply]
    at h0
  exact sub_eq_zero.1 h0

private theorem rotateVector_coord (e : E3) (v : ℝ) (y : E3) (i : Fin 3) :
    rotateVector e v y i =
      cos v * y i + sin v * cross e y i + (1 - cos v) * inner ℝ y e * e i := by
  simp only [rotateVector, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- For unit `e`, Rodrigues' formula preserves lengths. -/
theorem norm_rotateVector {e : E3} (he : ‖e‖ = 1) (v : ℝ) (y : E3) :
    ‖rotateVector e v y‖ = ‖y‖ := by
  have he' : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 1 := by rw [← norm_sq_eq_coords, he, one_pow]
  have hcs := sin_sq_add_cos_sq v
  have h2 : ‖rotateVector e v y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_eq_coords, norm_sq_eq_coords]
    simp only [rotateVector_coord, cross_coord0, cross_coord1, cross_coord2, inner_eq_coords]
    linear_combination
      ((y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) - (y 0 * e 0 + y 1 * e 1 + y 2 * e 2) ^ 2) * hcs +
      (sin v ^ 2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) +
        (1 - cos v) ^ 2 * (y 0 * e 0 + y 1 * e 1 + y 2 * e 2) ^ 2) * he'
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- The rotations about a line are isometries. -/
theorem dist_rotatePoint {e : E3} (he : ‖e‖ = 1) (o : E3) (v : ℝ) (x y : E3) :
    dist (rotatePoint o e v x) (rotatePoint o e v y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, rotatePoint_eq_rotateCLM, rotatePoint_eq_rotateCLM,
    add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right, rotateCLM_apply,
    norm_rotateVector he]

/-- The rotation through a full turn is the identity. -/
theorem rotatePoint_add_two_pi (o e : E3) (v : ℝ) (x : E3) :
    rotatePoint o e (v + 2 * π) x = rotatePoint o e v x := by
  simp only [rotatePoint, rotateVector, cos_add_two_pi, sin_add_two_pi]

theorem rotateVector_add_two_pi (e : E3) (v : ℝ) (y : E3) :
    rotateVector e (v + 2 * π) y = rotateVector e v y := by
  simp only [rotateVector, cos_add_two_pi, sin_add_two_pi]

theorem rotateVector_zero (e y : E3) : rotateVector e 0 y = y := by
  simp [rotateVector]

/-- The group law of the rotations, by uniqueness for the linear flow. -/
theorem rotatePoint_add {e : E3} (he : ‖e‖ = 1) (o : E3) (v w : ℝ) (x : E3) :
    rotatePoint o e (v + w) x = rotatePoint o e v (rotatePoint o e w x) := by
  have hf : ∀ u, HasDerivAt (fun u => rotatePoint o e (u + w) x)
      (rotationField o e (rotatePoint o e (u + w) x)) u := by
    intro u
    have := (hasDerivAt_rotatePoint (o := o) he x (u + w)).scomp u
      ((hasDerivAt_id u).add_const w)
    simpa [Function.comp_def] using this
  have := ODE_solution_unique_univ (v := fun _ => rotationField o e) (s := fun _ => Set.univ)
    (K := ‖crossLeftCLM e‖₊) (t₀ := 0) (f := fun u => rotatePoint o e (u + w) x)
    (g := fun u => rotatePoint o e u (rotatePoint o e w x))
    (fun _ => (lipschitzWith_rotationField o e).lipschitzOnWith)
    (fun t => ⟨hf t, trivial⟩)
    (fun t => ⟨hasDerivAt_rotatePoint he _ t, trivial⟩)
    (by simp only [zero_add, rotatePoint_zero])
  exact congrFun this v

/-- On the joining leaf the action is the rotation, and the leaf is rotation invariant. -/
theorem flow_eq_rotatePoint_on_leaf {V : Set E3} {s : E3 → ℝ} {Φ : ℝ → E3 → E3}
    {K : E3 → E3} {o e : E3} {t₀ : ℝ} (act : IsFreeCircleAction V Φ K) (he : ‖e‖ = 1)
    (hs : ∀ x ∈ V, ∀ v : ℝ, s (Φ v x) = s x)
    (hK : Set.EqOn K (rotationField o e) (leaf V s t₀)) :
    ∀ x ∈ leaf V s t₀, ∀ v, Φ v x = rotatePoint o e v x := by
  intro x hx
  have hmem : ∀ v, Φ v x ∈ leaf V s t₀ := fun v =>
    ⟨act.image_eq v ▸ Set.mem_image_of_mem (Φ v) hx.1, (hs x hx.1 v).trans hx.2⟩
  have := ODE_solution_unique_univ (v := fun _ => rotationField o e) (s := fun _ => Set.univ)
    (K := ‖crossLeftCLM e‖₊) (t₀ := 0) (f := fun w => Φ w x) (g := fun w => rotatePoint o e w x)
    (fun _ => (lipschitzWith_rotationField o e).lipschitzOnWith)
    (fun t => ⟨by rw [← hK (hmem t)]; exact act.velocity x hx.1 t, trivial⟩)
    (fun t => ⟨hasDerivAt_rotatePoint he x t, trivial⟩)
    (by simp only [act.zero x hx.1, rotatePoint_zero])
  exact fun v => congrFun this v

theorem rotatePoint_mem_leaf {V : Set E3} {s : E3 → ℝ} {Φ : ℝ → E3 → E3}
    {K : E3 → E3} {o e : E3} {t₀ : ℝ} (act : IsFreeCircleAction V Φ K) (he : ‖e‖ = 1)
    (hs : ∀ x ∈ V, ∀ v : ℝ, s (Φ v x) = s x)
    (hK : Set.EqOn K (rotationField o e) (leaf V s t₀)) :
    ∀ x ∈ leaf V s t₀, ∀ v, rotatePoint o e v x ∈ leaf V s t₀ := by
  intro x hx v
  rw [← flow_eq_rotatePoint_on_leaf act he hs hK x hx v]
  exact ⟨act.image_eq v ▸ Set.mem_image_of_mem (Φ v) hx.1, (hs x hx.1 v).trans hx.2⟩

/-- A rotation-invariant set has rotation-invariant closed thickenings. -/
theorem rotatePoint_mem_cthickening {e : E3} (he : ‖e‖ = 1) {o : E3} {S : Set E3}
    (hS : ∀ x ∈ S, ∀ v, rotatePoint o e v x ∈ S) {r : ℝ} {x : E3}
    (hx : x ∈ cthickening r S) (v : ℝ) : rotatePoint o e v x ∈ cthickening r S := by
  rw [mem_cthickening_iff] at hx ⊢
  refine le_trans ?_ hx
  refine Metric.le_infEDist.2 fun y hy => ?_
  refine (Metric.infEDist_le_edist_of_mem (hS y hy v)).trans_eq ?_
  rw [edist_dist, edist_dist, dist_rotatePoint he]

/-- A rotation-invariant set has rotation-invariant open thickenings. -/
theorem rotatePoint_mem_thickening {e : E3} (he : ‖e‖ = 1) {o : E3} {S : Set E3}
    (hS : ∀ x ∈ S, ∀ v, rotatePoint o e v x ∈ S) {r : ℝ} {x : E3}
    (hx : x ∈ thickening r S) (v : ℝ) : rotatePoint o e v x ∈ thickening r S := by
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hx
  exact mem_thickening_iff.2 ⟨rotatePoint o e v z, hS z hz v, by rwa [dist_rotatePoint he]⟩

end QS
