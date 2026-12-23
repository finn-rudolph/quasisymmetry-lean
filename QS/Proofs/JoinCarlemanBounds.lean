module

public import QS.Proofs.JoinCarlemanEquations
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Tactic.Linarith
/-! From directional jet estimates to simultaneous squared inequalities on a
neighbourhood. The Laplacian bound uses the smaller size throughout. -/

public section

noncomputable section

namespace QS.JoinCarleman

open Filter Topology
open scoped ContDiff

open Asymptotics

variable {W : Set E3} {o : E3} {B U X G : Field} {m : Scalar} {u : Scalar}

private theorem from_sq {f : Field} (h : ∀ x, ‖f x‖ ^ 2 ≤ m x) :
    f =O[𝓝 o] (fun x => Real.sqrt (m x)) :=
  IsBigO.of_norm_le fun x => Real.le_sqrt_of_sq_le (h x)

private theorem from_mass {ι : Type} [Fintype ι] {v : ι → Field}
    (h : ∀ x, mass v x ≤ m x) (i : ι) :
    v i =O[𝓝 o] (fun x => Real.sqrt (m x)) :=
  from_sq fun x => (mass_le v x i).trans (h x)

private theorem to_mass {ι : Type} [Fintype ι] {v : ι → Field} (hm : ∀ x, 0 ≤ m x)
    (h : ∀ i, v i =O[𝓝 o] (fun x => Real.sqrt (m x))) :
    mass v =O[𝓝 o] m := by
  have a (i : ι) : (fun x => ‖v i x‖ ^ 2) =O[𝓝 o] m :=
    ((h i).norm_left.pow 2).congr_right fun x => Real.sq_sqrt (hm x)
  exact IsBigO.fun_sum fun i _ => a i

private theorem extract {f : Scalar} (h : f =O[𝓝 o] m) (hm : ∀ x, 0 ≤ m x) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 o, f x ≤ C * m x := by
  obtain ⟨C, hC⟩ := h.bound
  refine ⟨C, ?_⟩
  filter_upwards [hC] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hm x)] at hx
  exact (le_abs_self _).trans hx

theorem jet_smooth (hW : IsOpen W) (hU : ContDiffOn ℝ ∞ U W) (i : Option (Fin 3)) :
    ContDiffOn ℝ ∞ (jet U i) W := by
  cases i with
  | none => exact hU
  | some j => exact smooth_col hW hU j

theorem jet_zero {r : Scalar} (hW : IsOpen W) (ho : o ∈ W) (hr : ContDiffOn ℝ ∞ r W)
    (hU : Vanishes r o U) (i : Option (Fin 3)) : Vanishes r o (jet U i) := by
  cases i with
  | none => exact hU
  | some j =>
    filter_upwards [hU.deriv_zero hr hW ho] with x hx h
    simp [jet, col, hx h]

private theorem full_pair (hW : IsOpen W) (ho : o ∈ W)
    (hB : ContDiffOn ℝ ∞ B W) (hU : ContDiffOn ℝ ∞ U W)
    (h : ∀ x, mass (jet U) x + cost B (jet U) x ≤ m x) :
    Full W o (fun x => Real.sqrt (m x)) U ∧
    Full W o (fun x => Real.sqrt (m x)) (along B U) := by
  have a (i) : jet U i =O[𝓝 o] (fun x => Real.sqrt (m x)) :=
    from_mass (v := jet U) (fun x =>
      (le_add_of_nonneg_right (mass_nonneg (fun j => along B (jet U j)) x)).trans (h x)) i
  have b (i) : along B (jet U i) =O[𝓝 o] (fun x => Real.sqrt (m x)) :=
    from_mass (v := fun j => along B (jet U j))
      (fun x => (le_add_of_nonneg_left (mass_nonneg (jet U) x)).trans (h x)) i
  have hu : Full W o (fun x => Real.sqrt (m x)) U :=
    fun i => ⟨hW, ho, contDiffOn_const, hU, a none, a (some i)⟩
  exact ⟨hu, full_along hu hB fun i =>
    ⟨hW, ho, hB, smooth_col hW hU i, a (some i), b (some i)⟩⟩

private theorem full_grad (hW : IsOpen W) (ho : o ∈ W) (hu : ContDiffOn ℝ ∞ u W)
    (h : ∀ x, energy u x ≤ m x) :
    Full W o (fun x => Real.sqrt (m x)) (gradient u) := by
  have a : ∀ x, 0 ≤ hessSq u x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  intro i
  refine ⟨hW, ho, contDiffOn_const, contDiffOn_gradient hu hW, from_sq fun x =>
    (le_add_of_nonneg_right (a x)).trans (h x), ?_⟩
  exact from_mass (v := col (gradient u))
    (fun x => (le_add_of_nonneg_left (sq_nonneg ‖gradient u x‖)).trans (h x)) i

private theorem lap_sq (S : System W B U G) (ho : o ∈ W) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 o, lap (proj U G) x ^ 2 ≤ C * (mass (jet U) x + cost B (jet U) x) := by
  let p := fun x => mass (jet U) x + cost B (jet U) x
  have hp : ∀ x, 0 ≤ p x := fun x => add_nonneg (mass_nonneg _ x) (mass_nonneg _ x)
  obtain ⟨h, k⟩ := full_pair (m := p) S.op ho S.hB S.hU fun _ => le_rfl
  exact extract (((S.lap_bound h k).pow 2).congr_right fun x => Real.sq_sqrt (hp x)) hp

private theorem both_costs (S : System W B U G) (ho : o ∈ W)
    (hm : ∀ x, energy (proj U G) x + (mass (jet U) x + cost B (jet U) x) ≤ m x) :
    cost (binormal B G) (jet U) =O[𝓝 o] m ∧ cost₂ B (jet U) =O[𝓝 o] m := by
  have hp (x) : 0 ≤ mass (jet U) x + cost B (jet U) x :=
    add_nonneg (mass_nonneg _ x) (mass_nonneg _ x)
  have h0 (x) : 0 ≤ m x :=
    (add_nonneg (energy_nonneg _ x) (hp x)).trans (hm x)
  obtain ⟨h, k⟩ := full_pair (m := m) S.op ho S.hB S.hU fun x =>
    (le_add_of_nonneg_left (energy_nonneg _ _)).trans (hm x)
  have u := full_grad (m := m) S.op ho S.proj_smooth fun x =>
    (le_add_of_nonneg_right (hp x)).trans (hm x)
  have L : ContDiffOn ℝ ∞ (binormal B G) W := contDiffOn_cross S.hB S.hG
  have a := S.transport_full h k u
  constructor
  · apply to_mass h0
    intro i
    cases i with
    | none => exact (a 0).val
    | some j => exact (track_col h L a j).der
  · apply to_mass h0
    intro i
    cases i with
    | none => exact (k.track S.hB).der
    | some j => exact S.second_col h k u j

/-- Local constants in the order used by the absorption argument. -/
theorem System.bounds (S : System W B U G) (ho : o ∈ W) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ x in 𝓝 o,
      cost (binormal B G) (jet U) x ≤ C *
        (energy (proj U G) x + (mass (jet U) x + cost B (jet U) x)) ∧
      cost₂ B (jet U) x ≤ C * (energy (proj U G) x + (mass (jet U) x + cost B (jet U) x)) ∧
      lap (proj U G) x ^ 2 ≤ C * (mass (jet U) x + cost B (jet U) x) := by
  let p := fun x => mass (jet U) x + cost B (jet U) x
  let m := fun x => energy (proj U G) x + p x
  have hp (x) : 0 ≤ p x := add_nonneg (mass_nonneg _ x) (mass_nonneg _ x)
  have hm (x) : 0 ≤ m x := add_nonneg (energy_nonneg _ x) (hp x)
  obtain ⟨a, b⟩ := both_costs (m := m) S ho fun _ => le_rfl
  obtain ⟨A, ha⟩ := extract a hm
  obtain ⟨D, hd⟩ := extract b hm
  obtain ⟨R, hr⟩ := lap_sq S ho
  let C := max (max 1 A) (max D R)
  refine ⟨C, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  filter_upwards [ha, hd, hr] with x hx hy hz
  exact ⟨hx.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (hm x)),
    hy.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (hm x)),
    hz.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (hp x))⟩

end QS.JoinCarleman
