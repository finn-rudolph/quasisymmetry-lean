module

public import QS.Proofs.CoreZeroGainSlots
import QS.Proofs.CoreZeroCoords
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Hessian norm on a critical sequence is comparable to the sum
of two explicitly observed magnitudes. Only the small-gradient part of
criticality is needed for the lower bound. -/

@[expose] public section

namespace QS.CoreZero.Frame

open Set Filter Topology Asymptotics Background
open scoped ContDiff

noncomputable section

variable {c : Frame} {g : Scalar}

theorem matrix_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → E3 →L[ℝ] E}
    (h : ∀ i, (fun j => f j (EuclideanSpace.single i 1)) =O[atTop] g) :
    f =O[atTop] g := by
  choose C pos b using fun i => (h i).exists_pos
  have cp := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (pos i).le)
  have a : ∀ᶠ j in atTop, ∀ i, ‖f j (EuclideanSpace.single i 1)‖ ≤ C i * ‖g j‖ :=
    eventually_all.mpr fun i => (b i).bound
  refine IsBigO.of_bound (3*∑ i, C i) ?_
  filter_upwards [a] with j hj
  rw [mul_assoc]
  apply norm_linear_le (by positivity)
  exact fun i => (hj i).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun i _ => (pos i).le) (Finset.mem_univ _)) (norm_nonneg _))

theorem Tests.hess (h : c.Tests g) :
    c.test (fderiv ℝ (fderiv ℝ c.b.Ψ)) =O[atTop] g := by
  apply matrix_bound
  intro i
  apply matrix_bound
  intro j
  let X : VF := fun _ => EuclideanSpace.single i 1
  let Y : VF := fun _ => EuclideanSpace.single j 1
  have a : c.test (D X (D Y c.b.Ψ)) =O[atTop] g :=
    h.second contDiffOn_const contDiffOn_const
  have e : c.test (D X (D Y c.b.Ψ)) =
      fun n => c.test (fderiv ℝ (fderiv ℝ c.b.Ψ)) n (X (c.p n)) (Y (c.p n)) := by
    funext n
    change D X (D Y c.b.Ψ) (c.p n) = _
    rw [c.d_D X (show c.Smooth Y from contDiffOn_const) c.sΨ (c.mem n)]
    simp [Y,D,test]
  rwa [e] at a

theorem Tests.size (h : c.Tests g) : c.s =O[atTop] g := by
  have x : (fun n => ‖c.test (fderiv ℝ c.b.Ψ) n‖) =O[atTop] g := h.gradient.norm_left
  have y : (fun n => ‖c.test (fderiv ℝ (fderiv ℝ c.b.Ψ)) n‖) =O[atTop] g := by
    obtain ⟨C,b⟩ := h.hess.bound
    apply IsBigO.of_bound C
    filter_upwards [b] with i hi
    rw [Real.norm_of_nonneg (norm_nonneg (c.test (fderiv ℝ (fderiv ℝ c.b.Ψ)) i))]
    exact hi
  have a := x.add y
  refine IsBigO.trans (IsBigO.of_bound' ?_) a
  filter_upwards with i
  rw [s,norm_sizes]
  exact (le_abs_self (CoreZero.size c.b.Ψ (c.p i)))

variable (c)

def signal (i : ℕ) := ‖CoreZero.shear c.b.B (c.p i)‖ + |D c.L c.v (c.p i)|
def discarded (i : ℕ) := ‖fderiv ℝ c.b.Ψ (c.p i)‖ + ‖c.s i‖^2
def guardSize (i : ℕ) : ℂ := ↑(c.signal i + c.discarded i)

theorem signal_nn (i : ℕ) : 0 ≤ c.signal i := add_nonneg (norm_nonneg _) (abs_nonneg _)
theorem discarded_nn (i : ℕ) : 0 ≤ c.discarded i := add_nonneg (norm_nonneg _) (sq_nonneg _)

theorem guard_eq (i : ℕ) : ‖c.guardSize i‖ = c.signal i + c.discarded i := by
  rw [guardSize,Complex.norm_real,Real.norm_of_nonneg (add_nonneg (c.signal_nn i) (c.discarded_nn i))]

theorem tests : c.Tests c.guardSize := by
  constructor
  · apply IsBigO.of_bound' (Eventually.of_forall fun i => ?_)
    rw [c.guard_eq]
    exact le_add_of_nonneg_of_le (c.signal_nn i) (le_add_of_nonneg_right (sq_nonneg _))
  · apply c.squareCost.skew.val.trans
    apply IsBigO.of_bound' (Eventually.of_forall fun i => ?_)
    rw [c.guard_eq,Pi.mul_apply,norm_mul,← sq]
    exact le_add_of_nonneg_of_le (c.signal_nn i) (le_add_of_nonneg_left (norm_nonneg _))
  · apply IsBigO.of_bound' (Eventually.of_forall fun i => ?_)
    rw [c.guard_eq,Real.norm_eq_abs]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (norm_nonneg _)) (c.discarded_nn i)
  · apply IsBigO.of_bound' (Eventually.of_forall fun i => ?_)
    rw [c.guard_eq]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (abs_nonneg _)) (c.discarded_nn i)

theorem discard : c.discarded =o[atTop] c.s := by
  have h : (fun i => ‖fderiv ℝ c.b.Ψ (c.p i)‖) =o[atTop] c.s := by
    refine IsLittleO.of_bound fun δ d => ?_
    filter_upwards [c.hc.small.bound d] with i hi
    rwa [Complex.norm_real] at hi
  have t : (fun i => ‖c.s i‖^2) =o[atTop] c.s := by
    apply IsLittleO.of_bound
    intro δ d
    filter_upwards [c.size_tends.norm.eventually
      (gt_mem_nhds (show ‖(0 : ℂ)‖ < δ by simpa using d))] with i hi
    rw [Real.norm_of_nonneg (sq_nonneg _),sq]
    exact mul_le_mul_of_nonneg_right (le_of_lt hi) (norm_nonneg _)
  exact h.add t

theorem size_of_signal : c.s =O[atTop] c.signal := by
  obtain ⟨C,hc,k⟩ := c.tests.size.exists_pos
  have d : 0 < 1/(2*C) := by positivity
  refine IsBigO.of_bound (2*C) ?_
  filter_upwards [k.bound,c.discard.bound d] with i h b
  rw [c.guard_eq] at h
  rw [Real.norm_of_nonneg (c.discarded_nn i),div_mul_eq_mul_div,one_mul] at b
  rw [Real.norm_of_nonneg (c.signal_nn i)]
  linarith only [h,(le_div_iff₀ (by positivity : 0 < 2*C)).mp b]

theorem signal_small : c.signal =O[atTop] c.s := by
  have h : c.test (CoreZero.shear c.b.B) =O[atTop] c.s := by
    obtain ⟨C,_,e⟩ := c.hc.modulus_bound c.hw c.hs
    refine IsBigO.of_bound C ?_
    filter_upwards [e] with i hi
    rw [s,norm_sizes]
    exact hi
  have t := h.norm_left.add (show c.test (D c.L c.v) =O[atTop] c.s from c.slot_small).norm_left
  simpa only [test,Pi.add_def,Function.comp_def,Real.norm_eq_abs,signal] using! t

end
end QS.CoreZero.Frame
