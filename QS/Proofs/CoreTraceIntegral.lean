module

public import QS.Proofs.CoreTraceCarleman
public import QS.Proofs.CoreTraceArray
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Integration of the smooth flux across the center. -/

public section
noncomputable section
namespace QS.CoreTrace.Radial
open Set Filter Topology CoreVariation MeasureTheory
open scoped ContDiff

variable {ι : Type} [Fintype ι] {x y : E3} {f : ι → E3 → ℝ}

/-- Integral of a derivative of a compactly supported C¹ scalar. -/
theorem pd_integral {g : E3 → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (i : Fin 3) : Integrable (pd i g) ∧ ∫ y, pd i g y = 0 := by
  let v : E3 := EuclideanSpace.single i 1
  have hi : Integrable (pd i g) :=
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  refine ⟨hi, ?_⟩
  have h0 : Integrable (fun z => fderiv ℝ (fun _ : E3 => (1 : ℝ)) z v * g z) := by
    simp
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := v) (f := fun _ : E3 => (1 : ℝ)) (g := g) h0
    (by simp only [one_mul]; exact hi)
    (by simpa only [one_mul] using hg.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun y _ => hg.differentiable one_ne_zero y)
  simpa only [one_mul, fderiv_const_apply, zero_apply, zero_mul, integral_zero, neg_zero, pd, v]
    using hh

theorem compact_of_outside {g : E3 → ℝ} (ho : ∀ y, 1 / 2 < dist y x → g y = 0) :
    HasCompactSupport g := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (1/2))
  intro y hy
  exact Metric.mem_closedBall.mpr (le_of_not_gt fun h => hy (ho y h))

/-- Auxiliary nonnegative continuous function supported where the weight
has base at least 2a. It is positive on a neighborhood of the center. -/
@[expose] def mask (a : ℝ) (x y : E3) := max (1 - 2 * a * radius x y) 0

theorem mask_cont (a : ℝ) (x : E3) : Continuous (mask a x) :=
  (continuous_const.sub (continuous_const.mul (radius_smooth x).continuous)).max continuous_const

@[expose] def testEnergy (a : ℝ) (x : E3) (f : ι → E3 → ℝ) (y : E3) :=
  mask a x y * energy f y

@[expose] def totalDiv (x : E3) (n : ℕ) (f : ι → E3 → ℝ) (y : E3) :=
  ∑ i, fluxDiv x n (f i) y

namespace Test
variable (ht : Test x f)
include ht

omit [Fintype ι] in
theorem pd_out (i : ι) (j : Fin 3) (y : E3) (hy : 1/2 < dist y x) : pd j (f i) y = 0 := by
  have hO : IsOpen {z : E3 | 1/2 < dist z x} := isOpen_lt continuous_const
    (continuous_id.dist continuous_const)
  exact (pd_congr hO (g := fun _ => 0) (fun z hz => ht.outside i z hz) j hy).trans
    (pd_const _ _)

omit [Fintype ι] in
theorem lap_out (i : ι) (y : E3) (hy : 1/2 < dist y x) : lap (f i) y = 0 := by
  have hO : IsOpen {z : E3 | 1/2 < dist z x} := isOpen_lt continuous_const
    (continuous_id.dist continuous_const)
  exact Finset.sum_eq_zero fun j _ =>
    (pd_congr hO (g := fun _ => 0) (fun z hz => ht.pd_out i j z hz) j hy).trans (pd_const _ _)

omit [Fintype ι] in
theorem flux_out (n : ℕ) (i : ι) (j : Fin 3) (y : E3) (hy : 1/2 < dist y x) :
    flux x n (f i) j y = 0 := by
  simp only [flux, mainFlux, endFlux, gradSq, ht.pd_out i _ y hy, ht.outside i y hy]
  simp

theorem div_out (n : ℕ) (y : E3) (hy : 1/2 < dist y x) : totalDiv x n f y = 0 := by
  have hO : IsOpen {z : E3 | 1/2 < dist z x} := isOpen_lt continuous_const
    (continuous_id.dist continuous_const)
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    (pd_congr hO (g := fun _ => 0) (fun z hz => ht.flux_out n i j z hz) j hy).trans (pd_const _ _)

theorem energy_out (y : E3) (hy : 1/2 < dist y x) : energy f y = 0 := by
  simp [energy, gradSq, ht.pd_out _ _ y hy, ht.outside _ y hy]

theorem energy_cont (a : ℝ) : Continuous (testEnergy a x f) :=
  (mask_cont a x).mul (continuous_finsetSum _ fun i _ =>
    (smooth_grad (ht.smooth i)).continuous.add ((ht.smooth i).continuous.pow 2))

theorem energy_int (a : ℝ) : Integrable (testEnergy a x f) :=
  (ht.energy_cont a).integrable_of_hasCompactSupport (compact_of_outside (x := x)
    fun y hy => by rw [testEnergy, ht.energy_out y hy, mul_zero])

theorem source_int : Integrable (source f) := by
  have hc : Continuous (source f) := continuous_finsetSum _ fun i _ =>
    (smooth_lap (ht.smooth i)).continuous.pow 2
  apply hc.integrable_of_hasCompactSupport
  exact compact_of_outside (x := x) fun y hy => by simp [source, ht.lap_out _ y hy]

theorem integral_div (n : ℕ) :
    Integrable (totalDiv x n f) ∧ ∫ y, totalDiv x n f y = 0 := by
  have hh := fun i j => pd_integral (flux_C1 n (ht.smooth i) (ht.flat i) j)
    (compact_of_outside (ht.flux_out n i j)) j
  have hi : ∀ i, Integrable (fluxDiv x n (f i)) := fun i =>
    integrable_finsetSum _ fun j _ => (hh i j).1
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  unfold totalDiv
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_eq_zero
  intro i _
  unfold fluxDiv
  rw [integral_finsetSum _ (fun j _ => (hh i j).1)]
  exact Finset.sum_eq_zero fun j _ => (hh i j).2

end Test
end QS.CoreTrace.Radial
end
