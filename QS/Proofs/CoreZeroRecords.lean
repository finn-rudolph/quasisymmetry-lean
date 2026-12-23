module

public import QS.Proofs.CoreZeroZone
import QS.Proofs.CoreZeroBounds
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefect
import QS.Proofs.NonzeroJoinLines
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import QS.Proofs.PrimitiveRankZero
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Construct the critical arc sequence from scalar support estimates, with all choices of label
and phase allowed. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)

open Metric Asymptotics

def margin (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem margin_pos (j : ℕ) : 0 < margin j := by unfold margin; positivity
theorem margin_zero : Tendsto margin atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

variable {b} {W : Set E3} {t C : ℝ} {p : ℕ → E3}

theorem test_critical {D : ℕ → Set ℝ} {c : ℕ → ℝ → E3}
    (hw : b.Ready W) (arcs : ∀ j, b.Arc W t (D j) (c j))
    (h : ∀ j, ∀ v ∈ D j, ∀ u ∈ Icc 0 period, b.TestAt
      (thickening (margin j) b.Γ ∩ W) t C (margin j) (b.Φ u (c j v)))
    (v : ℕ → ℝ) (hv : ∀ j, v j ∈ D j) :
    b.CriticalOrbits W (fun j => c j (v j)) := by
  intro u hu
  let p := b.atPhase (fun j => c j (v j)) u
  have test (j) : b.TestAt (thickening (margin j) b.Γ ∩ W) t C (margin j) (p j) :=
    h j _ (hv j) _ (hu j)
  have lift (j) := (arcs j).critical_lift hw (hv j) (u j)
  have no (j) : 0 < |b.JN (p j)| :=
    pos_of_mul_pos_right ((size_nonneg _ _).trans_lt (test j).steep) (margin_pos j).le
  change b.Critical W p
  refine ⟨fun j => ⟨(test j).mem.2,(test j).speed.1.2⟩,fun j => (test j).curved,
    fun j => (test j).speed.2,fun j => (lift j).2.1,fun j => (lift j).2.2.1,
    fun j => (lift j).2.2.2,?_,?_,?_,?_,?_⟩
  · intro V hv hΓ
    obtain ⟨δ,pos,inc⟩ := (PrimitiveRank.isCompact_core b.fill).exists_cthickening_subset_open hv hΓ
    filter_upwards [margin_zero.eventually (gt_mem_nhds pos)] with j hj
    exact inc (cthickening_mono (le_of_lt hj) b.Γ
      (thickening_subset_cthickening _ _ (test j).mem.1))
  · refine IsLittleO.of_bound fun r hr => ?_
    filter_upwards [margin_zero.eventually (gt_mem_nhds hr)] with j hj
    rw [norm_sizes, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact (test j).small.le.trans (mul_le_mul_of_nonneg_right hj.le (size_nonneg _ _))
  · refine IsLittleO.of_bound fun r hr => ?_
    filter_upwards [margin_zero.eventually (gt_mem_nhds hr)] with j hj
    rw [norm_sizes, normalD, Complex.norm_real, Real.norm_eq_abs]
    exact (test j).steep.le.trans (mul_le_mul_of_nonneg_right hj.le (abs_nonneg _))
  · exact Eventually.of_forall fun j => Complex.ofReal_ne_zero.mpr (abs_pos.mp (no j))
  · refine IsBigO.of_bound C (Eventually.of_forall fun j => ?_)
    rw [normalD, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (test j).slope.le

theorem Records.arcs (ha : MagneticTimeAnalytic) (hw : b.Ready W) (h : b.Records t) :
    ∃ D c, b.Arcs W t D c := by
  obtain ⟨C, _, bd⟩ := h
  have ex (j : ℕ) : ∃ D c, b.Arc W t D c ∧ ∀ v ∈ D, ∀ u ∈ Icc 0 period,
      b.TestAt (thickening (margin j) b.Γ ∩ W) t C (margin j) (b.Φ u (c v)) := by
    have inc := self_subset_thickening (margin_pos j) b.Γ
    obtain ⟨x,hx,hp,he⟩ := bd _ (isOpen_thickening.inter hw.open_fit)
      (subset_inter inc hw.around) _ (margin_pos j)
    exact Records.arc ha hw isOpen_thickening hx hp he
  choose D c a k using ex
  exact ⟨D,c,a,test_critical hw a k⟩

end

end QS.CoreZero.Background
