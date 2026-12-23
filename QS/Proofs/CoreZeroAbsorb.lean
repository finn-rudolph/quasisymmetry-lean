module

public import QS.Proofs.CoreZeroTubular
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.PrimitiveRankEstimates
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.PrimitiveRankLabel
import QS.Proofs.AxialStrengthLeaves
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import QS.Proofs.AngularDefect
import QS.Proofs.NonzeroJoinLines
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absorb the quadratic rotation error and estimate the current from the trace. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


variable {b} {L : ℝ} {x : E3}

theorem trace_numbers {T H M A j g y : ℝ} (l : 1 ≤ L) (a : 0 < A)
    (au : A ≤ L) (ad : A⁻¹ ≤ L) (hg : 0 ≤ g) (hm : g ≤ M)
    (hd : 0 < y) (hy : y ≤ L) (ht : |T| ≤ 3*H) (hh : H ≤ M)
    (s : M ≤ 1) (m : 100*L*M ≤ 1) (h : |T - A*j| ≤ L*(g + M^2)) :
    |j| ≤ 5*L^2 * M ∧ |T| ≤ 5*L^2 * (|j| + g/y) + M/100 := by
  have lp := zero_lt_one.trans_le l
  have p := hg.trans hm
  have z1 : 0 ≤ L*M := by positivity
  have z2 : L ≤ L^2 := by nlinarith
  constructor
  · have b := abs_sub_abs_le_abs_sub (A*j) T
    rw [abs_mul,abs_of_pos a,abs_sub_comm (A*j)] at b
    have c : A*|j| ≤ 3*M + 2*L*M := by
      have z : M^2 ≤ M := by nlinarith
      linarith [mul_le_mul_of_nonneg_left z lp.le,mul_le_mul_of_nonneg_left hm lp.le]
    have q : |j| ≤ (3*M + 2*L*M) / A := (le_div_iff₀ a).mpr (by rwa [mul_comm])
    rw [div_eq_inv_mul] at q
    refine q.trans ((mul_le_mul_of_nonneg_right ad (by positivity : 0 ≤ 3*M+2*L*M)).trans ?_)
    linarith [mul_le_mul_of_nonneg_right z2 p]
  · have b := abs_sub_abs_le_abs_sub T (A*j)
    rw [abs_mul,abs_of_pos a] at b
    have z : L*g ≤ L^2*(g/y) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hd).mpr
      linarith only [mul_le_mul_of_nonneg_left hy (mul_nonneg lp.le hg)]
    have le : A ≤ 5 * L^2 := by linarith [sq_nonneg L]
    have q := mul_nonneg (sq_nonneg L) (div_nonneg hg hd.le)
    linarith [mul_le_mul_of_nonneg_right le (abs_nonneg j),mul_le_mul_of_nonneg_right m p]

theorem point_bounds (hx : x ∈ b.U) (l : 1 ≤ L)
    (curve : fieldCurvature b.B x ≠ 0) (p : 0 < b.pairFn x)
    (au : b.pairFn x ≤ L) (ad : (b.pairFn x)⁻¹ ≤ L)
    (dx : 0 < ‖fderiv ℝ b.X x‖) (xu : ‖fderiv ℝ b.X x‖ ≤ L) (xd : ‖fderiv ℝ b.X x‖⁻¹ ≤ L)
    (second : ∀ i, ‖fderiv ℝ (fderiv ℝ (b.side i)) x‖ ≤ L)
    (s : size b.Ψ x ≤ 1) (m : 100*L*size b.Ψ x ≤ 1)
    (h : |traceD b.Ψ x - b.pairFn x * b.Jbar x| ≤ L * (‖fderiv ℝ b.Ψ x‖ + size b.Ψ x ^ 2)) :
    b.LocalBounds (5*L^2) x := by
  have g : ‖fderiv ℝ b.Ψ x‖ ≤ size b.Ψ x := le_add_of_nonneg_right
    (norm_nonneg (fderiv ℝ (fderiv ℝ b.Ψ) x))
  have hh : ‖fderiv ℝ (fderiv ℝ b.Ψ) x‖ ≤ size b.Ψ x := le_add_of_nonneg_left (norm_nonneg _)
  have sm := trace_numbers l p au ad (norm_nonneg _) g dx xu
    (traceD_le b.fill.equilibrium.isOpen b.core.extended.primitive.smooth hx) hh s m h
  have w : L ≤ 5*L^2 := by nlinarith
  have w' : L^2 ≤ 5*L^2 := by nlinarith
  have q := (inv_le_iff_one_le_mul₀ dx).mp xd
  have e := pow_le_pow_left₀ zero_le_one q 2
  rw [one_pow,mul_pow] at e
  refine ⟨curve,xu.trans w,?_,(pow_le_pow_left₀ dx.le xu 2).trans w',?_,
    fun i => (second i).trans w,sm.1,sm.2⟩
  · exact q.trans (mul_le_mul_of_nonneg_right w dx.le)
  exact e.trans (mul_le_mul_of_nonneg_right w' (sq_nonneg _))

end

end QS.CoreZero.Background
