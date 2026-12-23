module

public import QS.Proofs.CoreZeroElliptic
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

/-! The two estimates furnished by the trace and the Hessian minorant. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


variable {b} {t v A : ℝ} {i : Bool} {x : E3}

theorem Disk.bar_totals (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t)
    (hx : x ∈ b.slow i v) (h : b.Below i v A) :
    let R := b.steepness x * ‖fderiv ℝ (fderiv ℝ (b.side i)) x‖
    A * ‖fderiv ℝ b.X x‖^2 ≤ |traceD b.Ψ x| + 3 * R ∧
    ‖fderiv ℝ (fderiv ℝ b.Ψ) x‖ ≤
      9 * (|traceD b.Ψ x| + 4 * (R + |A| * ‖fderiv ℝ b.X x‖^2)) := by
  intro R
  obtain ⟨σ,hs,he⟩ := d.minorant hv hl hx h
  have nn : 0 ≤ b.steepness x := by unfold steepness; positivity
  have r : 0 ≤ R := mul_nonneg nn (norm_nonneg (fderiv ℝ (fderiv ℝ (b.side i)) x))
  have lb (w : E3) : -(R * ‖w‖^2) + A * (fderiv ℝ (b.side i) x w)^2 ≤ σ * hess b.Ψ x w w := by
    apply le_trans _ (he w)
    refine add_le_add ?_ le_rfl
    have p := (abs_le.mp (hess_abs (b.side i) x w)).1
    unfold R
    linarith only [mul_le_mul_of_nonneg_left p nn]
  have op := b.fill.equilibrium.isOpen
  have hf := b.core.extended.primitive.smooth
  have ux := hx.1.1.1.1
  rw [← b.side_norm i]
  constructor
  · have test (k) := lb (unit3 k)
    simp only [unit3_norm,one_pow,mul_one] at test
    have le := le_abs_self (σ * traceD b.Ψ x)
    rw [abs_mul,hs,one_mul] at le
    conv_lhs at le => rw [traceD_sum op hf ux]
    rw [← PrimitiveRank.norm_gradient_eq,norm_sq_eq_sum3,gradient_apply,gradient_apply,gradient_apply]
    unfold unit3 at *
    linarith only [le,test 0,test 1,test 2]
  · apply hess_est op hf ux hs (by positivity)
    intro w
    have q := (fderiv ℝ (b.side i) x).le_opNorm w
    rw [Real.norm_eq_abs] at q
    have k := pow_le_pow_left₀ (abs_nonneg _) q 2
    rw [sq_abs,mul_pow] at k
    have l := mul_le_mul_of_nonneg_left k (abs_nonneg A)
    have e := mul_le_mul_of_nonneg_right (neg_abs_le A) (sq_nonneg (fderiv ℝ (b.side i) x w))
    linarith only [l,e,lb w]

theorem curvature_numbers {A C d j dx T H M : ℝ}
    (hc : 1 ≤ C) (hd : 0 ≤ d) (hj : 0 ≤ j)
    (dn : 1 ≤ C * dx^2) (up : dx^2 ≤ C)
    (hg : M ≤ C*d + H)
    (ht : T ≤ C * (j+d) + M/100)
    (ha : A*dx^2 ≤ T + 3 * (d*C))
    (hh : H ≤ 9 * (T + 4 * (d*C + |A| * dx^2))) :
    A ≤ 500*C^2 * (j+d) ∧ M ≤ 500*C^2 * (j+d+|A|) := by
  have cp := zero_lt_one.trans_le hc
  have c2 : C ≤ C^2 := by nlinarith
  have b1 := mul_nonneg cp.le hj
  have b2 := mul_nonneg cp.le hd
  have p := mul_nonneg cp.le (abs_nonneg A)
  constructor
  · by_cases neg : A ≤ 0
    · exact neg.trans (by positivity)
    have pos := lt_of_not_ge neg
    rw [abs_of_pos pos] at hh
    have k : A*dx^2 ≤ 10 * C * (j+d) := by linarith
    linarith only [mul_le_mul_of_nonneg_left dn pos.le,mul_le_mul_of_nonneg_left k cp.le,
      mul_nonneg (sq_nonneg C) (add_nonneg hj hd)]
  · have z := mul_le_mul_of_nonneg_left up (abs_nonneg A)
    have ez := mul_le_mul_of_nonneg_right c2 (add_nonneg (add_nonneg hj hd) (abs_nonneg A))
    linarith

end

end QS.CoreZero.Background
