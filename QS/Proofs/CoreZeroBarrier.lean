module

public import QS.Proofs.CoreZeroCurvatureBound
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

/-! Reduction of the scalar comparison tests to a pointwise trace bound. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


structure LocalBounds (C : ℝ) (x : E3) : Prop where
  curved : fieldCurvature b.B x ≠ 0
  above : ‖fderiv ℝ b.X x‖ ≤ C
  below : 1 ≤ C * ‖fderiv ℝ b.X x‖
  sqabove : ‖fderiv ℝ b.X x‖^2 ≤ C
  sqbelow : 1 ≤ C * ‖fderiv ℝ b.X x‖^2
  second : ∀ i, ‖fderiv ℝ (fderiv ℝ (b.side i)) x‖ ≤ C
  current : |b.Jbar x| ≤ C * size b.Ψ x
  trace : |traceD b.Ψ x| ≤ C * (|b.Jbar x| + b.steepness x) + size b.Ψ x / 100

variable {b} {t v C A : ℝ} {i : Bool} {x : E3}

theorem Disk.local_estimate (d : b.Disk t) (hc : 1 ≤ C) (hv : v ∈ b.I) (hl : v ≤ t)
    (hx : x ∈ b.slow i v) (h : b.Below i v A) (k : b.LocalBounds C x) :
    A ≤ 500*C^2 * (|b.Jbar x| + b.steepness x) ∧
      size b.Ψ x ≤ 500*C^2 * (|b.Jbar x| + b.steepness x + |A|) := by
  obtain ⟨a,m⟩ := d.bar_totals hv hl hx h
  have nn : 0 ≤ b.steepness x := by unfold steepness; positivity
  have le := mul_le_mul_of_nonneg_left (k.second i) nn
  have p := d.dx_pos (b.solid_inc hl (b.level_solid v hx.1.1))
  have g : ‖fderiv ℝ b.Ψ x‖ ≤ C * b.steepness x := by
    rw [mul_comm,steepness]
    exact (div_mul_cancel₀ _ p.ne').symm.le.trans (mul_le_mul_of_nonneg_left k.above nn)
  apply curvature_numbers hc nn (abs_nonneg _) k.sqbelow k.sqabove
    (add_le_add g (le_refl ‖fderiv ℝ (fderiv ℝ b.Ψ) x‖)) k.trace
  · linarith only [a,le]
  linarith only [m,le]

theorem bounds_layer {r D : ℝ} (ht : t ∈ b.I) (hc : 1 ≤ C)
    (hr : t < r) (hd : 0 < D) (sq : b.Squeeze r D)
    (zero : ∀ x ∈ b.Γ, size b.Ψ x = 0)
    (h : ∀ x ∈ b.solid t, b.LocalBounds C x) :
    b.Layer t (500*C^2) := by
  have d : b.Disk t := by
    refine ⟨ht,fun x hx hn => ?_⟩
    have k := (h x hx).below
    simp [hn] at k
    linarith
  have lt : C ≤ 500*C^2 := by nlinarith
  refine ⟨d,hc.trans lt,⟨r,D,hr,hd,sq⟩,?_,?_,?_⟩
  · intro x hx
    have k := (h x (Or.inl hx)).current
    simpa only [zero _ hx,mul_zero,abs_nonpos_iff] using k
  · intro i v hv hl A ha
    obtain ⟨x,hx,_,e⟩ := d.big_max hv hl i
    rw [← e,← (d.slow_grad hl hx).2,← sq.face_eq hv (hl.trans_lt hr) hx.1]
    exact d.local_estimate hc hv hl hx ha (h _ (b.solid_inc hl (b.level_solid v hx.1.1)))
  intro x hx
  have k := h _ hx
  exact ⟨k.curved,k.above.trans lt,k.below.trans (mul_le_mul_of_nonneg_right lt (norm_nonneg _)),
    k.current.trans (mul_le_mul_of_nonneg_right lt (show 0 ≤ size b.Ψ x by unfold size; positivity))⟩

end

end QS.CoreZero.Background
