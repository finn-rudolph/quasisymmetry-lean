module

public import QS.Proofs.CoreZeroSizes
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Split DK into a cross product and a linear remainder. A left inverse of e ↦ cross e suffices.
None of the derivatives below differentiates the fit. -/

@[expose] public section

namespace QS.CoreZero.Frame

open Set Filter Topology Asymptotics Background
open scoped ContDiff

noncomputable section

variable (c : Frame)

abbrev End3 := E3 →L[ℝ] E3

def axial : End3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => !₂[M (EuclideanSpace.single 1 1) 2,
        M (EuclideanSpace.single 2 1) 0, M (EuclideanSpace.single 0 1) 1]
      map_add' := by
        intro a b
        apply E3.ext3 <;> simp
      map_smul' := by
        intro t a
        apply E3.ext3 <;> simp }

def sk : E3 →L[ℝ] End3 :=
  LinearMap.toContinuousLinearMap
    { toFun := crossLeftCLM
      map_add' := by
        intro a b
        ext1 w
        simp [crossLeftCLM_apply, cross_add_left]
      map_smul' := by
        intro t a
        ext1 w
        simp [crossLeftCLM_apply, cross_smul_left] }

theorem axial_sk (e : E3) : axial (crossLeftCLM e) = e := by
  change !₂[crossLeftCLM e (EuclideanSpace.single 1 1) 2,
    crossLeftCLM e (EuclideanSpace.single 2 1) 0,
    crossLeftCLM e (EuclideanSpace.single 0 1) 1] = e
  apply E3.ext3 <;> simp [crossLeftCLM_apply, cross_apply_zero, cross_apply_one, cross_apply_two]

def projSkew : End3 →L[ℝ] End3 := ContinuousLinearMap.id ℝ End3 - sk.comp axial
def axisField := axial ∘ c.dk
def loss := projSkew ∘ c.dk
def helic := dot c.b.K c.axisField
def spin := dot c.T c.axisField
def lossEntry (X Y : VF) := dot Y fun x => c.loss x (X x)

theorem proj_axis (e : E3) : projSkew (crossLeftCLM e) = 0 := by
  rw [projSkew, sub_apply, ContinuousLinearMap.comp_apply, axial_sk]
  exact sub_self _

theorem sAxis : c.Smooth c.axisField := axial.contDiff.comp_contDiffOn c.sdk
theorem sLoss : c.Smooth c.loss := projSkew.contDiff.comp_contDiffOn c.sdk
theorem sHelic : c.Smooth c.helic := c.prod c.sK c.sAxis
theorem loss_eq (x : E3) (X : VF) :
    c.loss x (X x) = D X c.b.K x - cross (c.axisField x) (X x) := by
  change (c.dk x - crossLeftCLM (c.axisField x)) (X x) = _
  rw [sub_apply, crossLeftCLM_apply]
  rfl

theorem small_helic : c.Small c.helic := by
  have h : c.Small (dot c.b.K (axial ∘ c.remainder)) :=
    c.inner_bound c.sK (c.post_bound axial (g := c.s) c.small_rem)
  refine h.congr ?_
  intro x _
  simp only [helic, dot, Function.comp_apply, remainder, map_sub, axial_sk, inner_sub_right,
    axisField, axis, fitAxis, real_inner_smul_right, turn, real_inner_comm (cross _ _)]
  rw [inner_cross_self_left, mul_zero, sub_zero]

variable {g : Scalar}

theorem low_loss (hs : c.s =O[atTop] g) : c.Low g c.loss := by
  have h : c.Small (projSkew ∘ c.remainder) := c.post_bound projSkew (g := c.s) c.small_rem
  refine Low.of_step hs c.sLoss (h.congr ?_) ?_
  · intro x _
    simp [loss, remainder, proj_axis]
  · intro X hx
    exact ((c.band_dk hs X hx).post projSkew).congr (c.d_post projSkew c.sdk X).symm

theorem low_lossEntry (hs : c.s =O[atTop] g) {X Y : VF} (hx : c.Smooth X) (hy : c.Smooth Y) :
    c.Low g (c.lossEntry X Y) :=
  ((c.low_loss hs).eval hs hx).inner hs hy

theorem low_helic (hs : c.s =O[atTop] g) : c.Low g c.helic := by
  refine Low.of_step hs c.sHelic c.small_helic ?_
  intro X hx
  have h : c.Band g (D X c.axisField) :=
    ((c.band_dk hs X hx).post axial).congr (c.d_post axial c.sdk X).symm
  refine ((h.inner hs c.sK).add (c.low_lossEntry hs hx c.sAxis).toBand).congr ?_
  intro x hy
  rw [helic, c.d_dot X c.sK c.sAxis hy, Pi.add_apply, lossEntry, dot, dot, dot, c.loss_eq x,
    inner_sub_right, real_inner_comm (cross _ _), inner_cross_self_left, sub_zero]
  rw [real_inner_comm (D X c.b.K x)]

theorem kNN (x : E3) : dot c.N (D c.N c.b.K) x = c.lossEntry c.N c.N x := by
  rw [lossEntry, dot, dot, c.loss_eq, inner_sub_right, real_inner_comm (cross _ _),
    inner_cross_self_right, sub_zero]

theorem kLL (x : E3) : dot c.L (D c.L c.b.K) x = c.lossEntry c.L c.L x := by
  rw [lossEntry, dot, dot, c.loss_eq, inner_sub_right, real_inner_comm (cross _ _),
    inner_cross_self_right, sub_zero]

theorem kNL {x : E3} (hx : x ∈ c.patch) :
    dot c.L (D c.N c.b.K) x = c.lossEntry c.N c.L x + c.spin x := by
  simp only [lossEntry, spin, dot, c.loss_eq, inner_sub_right]
  rw [real_inner_comm (cross _ _), inner_cross_eq, c.NL hx, real_inner_comm (c.T x), sub_add_cancel]

theorem kLN {x : E3} (hx : x ∈ c.patch) :
    dot c.N (D c.L c.b.K) x = c.lossEntry c.L c.N x - c.spin x := by
  simp only [lossEntry, spin, dot, c.loss_eq, inner_sub_right]
  rw [real_inner_comm (cross _ _), inner_cross_eq, c.LN hx, inner_neg_right,
    real_inner_comm (c.T x), sub_neg_eq_add, add_sub_cancel_right]

end

end QS.CoreZero.Frame
