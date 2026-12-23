module

public import QS.Proofs.CoreZeroHighModes
import Mathlib.Analysis.Calculus.ContDiff.Operations
import QS.Lib.Vector3
import QS.Proofs.CoreZeroTubular
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The binormal Hessian slot as the real coefficient.
Its change along a circle is controlled by just three spatial jets
of the fitted error. This uses the angular action and not the pressure
transport of the real traces. -/

@[expose] public section

namespace QS.CoreZero.Frame

open Set Filter Topology Asymptotics Background
open scoped ContDiff

noncomputable section

variable (c : Frame)

/-- k, including the derivative of the frame. -/
def coupling := dot c.N (bracket c.L c.b.B)

theorem sCoupling : c.Smooth c.coupling := c.prod c.sN (c.sBracket c.sL c.sB)

theorem binormal_zero (i : ℕ) : c.v (c.p i) = 0 := c.hc.level i

theorem kn_zero (i : ℕ) : dot c.b.K c.N (c.p i) = 0 :=
  (mul_eq_zero.mp ((c.v_eq (c.mem i)).symm.trans (c.binormal_zero i))).resolve_left
    (c.speed_ne (c.mem i))

theorem orth (x : E3) : dot c.L c.N x = 0 := inner_cross_self_right _ _

theorem cross_diff (x : E3) (hx : x ∈ c.patch) :
    dot c.L (D c.L c.N) x + dot c.N (D c.L c.L) x = 0 := by
  have a : EqOn (dot c.L c.N) (fun _ => 0) c.patch := fun y _ => c.orth y
  have e := c.d_eq c.L a hx
  rw [c.d_dot _ c.sL c.sN hx] at e
  simp only [dot] at e ⊢
  rw [← real_inner_comm (D c.L c.L x) (c.N x)] at e
  exact e.trans (by simp [D])

theorem coupling_eq (i : ℕ) :
    D c.L c.v (c.p i) + c.height (c.p i) * c.coupling (c.p i) =
      -(c.speed (c.p i) * dot c.N (bracket c.b.K c.L) (c.p i)) := by
  have a := c.d_v (c.mem i) c.L
  simp only [drift,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,c.binormal_zero i,c.kn_zero i,
    mul_zero,zero_mul,add_zero] at a
  have r := congrArg (fun y => inner ℝ (c.N (c.p i)) (fderiv ℝ c.L (c.p i) y))
    (c.splitK (c.mem i))
  simp only [c.binormal_zero i,zero_smul,add_zero,map_sub,map_smul,inner_sub_right,
    real_inner_smul_right] at r
  have t := c.cross_diff _ (c.mem i)
  simp only [coupling,bracket,Pi.sub_apply,dot,D,inner_sub_right] at a t ⊢
  linear_combination a + r - c.u (c.p i)*t

theorem squareCost : c.JetCost (c.s*c.s) := by
  refine c.cost (z := c.p) ?_
  intro m hm
  obtain ⟨V, op, inc, _, C, _, bound⟩ := c.hs
  refine IsBigO.of_bound C ?_
  filter_upwards [c.hc.close V op inc] with i hi
  have h := bound _ hi 0 ⟨le_rfl,period_pos.le⟩ m (by omega)
  rw [c.b.core.extended.action.zero _ (c.sub (c.mem i)), sq] at h
  rw [Real.norm_of_nonneg (norm_nonneg _), Pi.mul_apply,norm_mul,s,norm_sizes]
  exact h

namespace JetCost

variable {c} {g : Scalar}

theorem bracketL (h : c.JetCost g) : c.Tiny g (bracket c.b.K c.L) := by
  refine (h.L.sub (h.skew.eval c.sL)).congr ?_
  intro x _
  simp only [bracket,turn,Pi.sub_apply,c.loss_eq x c.L]
  module

theorem relative (h : c.JetCost g) :
    c.test (D c.L c.v + c.height * c.coupling) =O[atTop] g := by
  have e : c.test (D c.L c.v + c.height * c.coupling) =
      -c.test (c.speed * dot c.N (bracket c.b.K c.L)) := funext c.coupling_eq
  rw [e]
  exact (c.prod_bound c.sSpeed (c.inner_bound c.sN h.bracketL.val)).neg_left

theorem invariantD {f : RF} (h : c.JetCost g) (s : c.Smooth f)
    (a : EqOn (D c.b.K f) (fun _ => 0) c.patch) :
    c.Tiny g (D c.b.K (D c.L f)) := by
  refine (h.bracketL.dir s).congr ?_
  intro x hx
  have e := c.commute c.sK c.sL s hx
  rw [c.d_eq c.L a hx,show D c.L (fun _ => (0:ℝ)) x = 0 by simp [D], sub_zero] at e
  exact e.symm

theorem primitive (h : c.JetCost g) : c.Tiny g (D c.b.K c.v) := by
  apply h.invariantD c.sΨ
  intro x hx
  rw [D,fderiv_eq_inner_gradient,c.b.core.extended.primitive.gradient_eq _ (c.sub hx)]
  exact inner_cross_self_right _ _

theorem slot_rate (h : c.JetCost g) :
    c.test (D c.b.K (D c.L c.v)) =O[atTop] g := by
  have e : EqOn (D c.b.K (D c.L c.v))
      (D c.L (D c.b.K c.v) + D (bracket c.b.K c.L) c.v) c.patch := by
    intro x hx
    rw [Pi.add_apply,← c.commute c.sK c.sL c.sv hx]
    ring
  rw [c.test_eq e]
  exact h.primitive.diff.add (h.bracketL.dir c.sv).val

end JetCost

theorem size_tends : Tendsto c.s atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [s,norm_sizes]
  intro V hv
  refine c.hc.near (P := fun x => size c.b.Ψ x ∈ V) ?_
  intro x hx
  exact (cont_size (b := c.b) (c.b.fill.axis.1 hx)) (by rwa [flat_size c.b _ hx])

theorem slot_small : c.Small (D c.L c.v) := c.small_twice c.L c.sL c.sL

theorem coupling_small : c.Small c.coupling := by
  have e := c.squareCost.relative.trans (Scale.left c.hc.bounded (Scale.refl _))
  have q : c.test (c.height*c.coupling) =O[atTop] c.s := by
    have r := e.sub (show c.test (D c.L c.v) =O[atTop] c.s from c.slot_small)
    change (c.test (D c.L c.v) + c.test (c.height*c.coupling) - c.test (D c.L c.v)) =O[atTop] c.s at r
    rwa [add_sub_cancel_left] at r
  have h : c.Smooth (c.height⁻¹) := c.sHeight.inv (fun _ hx => c.height_ne hx)
  refine Small.congr (c := c) (c.prod_bound h q) ?_
  intro x hx
  simp only [Pi.mul_apply,Pi.inv_apply,inv_mul_cancel_left₀ (c.height_ne hx)]

end
end QS.CoreZero.Frame
