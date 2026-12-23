module

public import QS.Proofs.CoreZeroGainSpin
public import QS.Proofs.CoreZeroGainAlong
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import QS.Proofs.AngularDefectCurrent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Separate the longitudinal part of a frame commutator. The
transverse components are O(σ). The longitudinal derivative may be
controlled using the equations for V. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

theorem rateBlock' : r.here (dot r.L (D r.b.B r.N)) =O[sweep] r.S := by
  refine r.rateBlock.neg_left.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [r.location] with v hv
  have e := r.frame.constant_dot r.frame.sL r.frame.sN
    (fun _ _ => r.frame.orth _) hv.2
  have h := eq_neg_of_add_eq_zero_left e
  refine Eq.trans ?_ h.symm
  exact congrArg Neg.neg (real_inner_comm _ _)

theorem smallFN : r.here (r.flow r.L r.N) =O[sweep] r.S := by
  refine (r.rateBlock'.sub r.smallNL).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards with v
  exact congrArg (fun t => r.here (dot r.L (D r.b.B r.N)) v - t) (real_inner_comm _ _)

theorem smallNN' : r.here (r.flow r.N r.N) =O[sweep] r.S := by
  refine r.smallNN.neg_left.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [r.location] with v hv
  have d := r.frame.constant_self r.frame.sN (fun _ hx => r.frame.NN hx) hv.2
  let x := r.sample v.1 v.2
  change -dot r.frame.N (D r.frame.N r.frame.b.B) x =
    dot r.frame.N (D r.frame.b.B r.frame.N) x - dot (D r.frame.N r.frame.b.B) r.frame.N x
  rw [d,zero_sub]
  exact congrArg Neg.neg (real_inner_comm _ _)

structure Side (X : VF) : Prop where
  sm : r.frame.Smooth X
  N : r.here (dot r.N X) =O[sweep] r.S
  L : r.here (dot r.L X) =O[sweep] r.S

theorem smallDiag {X : VF} (s : r.frame.Smooth X)
    (h : ∀ x ∈ r.frame.patch, dot X X x = 1)
    (k : r.here (dot X (D X r.b.B)) =O[sweep] r.S) :
    r.here (dot X (bracket r.b.B X)) =O[sweep] r.S := by
  refine k.neg_left.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [r.location] with v hv
  have d := r.frame.constant_self s h hv.2
  let x := r.sample v.1 v.2
  change -inner ℝ (X x) (D X r.b.B x) = inner ℝ (X x) (D r.frame.b.B X x - D X r.b.B x)
  rw [inner_sub_right]
  exact ((congrArg (fun t => t - inner ℝ (X x) (D X r.b.B x)) d).trans (zero_sub _)).symm

theorem sideN : r.Side (bracket r.b.B r.N) := by
  refine ⟨r.frame.sBracket r.frame.sB r.frame.sN,
    r.smallDiag r.frame.sN (fun _ hx => r.frame.NN hx) r.smallNN,?_⟩
  refine (r.rateBlock'.sub r.smallLN).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards with v
  exact (inner_sub_right _ _ _).symm

theorem sideL : r.Side (bracket r.b.B r.L) := by
  refine ⟨r.frame.sBracket r.frame.sB r.frame.sL,?_,
    r.smallDiag r.frame.sL (fun _ hx => r.frame.unitL hx) r.smallLL⟩
  refine (r.rateBlock.sub r.smallNL).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards with v
  exact (inner_sub_right _ _ _).symm

variable {r} {X : VF} {f : Field} {j n : ℕ}

theorem Side.cost (s : r.Side X) (h : r.Order 0 f) (e : n+1 = j)
    (b : r.Jet (r.damp j) n (r.d f)) : r.Jet (r.damp j) n (act X f) := by
  have k := b.mul (r.fixed_sm ((r.frame.prod s.sm r.frame.sT).div
    r.frame.sSpeed fun _ hx => r.frame.speed_ne hx))
  have u := small_product (h.act r.frame.sN) (r.fixed_sm (r.frame.prod r.frame.sN s.sm)) s.N e
  have v := small_product (h.act r.frame.sL) (r.fixed_sm (r.frame.prod r.frame.sL s.sm)) s.L e
  refine ((k.add u).add v).eq (smAct s.sm h.sm) ?_
  intro z _ x hx
  have t := frame_deriv (r := r) hx (f z) (X x)
  rw [real_inner_comm (r.N x),real_inner_comm (r.L x)] at t
  exact t.symm

end Run

end
end QS.CoreZero.Orbit
