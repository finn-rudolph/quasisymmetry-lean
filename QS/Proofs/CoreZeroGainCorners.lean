module

public import QS.Proofs.CoreZeroGainProjector
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Cancellation of the antisymmetric part of the two commutators
on a symmetric Hessian. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run) {f : Field}

theorem horN {x} (h : x ∈ r.frame.patch) : r.horizontal r.BN x = -r.α x := by
  have k := r.frame.constant_self r.frame.sN (fun _ hx => r.frame.NN hx) h
  change inner ℝ (r.N x) (D r.b.B r.N x) = 0 at k
  simp only [horizontal,BN,bracket,α,dot,Pi.sub_apply]
  rw [real_inner_comm (r.N x),inner_sub_right,k,zero_sub]

theorem verL {x} (h : x ∈ r.frame.patch) : r.verticalPart r.BL x = -r.ε x := by
  have k := r.frame.constant_self r.frame.sL (fun _ hx => r.frame.unitL hx) h
  change inner ℝ (r.L x) (D r.b.B r.L x) = 0 at k
  simp only [verticalPart,BL,bracket,ε,dot,Pi.sub_apply]
  rw [real_inner_comm (r.L x),inner_sub_right,k,zero_sub]

theorem mixed {x} (h : x ∈ r.frame.patch) :
    r.horizontal r.BL x + r.verticalPart r.BN x = -r.β x-r.δ x := by
  have k := r.frame.constant_dot r.frame.sL r.frame.sN (fun _ _ => r.frame.orth _) h
  change inner ℝ (r.L x) (D r.b.B r.N x) + inner ℝ (D r.b.B r.L x) (r.N x) = 0 at k
  simp only [horizontal,verticalPart,BN,BL,bracket,β,δ,dot,Pi.sub_apply,inner_sub_left]
  rw [real_inner_comm (r.L x) (D r.b.B r.N x),real_inner_comm (D r.L r.b.B x),
    real_inner_comm (D r.N r.b.B x)]
  linarith only [k]

def shortCorners (f : Field) := fixed (r.horizontal r.BN)*r.x (r.x f) +
  fixed (r.verticalPart r.BN)*r.x (r.y f) +
    (fixed (r.horizontal r.BL)*r.y (r.x f) + fixed (r.verticalPart r.BL)*r.y (r.y f))

theorem ordStress (p : r.Order 0 f) : r.Order 2 (r.stress f) :=
  (((((p.act r.frame.sN).act r.frame.sN).mul (r.fixed_sm r.sα)).add
    (((p.act r.frame.sL).act r.frame.sN).mul (r.fixed_sm r.sβ))).add
    (((p.act r.frame.sN).act r.frame.sL).mul (r.fixed_sm r.sδ))).add
    (((p.act r.frame.sL).act r.frame.sL).mul (r.fixed_sm r.sε))

theorem ordShort (p : r.Order 0 f) : r.Order 2 (r.shortCorners f) :=
  ((((p.act r.frame.sN).act r.frame.sN).mul (r.fixed_sm (r.frame.prod r.sBN r.frame.sN))).add
    (((p.act r.frame.sL).act r.frame.sN).mul (r.fixed_sm (r.frame.prod r.sBN r.frame.sL)))).add
    ((((p.act r.frame.sN).act r.frame.sL).mul (r.fixed_sm (r.frame.prod r.sBL r.frame.sN))).add
      (((p.act r.frame.sL).act r.frame.sL).mul (r.fixed_sm (r.frame.prod r.sBL r.frame.sL))))

theorem short_eq (p : r.Mild 0 f) :
    r.Cong 1 (r.shortCorners f) (-r.stress f) := by
  have s := r.fixed_sm ((r.frame.prod r.sBN r.frame.sL).add r.sβ)
  have e : r.Mild 1 (r.x (r.y f)-r.y (r.x f)) := Cong.turn p r.frame.sN r.frame.sL
  apply (e.mul s).eq (g := r.shortCorners f - -r.stress f) ((r.ordShort p.ord).sm.sub (r.ordStress p.ord).sm.neg)
  intro z _ x hx
  have a := r.mixed hx
  simp only [shortCorners,stress,fixed,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.neg_apply,
    show r.frame.L = r.L from rfl,show dot r.BN r.L = r.verticalPart r.BN from rfl,
    r.horN hx,r.verL hx,eq_sub_of_add_eq a]
  ring

theorem cornersU : r.Cong 1 (r.corners r.phi) (-r.stress r.phi) :=
  ((projectU r.basicU r.basicDU r.frame.sN r.sBN).add
    (projectU r.basicU r.basicDU r.frame.sL r.sBL)).trans (r.short_eq r.mildU)

theorem lapRate : r.Cong 1 (r.lap (r.d r.phi)) (4*r.stress r.phi) := by
  have a := (r.commLap r.mildU).trans ((Cong.refl _).add (r.cornersU.mul r.smTwo))
  exact ((a.symm.trans r.dLapR).sub (Cong.refl (2*(-r.stress r.phi)))).shift
    (by rw [add_sub_cancel_right]) |>.eq (by ring)

end Run


end
end QS.CoreZero.Orbit
