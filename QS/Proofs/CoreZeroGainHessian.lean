module

public import QS.Proofs.CoreZeroGainVanish
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Reduction of the Hessian of u to its two harmonic entries.
Any smooth coefficient tending to zero contributes an offset. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

theorem mildPrincipal : r.Mild 1 r.principal :=
  ((((r.mildVS.mul r.smNegTwo).add
    ((r.mildU.step r.frame.sN).mul (r.fixed_sm r.sSX))).add
    ((r.mildU.step r.frame.sL).mul (r.fixed_sm r.sSY))).add
    ((r.mildZ.step r.frame.sN).mul (r.fixed_sm r.sSZ)))

theorem mildLap : r.Mild 1 (r.lap r.phi) :=
  Cong.use (Mild.raise r.matchPrincipal.le (by decide : 0 < 1)) r.mildPrincipal

variable {r} {a : RF} {X Y : VF}

theorem Vanish.xx (p : r.Vanish a) :
    r.Offset (fixed a*r.x (r.x r.phi)) :=
  ⟨_,_,p,Vanish.zero r,Cong.of_eq (by simp [diag,show fixed (0:RF) = 0 from rfl])⟩

theorem Vanish.xy (p : r.Vanish a) :
    r.Offset (fixed a*r.x (r.y r.phi)) :=
  ⟨_,_,Vanish.zero r,p,Cong.of_eq (by simp [diag,show fixed (0:RF) = 0 from rfl])⟩

theorem Vanish.yx (p : r.Vanish a) :
    r.Offset (fixed a*r.y (r.x r.phi)) :=
  ((Cong.turn r.mildU r.frame.sL r.frame.sN).adjust.mul p.sm).use p.xy

theorem Vanish.yy (p : r.Vanish a) :
    r.Offset (fixed a*r.y (r.y r.phi)) := by
  have k := ((Offset.low r.mildLap).mul p.sm).sub p.xx
  rwa [lap,mul_add,add_sub_cancel_left] at k

theorem Vanish.ax (p : r.Vanish a) (s : r.frame.Smooth X) :
    r.Offset (fixed a*act X (r.x r.phi)) := by
  have e := (Cong.turn r.mildU s r.frame.sN).trans
    (projectU r.basicU r.basicDU r.frame.sN s)
  apply (e.adjust.mul p.sm).use
  rw [mul_add,← mul_assoc,← mul_assoc]
  exact (p.right (r.frame.prod s r.frame.sN)).xx.add
    (p.right (r.frame.prod s r.frame.sL)).xy

theorem Vanish.ay (p : r.Vanish a) (s : r.frame.Smooth X) :
    r.Offset (fixed a*act X (r.y r.phi)) := by
  have e := (Cong.turn r.mildU s r.frame.sL).trans
    (projectU r.basicU r.basicDU r.frame.sL s)
  apply (e.adjust.mul p.sm).use
  rw [mul_add,← mul_assoc,← mul_assoc]
  exact (p.right (r.frame.prod s r.frame.sN)).yx.add
    (p.right (r.frame.prod s r.frame.sL)).yy

theorem Vanish.hessian (p : r.Vanish a) (s : r.frame.Smooth X) (t : r.frame.Smooth Y) :
    r.Offset (fixed a*act X (act Y r.phi)) := by
  apply ((projectU r.basicU r.basicDU s t).adjust.mul p.sm).use
  rw [mul_add,← mul_assoc,← mul_assoc]
  exact ((p.right (r.frame.prod t r.frame.sN)).ax s).add
    ((p.right (r.frame.prod t r.frame.sL)).ay s)

structure Parallel (r : Run) (X : VF) : Prop where
  sm : r.frame.Smooth X
  n : r.Vanish (r.horizontal X)
  l : r.Vanish (r.verticalPart X)

theorem Side.parallel (s : r.Side X) : r.Parallel X := by
  refine ⟨s.sm,Vanish.small (r.frame.prod s.sm r.frame.sN) ?_,
    Vanish.small (r.frame.prod s.sm r.frame.sL) ?_⟩
  · exact s.N.congr' (Eventually.of_forall fun _ => real_inner_comm _ _) (EventuallyEq.refl _ _)
  · exact s.L.congr' (Eventually.of_forall fun _ => real_inner_comm _ _) (EventuallyEq.refl _ _)

theorem Parallel.inside (p : r.Parallel Y) (s : r.frame.Smooth X) :
    r.Offset (act X (act Y r.phi)) :=
  (projectU r.basicU r.basicDU s p.sm).adjust.use ((p.n.ax s).add (p.l.ay s))

theorem Parallel.outer (p : r.Parallel X) (s : r.frame.Smooth Y) :
    r.Offset (act X (act Y r.phi)) :=
  (Cong.turn r.mildU p.sm s).adjust.use (p.inside s)

end Run


end
end QS.CoreZero.Orbit
