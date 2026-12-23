module

public import QS.Proofs.CoreZeroGainDirect
public import QS.Proofs.CoreZeroGainStressRate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Differentiate the sixth pressure equation with its lower
remainder retained. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

structure Rate (r : Run) (f g : Field) : Prop where
  sm : r.Sm f
  cost : r.Weak 2 (r.d f-g)

variable {r : Run} {f g h k : Field} {a b : RF}

namespace Rate

theorem of_weak (s : r.Sm f) (p : r.Weak 2 (r.d f)) : r.Rate f 0 :=
  ⟨s,by rwa [sub_zero]⟩

theorem right (p : r.Rate f g) : r.Sm g := by
  have t : r.Sm (r.d f - (r.d f - g)) := (smAct r.frame.sB p.sm).sub p.cost.sm
  rwa [sub_sub_cancel] at t

theorem add (p : r.Rate f g) (q : r.Rate h k) : r.Rate (f+h) (g+k) := by
  have s : r.Sm (f+h) := p.sm.add q.sm
  refine ⟨s,(p.cost.add q.cost).eq ((smAct r.frame.sB s).sub (p.right.add q.right)) ?_⟩
  rw [← add_sub_add_comm]
  exact (r.act_add _ p.sm q.sm).flip.minus (same.self _ _)

theorem sub (p : r.Rate f g) (q : r.Rate h k) : r.Rate (f-h) (g-k) := by
  have s : r.Sm (f-h) := p.sm.sub q.sm
  refine ⟨s,(p.cost.sub q.cost).eq ((smAct r.frame.sB s).sub (p.right.sub q.right)) ?_⟩
  rw [sub_sub_sub_comm]
  exact (r.act_sub _ p.sm q.sm).flip.minus (same.self _ _)

theorem two (p : r.Rate f g) : r.Rate (2*f) (2*g) := by rw [two_mul,two_mul]; exact p.add p

theorem six (p : r.Rate f g) : r.Rate (6*f) (6*g) := by
  rw [show (6:Field)*f = 2*f+2*f+2*f by ring,show (6:Field)*g = 2*g+2*g+2*g by ring]
  exact (p.two.add p.two).add p.two

theorem use (p : r.Rate f g) (h : r.Mild 1 f) : r.Weak 2 g := by
  simpa only [sub_sub_cancel] using h.rate.weak.sub p.cost

end Rate

variable (r)

theorem rateLeading : r.Rate r.leading (fixed r.pivot*(fixed r.c*r.x (r.x r.chi))) := by
  have s := r.fixed_sm r.sPivot
  have q := ((r.ordU.act r.frame.sN).act r.frame.sN).mul s
  have w := (dXX (r := r)).add r.weakXX
  rw [sub_add_sub_cancel] at w
  have e := (w.mul s).add ((weakHessian r.frame.sN r.frame.sN).mul (smAct r.frame.sB s))
  refine ⟨q.sm,e.eq ((smAct r.frame.sB q.sm).sub
    (s.mul ((r.fixed_sm r.sC).mul (smAct r.frame.sN (smAct r.frame.sN r.ordV.sm))))) ?_⟩
  rw [mul_sub,sub_add_eq_add_sub]
  exact (r.act_mul _ s (smAct r.frame.sN (smAct r.frame.sN r.ordU.sm))).flip.minus (same.self _ _)

theorem rateEx : r.Rate r.exceptional 0 := by
  have k := ((r.ordZ.act r.frame.sN).act r.frame.sN).fade r.vanSZ
  exact Rate.of_weak ((r.fixed_sm r.sC).mul k.sm)
    (k.product (fadedDir r.ordZ r.ordDZ r.frame.sN r.frame.sN r.vanSZ) (r.fixed_sm r.sC))

theorem rateDiag (p : r.Vanish a) (q : r.Vanish b) : r.Rate (r.diag a b) 0 := by
  have n := r.frame.sN
  have l := r.frame.sL
  have a := Rate.of_weak (((r.ordU.act n).act n).mul (r.fixed_sm p.sm)).sm
    (fadedDir r.ordU r.ordDU n n p)
  have b := Rate.of_weak (((r.ordU.act l).act n).mul (r.fixed_sm q.sm)).sm
    (fadedDir r.ordU r.ordDU n l q)
  have e := a.add b
  rw [add_zero] at e
  exact e

def seventhRow := 4*r.highTerm+2*(fixed r.pivot*(fixed r.c*r.x (r.x r.chi)))

theorem weakSeventh (k : r.Relation) : r.Weak 2 r.seventhRow := by
  obtain ⟨a,b,p,q,t⟩ := k
  have i := Rate.of_weak r.basicAccel.ord.lap.sm r.weakAccel
  have v : r.Rate (fixed r.c*r.x r.velocitySum) (-r.highTerm) :=
    ⟨((r.ordVS.act r.frame.sN).mul (r.fixed_sm r.sC)).sm,r.velocityHigh.neg⟩
  have d : r.Rate (r.stress (r.d r.phi)) (-r.highTerm) := ⟨(r.ordStress r.ordDU).sm,r.stressHigh.neg⟩
  have w := (((((i.sub r.rateEx).add v.two).sub d.six).add r.rateLeading.two).sub
    (r.rateDiag p q)).use t
  convert w using 1
  unfold seventhRow
  ring

end Run


end
end QS.CoreZero.Orbit
