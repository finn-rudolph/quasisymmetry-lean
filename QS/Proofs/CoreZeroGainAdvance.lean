module

public import QS.Proofs.CoreZeroGainLinear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Advance a first-order expression by two magnetic derivatives.
The result is determined up to first derivatives and a small
correction to the pressure diagonal. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {f g h k : Field} {a : RF} {X Y : VF}

theorem Adjust.replace (p : r.Adjust f g) (t : r.Sm f) (s : r.Sm h)
    (e : r.same f h) : r.Adjust h g :=
  (Cong.same e.flip s t).adjust.trans p

theorem Adjust.sum₂ (e : r.Adjust (r.d (r.d f)) g) (d : r.Adjust (r.d (r.d h)) k)
    (p : r.Sm f) (q : r.Sm h) :
    r.Adjust (r.d (r.d (f+h))) (g+k) := by
  have u : r.Cong 1 (r.d (r.d (f+h))) (r.d (r.d f)+r.d (r.d h)) :=
    (Cong.refl _).sum₂ (Cong.refl _) p q
  exact u.adjust.trans (e.add d)

structure Advance (r : Run) (f g : Field) : Prop where
  mild : r.Mild 1 f
  step : r.Adjust (r.d (r.d f)) g

namespace Advance

theorem add (p : r.Advance f g) (q : r.Advance h k) : r.Advance (f+h) (g+k) :=
  ⟨p.mild.add q.mild,p.step.sum₂ q.step p.mild.sm q.mild.sm⟩

theorem eq (p : r.Advance f g) (e : g = h) : r.Advance f h := e ▸ p

theorem mul (p : r.Advance f g) (s : r.frame.Smooth a)
    (e : r.Offset (fixed (D r.b.B a)*r.d f)) :
    r.Advance (fixed a*f) (fixed a*g) := by
  have b := r.frame.sB
  have t := r.fixed_sm s
  have u := smAct b t
  have v := smAct b u
  have w := smAct b p.mild.sm
  have z := smAct b w
  have q := Offset.low (p.mild.mul v)
  have c := p.mild.mul t
  have h := ((p.step.mul s).add (Adjust.low e)).add ((Adjust.low e).add (Adjust.low q))
  refine ⟨c,(h.eq (by simp only [add_zero])).replace ?_ (smAct b (smAct b c.sm))
    (prod₂ t p.mild.sm).flip⟩
  exact ((t.mul z).add (u.mul w)).add ((u.mul w).add (v.mul p.mild.sm))

theorem twice (p : r.Advance f g) : r.Advance (-2*f) (-2*g) := by
  have q : r.frame.Smooth (fun _ => (-2:ℝ)) := contDiffOn_const
  refine p.mul q ?_
  have e : D r.b.B (fun _ => (-2:ℝ)) = 0 := by funext x; simp [D]
  rw [e,show fixed (0:RF) = 0 from rfl,zero_mul]
  exact Offset.low r.mildZero

theorem spatial (p : r.Mild 0 f) (s : r.frame.Smooth X)
    (e : r.Mild 0 (r.d f)) :
    r.Advance (act X f) (act X (r.d (r.d f))) := by
  have b := r.frame.sB
  have t := r.frame.sBracket b s
  have c := Cong.low (e.step t)
  have m := Cong.low (p.step (r.frame.sBracket b t))
  have h := ((Cong.refl (act X (act r.frame.b.B (act r.frame.b.B f)))).add c).add (c.add m)
  refine ⟨p.step s,((h.eq (by rw [add_zero,add_zero,add_zero]; rfl)).adjust.replace ?_
    (smAct b (smAct b (smAct s p.sm))) (comm₂ s p.sm).flip)⟩
  exact ((smAct s (smAct b e.sm)).add (smAct t e.sm)).add
    ((smAct t e.sm).add (smAct (r.frame.sBracket b t) p.sm))

theorem transport (p : r.Mild 0 f) (e : r.Mild 0 (r.d f)) (s : r.frame.Smooth X)
    (t : r.frame.Smooth a) :
    r.Advance (fixed a*act X f) (fixed a*act X (r.d (r.d f))) :=
  (spatial p s e).mul t (Offset.low ((p.transport e s).first.mul
    (r.fixed_sm (r.frame.dir t r.frame.sB))))

end Advance

end Run


end
end QS.CoreZero.Orbit
