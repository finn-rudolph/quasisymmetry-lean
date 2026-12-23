module

public import QS.Proofs.CoreZeroGainRelation
public import QS.Proofs.CoreZeroGainColumn
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Order-two tests of the trace and velocity terms of the pressure
equation. These estimates use no interpolation between neighboring jets. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {f g : Field} {n m : ℕ} {v w : Sig} {X : VF}

namespace Column

theorem change (p : r.Column n m f v) (e : r.Cong 1 g f) (h : r.Order 2 g) :
    r.Column n m g v :=
  ⟨p.slot,h,(e.modulo h.sm p.ord.sm p.slot).trans p.value⟩

theorem use (p : r.Column n m f v) (b : r.Mild 1 f) : v =O[sweep] r.I (n+2) :=
  p.value.symm.merge (test_below b.ord p.slot (by omega))

theorem low (p : r.Mild 1 f) (e : m ≤ n) : r.Column n m f 0 :=
  ⟨e,p.ord.raise (by decide),Modulo.zero (test_below p.ord e (by omega))⟩

theorem sumLap (p : r.Column n m (r.lap f) v) (q : r.Column n m (r.lap g) w)
    (h : r.Order 0 f) (k : r.Order 0 g) : r.Column n m (r.lap (f+g)) (v+w) :=
  (p.add q).change (Cong.same (lapAdd h.sm k.sm) (r.smLap (h.add k).sm)
    (p.ord.sm.add q.ord.sm)) (trace (h.add k) p.slot).ord

theorem prodLap {a} (h : r.Mild 0 f) (s : r.frame.Smooth a) (e : m ≤ n) :
    r.Column n m (r.lap (fixed a*f)) (r.here a*Δ (r.top f (n+2)) m) :=
  ((trace h.ord e).mul s).change (lapBasic (r.fixed_sm s) h)
    (trace (h.ord.mul (r.fixed_sm s)) e).ord

theorem sumX (p : r.Column n m (r.x f) v) (q : r.Column n m (r.x g) w)
    (h : r.Order 1 f) (k : r.Order 1 g) : r.Column n m (r.x (f+g)) (v+w) :=
  (p.add q).change (Cong.same (r.act_add _ h.sm k.sm) (smAct r.frame.sN (h.add k).sm)
    (p.ord.sm.add q.ord.sm)) ((h.add k).act r.frame.sN)

theorem prodX {a} (p : r.Column n m (r.x f) v) (h : r.Mild 1 f) (s : r.frame.Smooth a) :
    r.Column n m (r.x (fixed a*f)) (r.here a*v) :=
  (p.mul s).change (Cong.coef h r.frame.sN (r.fixed_sm s))
    ((h.ord.mul (r.fixed_sm s)).act r.frame.sN)

theorem two (p : r.Column n m f v) : r.Column n m (2*f) (2*v) := by
  rw [two_mul,two_mul]
  exact p.add p

theorem six (p : r.Column n m f v) : r.Column n m (6*f) (6*v) := by
  rw [show (6:Field)*f = 2*f+2*f+2*f by ring,show (6:Sig)*v = 2*v+2*v+2*v by ring]
  exact (p.two.add p.two).add p.two

end Column

variable (r)

theorem velColumn (l : m ≤ n) :
    r.Column n m (r.x r.velocitySum) (r.contraction (n+2) m) := by
  have a := r.mildV.step r.frame.sN
  have b := r.mildW.step r.frame.sN
  have c := r.mildV.step r.frame.sL
  have d := r.mildW.step r.frame.sL
  have i := a.ord.mul (r.fixed_sm r.sα)
  have j := b.ord.mul (r.fixed_sm r.sβ)
  have k := c.ord.mul (r.fixed_sm r.sδ)
  have e := d.ord.mul (r.fixed_sm r.sε)
  have u := ((Column.xx r.ordV l).prodX a r.sα).sumX ((Column.xx r.ordW l).prodX b r.sβ) i j
  exact (u.sumX ((Column.xy r.ordV l).prodX c r.sδ) (i.add j) k).sumX
    ((Column.xy r.ordW l).prodX d r.sε) ((i.add j).add k) e

end Run


end
end QS.CoreZero.Orbit
