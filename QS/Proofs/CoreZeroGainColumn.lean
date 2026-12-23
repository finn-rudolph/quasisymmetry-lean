module

public import QS.Proofs.CoreZeroGainPrincipal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Testing a second-order expression on ordered derivatives.
A column retains the coefficient in the moving frame. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

structure Column (r : Run) (n m : ℕ) (f : Field) (v : Sig) : Prop where
  slot : m ≤ n
  ord : r.Order 2 f
  value : Modulo (r.I (n+2)) (r.top f n m) v

variable {r : Run} {n m : ℕ} {f g : Field} {a : RF} {v w : Sig}

theorem Cong.modulo (e : r.Cong 1 f g) (p : r.Sm f) (q : r.Sm g) (l : m ≤ n) :
    Modulo (r.I (n+2)) (r.top f n m) (r.top g n m) :=
  (top_sub p q).symm.merge (test_below (Mild.ord e) l (by omega))

namespace Column

theorem add (p : r.Column n m f v) (q : r.Column n m g w) : r.Column n m (f+g) (v+w) :=
  ⟨p.slot,p.ord.add q.ord,(top_add p.ord.sm q.ord.sm).trans (p.value.add q.value)⟩

theorem sub (p : r.Column n m f v) (q : r.Column n m g w) : r.Column n m (f-g) (v-w) :=
  ⟨p.slot,p.ord.sub q.ord,(top_sub p.ord.sm q.ord.sm).trans (p.value.sub q.value)⟩

theorem mul (p : r.Column n m f v) (s : r.frame.Smooth a) :
    r.Column n m (fixed a*f) (r.here a*v) :=
  ⟨p.slot,p.ord.mul (r.fixed_sm s),(top_mul p.slot (p.ord.below n) (r.fixed_sm s)).trans
    (p.value.mul (r.here_bound s))⟩

theorem alter (p : r.Column n m f v) (e : Modulo (r.I (n+2)) v w) : r.Column n m f w :=
  ⟨p.slot,p.ord,p.value.trans e⟩

theorem eq (p : r.Column n m f v) (e : v = w) : r.Column n m f w := e ▸ p

theorem xx (p : r.Order 0 f) (l : m ≤ n) :
    r.Column n m (r.x (r.x f)) (r.top f (n+2) m) :=
  ⟨l,(p.act r.frame.sN).act r.frame.sN,
    (top_x l ((p.act r.frame.sN).below (n+1))).trans
      (top_x (by omega) (p.below (n+2)))⟩

theorem xy (p : r.Order 0 f) (l : m ≤ n) :
    r.Column n m (r.x (r.y f)) (r.top f (n+2) (m+1)) :=
  ⟨l,(p.act r.frame.sL).act r.frame.sN,
    (top_x l ((p.act r.frame.sL).below (n+1))).eq top_y⟩

theorem yx (p : r.Order 0 f) (l : m ≤ n) :
    r.Column n m (r.y (r.x f)) (r.top f (n+2) (m+1)) :=
  ⟨l,(p.act r.frame.sN).act r.frame.sL,
    (top_x (by omega : m+1 ≤ n+1) (p.below (n+2))).shift top_y.symm⟩

theorem yy (p : r.Order 0 f) (l : m ≤ n) :
    r.Column n m (r.y (r.y f)) (r.top f (n+2) (m+2)) := by
  refine ⟨l,(p.act r.frame.sL).act r.frame.sL,Modulo.of_eq ?_⟩
  rw [top_y,top_y]

theorem trace (p : r.Order 0 f) (l : m ≤ n) :
    r.Column n m (r.lap f) (Δ (r.top f (n+2)) m) := (xx p l).add (yy p l)

end Column

end Run


end
end QS.CoreZero.Orbit
