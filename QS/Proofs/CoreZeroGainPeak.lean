module

public import QS.Proofs.CoreZeroGainDriftVelocity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The third-order term is tested with the sharper cost for
lower derivatives of u. In particular a derivative falling on a
coefficient costs only the harmonic pair at the current degree. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

structure Peak (r : Run) (n m : ℕ) (f : Field) (v : Sig) : Prop where
  slot : m ≤ n+1
  below : r.Below (r.rowCost (n+2)) (n+1) f
  val : Modulo (r.rowCost (n+2)) (r.top f (n+1) m) v

variable {r : Run} {n m : ℕ} {f g : Field} {a : RF} {v w : Sig}

theorem Peak.add (p : r.Peak n m f v) (q : r.Peak n m g w) : r.Peak n m (f+g) (v+w) :=
  ⟨p.slot,p.below.add q.below,(top_add p.below.sm q.below.sm).trans (p.val.add q.val)⟩

theorem Peak.mul (p : r.Peak n m f v) (t : r.frame.Smooth a) :
    r.Peak n m (fixed a*f) (r.here a*v) :=
  ⟨p.slot,p.below.mul (r.fixed_sm t),(top_mul p.slot p.below (r.fixed_sm t)).trans
    (p.val.mul (r.here_bound t))⟩

theorem Peak.plus (p : r.Peak n m f v) (l : m ≤ n) (s : r.frame.Smooth a) :
    Modulo (r.rowCost (n+2)) (r.top (fixed a*r.x f) n m) (r.here a*v) :=
  (top_mul l (p.below.next r.frame.sN) (r.fixed_sm s)).trans
    (((top_x l p.below).trans p.val).mul (r.here_bound s))

variable (r)

def stressTop (j m : ℕ) := r.nn*r.u' j m+r.nl*r.u' j (m+1) +
  r.ln*r.u' j (m+1)+r.ll*r.u' j (m+2)

theorem peak (h : 2 ≤ n) (l : m ≤ n) : r.Peak n m (r.stress r.phi) (r.stressTop (n+3) m) := by
  have e : m ≤ n+1 := by omega
  have p := r.pressure_cost (j := n+2) (by omega)
  have b : r.Below (r.rowCost (n+2)) (n+3) r.phi := ⟨p.sm,fun _ i => p.trim (by omega)⟩
  have x := b.next r.frame.sN
  have y := b.next r.frame.sL
  have xx : r.Peak n m (r.x (r.x r.phi)) (r.u' (n+3) m) :=
    ⟨e,x.next r.frame.sN,(top_x e x).trans (top_x (by omega) b)⟩
  have xy : r.Peak n m (r.x (r.y r.phi)) (r.u' (n+3) (m+1)) :=
    ⟨e,y.next r.frame.sN,(top_x e y).eq top_y⟩
  have yx : r.Peak n m (r.y (r.x r.phi)) (r.u' (n+3) (m+1)) :=
    ⟨e,x.next r.frame.sL,(top_x (by omega : m+1 ≤ n+2) b).shift top_y.symm⟩
  have yy : r.Peak n m (r.y (r.y r.phi)) (r.u' (n+3) (m+2)) := by
    refine ⟨e,y.next r.frame.sL,Modulo.of_eq ?_⟩
    rw [top_y,top_y]; rfl
  exact (((xx.mul r.sα).add (xy.mul r.sβ)).add (yx.mul r.sδ)).add (yy.mul r.sε)

theorem traceError (l : m ≤ n) :
    Soft (r.stressTop (n+3) m - r.strain (r.u' (n+3)) m)
      (r.rowCost (n+2)) (r.J (n+2)) := by
  have e : Soft (r.S*r.I (n+3)) (r.rowCost (n+2)) (r.J (n+2)) := by
    change Soft (r.S*(r.J (n+2)+seq (r.mass 4))) _ _
    rw [mul_add]
    exact (Soft.of_o (tiny_times r.tS (isBigO_refl _ _))).add
      (Soft.of_O (times ((r.M_I _).trans (r.I_row _)) r.bS))
  have u := prod r.smallLL (r.harmonicU (n+3) m (by omega))
  convert e.pre u using 1
  change _ = r.ll * (r.u' (n+3) m + r.u' (n+3) (m+2))
  unfold stressTop strain ar ai
  ring

end Run


end
end QS.CoreZero.Orbit
