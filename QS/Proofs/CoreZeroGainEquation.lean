module

public import QS.Proofs.CoreZeroGainDivergence
public import QS.Proofs.CoreZeroGainTransverse
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The first transverse Laplacian equation, before discarding any
terms. This is the differentiated divergence of V. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {f g : Field} {X Y : VF} {z x : E3}

theorem eq_act (h : r.same f g) (X) :
    r.same (act X f) (act X g) :=
  fun _ hz _ hx => r.frame.d_eq X (h _ hz) hx

theorem act_sub (r : Run) (Y) (h : r.Sm f) (k : r.Sm g) :
    r.same (act Y (f-g)) (act Y f-act Y g) :=
  fun _ hz _ hx => r.frame.d_sub Y (r.section_sm h hz) (r.section_sm k hz) hx

theorem commute (s : r.frame.Smooth X) (t : r.frame.Smooth Y) (h : r.Sm f) :
    r.same (act X (act Y f)-act Y (act X f)) (act (bracket X Y) f) :=
  fun _ hz _ hx => r.frame.commute s t (r.section_sm h hz) hx

variable (r)

def fourth := r.x (r.row r.N) + r.y (r.row r.L) + act (bracket r.b.B r.N) r.chi +
    act (bracket r.b.B r.L) r.eta - r.d r.sourceV

theorem commV {Y : VF} (s : r.frame.Smooth Y) (hz : z ∈ r.frame.patch)
    (hx : x ∈ r.frame.patch) :
    r.d (act Y (r.dotV Y)) z x =
      act Y (r.row Y) z x - act Y (act Y r.phi) z x +
        act (bracket r.b.B Y) (r.dotV Y) z x := by
  have h : r.Sm (r.dotV Y) := r.smSecond.inner ℝ (r.fixed_sm s)
  have p := eq_act (r.equationV s) Y z hz hx
  have k := r.act_add Y (f := r.d (r.dotV Y)) (g := act Y r.phi)
    (smAct r.frame.sB h) (smAct s r.ordU.sm) z hz hx
  have v := commute r.frame.sB s h z hz hx
  change r.d (act Y (r.dotV Y)) z x - act Y (r.d (r.dotV Y)) z x =
    act (bracket r.b.B Y) (r.dotV Y) z x at v
  rw [k] at p
  simp only [Pi.add_apply] at p
  linarith only [p,v]

theorem fourth_eq : r.same (r.lap r.phi) r.fourth := by
  intro z hz x hx
  have e := eq_act r.div_equationV r.b.B z hz hx
  have h := r.act_add r.b.B (f := r.x r.chi) (g := r.y r.eta)
    (smAct r.frame.sN r.ordV.sm) (smAct r.frame.sL r.ordW.sm) z hz hx
  rw [h] at e
  change r.d (act r.frame.N (r.dotV r.frame.N)) z x +
    r.d (act r.frame.L (r.dotV r.frame.L)) z x = r.d r.sourceV z x at e
  rw [r.commV r.frame.sN hz hx,r.commV r.frame.sL hz hx] at e
  change act r.frame.N (act r.frame.N r.phi) z x +
      act r.frame.L (act r.frame.L r.phi) z x =
    act r.frame.N (r.row r.frame.N) z x + act r.frame.L (r.row r.frame.L) z x +
    act (bracket r.b.B r.frame.N) (r.dotV r.frame.N) z x +
    act (bracket r.b.B r.frame.L) (r.dotV r.frame.L) z x - r.d r.sourceV z x
  linarith only [e]

theorem ord4 : r.Order 1 r.fourth :=
  (((((r.ordRow r.frame.sN).act r.frame.sN).add
    ((r.ordRow r.frame.sL).act r.frame.sL)).add
    (r.ordV.act (r.frame.sBracket r.frame.sB r.frame.sN))).add
    (r.ordW.act (r.frame.sBracket r.frame.sB r.frame.sL))).sub (r.sourceV_order.act r.frame.sB)

theorem smLap (s : r.Sm f) : r.Sm (r.lap f) :=
  (smAct r.frame.sN (smAct r.frame.sN s)).add (smAct r.frame.sL (smAct r.frame.sL s))

theorem lapU : r.Order 1 (r.lap r.phi) := r.ord4.eq (r.smLap r.ordU.sm)
  fun _ hz => (r.fourth_eq _ hz).symm

theorem harmonicU (j) : r.Harm r.phi j := harmonic_of_lap r.ordU r.lapU

end Run

end
end QS.CoreZero.Orbit
