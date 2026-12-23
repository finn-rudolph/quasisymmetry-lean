module

public import QS.Proofs.CoreZeroGainBasic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Congruence modulo derivatives of order at most one, with
control of the error after a further magnetic derivative. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

def Cong (r : Run) (n : ℕ) (f g : Field) := r.Mild n (f-g)
def Match (r : Run) (f g : Field) := r.Basic (f-g)

variable {r : Run} {f g h k a : Field} {X Y : VF} {n : ℕ}

theorem mildZero (r : Run) : r.Mild n 0 := by
  cases n with
  | zero => simpa only [sub_self] using r.mildU.sub r.mildU
  | succ n => simpa only [sub_self] using (r.ordU.sub r.ordU).mild (Nat.succ_pos n)

namespace Cong

theorem same (e : r.same f g) (s : r.Sm f) (t : r.Sm g) : r.Cong n f g :=
  r.mildZero.eq (f := 0) (g := f-g) (s.sub t) fun z hz _ hx =>
    (sub_eq_zero.mpr (e z hz hx)).symm

theorem of_eq (e : f = g) : r.Cong n f g := by
  unfold Cong
  rw [e,sub_self]
  exact r.mildZero

theorem refl (f : Field) : r.Cong n f f := of_eq rfl

theorem low (e : r.Mild n f) : r.Cong n f 0 := by
  rwa [Cong,sub_zero]

theorem zero (e : r.Cong n f 0) : r.Mild n f := by rwa [Cong,sub_zero] at e

theorem symm (e : r.Cong n f g) : r.Cong n g f := by
  unfold Cong
  rw [show g-f = 0-(f-g) by ring]
  exact r.mildZero.sub e

theorem trans (e : r.Cong n f g) (t : r.Cong n g h) : r.Cong n f h := by
  unfold Cong
  rw [← sub_add_sub_cancel f g h]
  exact Mild.add e t

theorem eq (e : r.Cong n f g) (t : g = h) : r.Cong n f h := t ▸ e
theorem shift (e : r.Cong n f g) (t : f = h) : r.Cong n h g := t ▸ e

theorem add (e : r.Cong n f g) (t : r.Cong n h k) : r.Cong n (f+h) (g+k) := by
  unfold Cong
  rw [add_sub_add_comm]
  exact Mild.add e t

theorem sub (e : r.Cong n f g) (t : r.Cong n h k) : r.Cong n (f-h) (g-k) := by
  unfold Cong
  rw [sub_sub_sub_comm]
  exact Mild.sub e t

theorem mul (e : r.Cong n f g) (p : r.Sm a) : r.Cong n (a*f) (a*g) := by
  unfold Cong
  rw [← mul_sub]
  exact Mild.mul e p

theorem dir (e : r.Cong 0 f g) (p : r.frame.Smooth X) (s : r.Sm f) (t : r.Sm g) :
    r.Cong 1 (act X f) (act X g) :=
  (Mild.step e p).eq ((smAct p s).sub (smAct p t)) (r.act_sub X s t)

theorem use (e : r.Cong n f g) (h : r.Mild n g) : r.Mild n f := by
  simpa only [sub_add_cancel] using Mild.add e h

end Cong

namespace Match

theorem zero (e : r.Match f 0) : r.Basic f := by rwa [Match,sub_zero] at e

theorem low (e : r.Basic f) : r.Match f 0 := by rwa [Match,sub_zero]

theorem add (e : r.Match f g) (t : r.Match h k) : r.Match (f+h) (g+k) := by
  unfold Match
  rw [add_sub_add_comm]
  exact Basic.add e t

theorem sub (e : r.Match f g) (t : r.Match h k) : r.Match (f-h) (g-k) := by
  unfold Match
  rw [sub_sub_sub_comm]
  exact Basic.sub e t

theorem mul (e : r.Match f g) (p : r.Sm a) : r.Match (a*f) (a*g) := by
  unfold Match
  rw [← mul_sub]
  exact Basic.mul e p

theorem eq (e : r.Match f g) (t : g = h) : r.Match f h := t ▸ e

theorem change (e : r.Match f g) (s : r.Sm h) (t : r.Sm k) (u : r.same f h)
    (v : r.same g k) : r.Match h k :=
  Basic.eq e (s.sub t) fun z hz _ hx => congrArg₂ (·-·) (u z hz hx) (v z hz hx)

theorem first (e : r.Match f g) (s : r.Sm f) (t : r.Sm g) :
    r.Strong 1 (r.d f-r.d g) :=
  (Basic.firstStrong e).eq ((smAct r.frame.sB s).sub (smAct r.frame.sB t))
    (r.act_sub _ s t)

theorem next (e : r.Match f g) (s : r.Sm f) (t : r.Sm g) :
    r.Cong 1 (r.d (r.d f)) (r.d (r.d g)) :=
  (e.first s t).first.eq ((smAct r.frame.sB (smAct r.frame.sB s)).sub
    (smAct r.frame.sB (smAct r.frame.sB t)))
    (r.act_sub _ (smAct r.frame.sB s) (smAct r.frame.sB t))

end Match

end Run


end
end QS.CoreZero.Orbit
