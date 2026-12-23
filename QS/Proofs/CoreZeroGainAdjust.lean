module

public import QS.Proofs.CoreZeroGainFifth
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Absorbing small second-order coefficients into the two entries
of the harmonic diagonal. Both coefficients are smooth, so their
magnetic derivatives multiply only the u column. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

structure Vanish (r : Run) (a : RF) : Prop where
  sm : r.frame.Smooth a
  lim : Tendsto (r.here a) sweep (𝓝 0)

variable {r : Run} {a b : RF} {f g h k : Field}

namespace Vanish

theorem zero (r : Run) : r.Vanish 0 :=
  ⟨contDiffOn_const,tendsto_const_nhds (x := (0:ℝ))⟩

theorem sub (s : r.Vanish a) (t : r.Vanish b) : r.Vanish (a-b) :=
  ⟨s.sm.sub t.sm,by simpa only [sub_zero] using! s.lim.sub t.lim⟩

theorem add (s : r.Vanish a) (t : r.Vanish b) : r.Vanish (a+b) :=
  ⟨s.sm.add t.sm,by simpa only [add_zero] using! s.lim.add t.lim⟩

theorem mul (s : r.Vanish a) (t : r.frame.Smooth b) : r.Vanish (b*a) :=
  ⟨t.mul s.sm,(times (isBigO_refl _ _) (r.here_bound t)).trans_tendsto s.lim⟩

theorem right (s : r.Vanish a) (t : r.frame.Smooth b) : r.Vanish (a*b) := by
  rw [mul_comm]; exact s.mul t

theorem small (p : r.frame.Smooth a) (q : r.here a =O[sweep] r.S) :
    r.Vanish a := ⟨p,q.trans_tendsto r.tS⟩

end Vanish

def diag (r : Run) (a b : RF) := fixed a*r.x (r.x r.phi) + fixed b*r.x (r.y r.phi)

def Offset (r : Run) (f : Field) : Prop :=
  ∃ a b, r.Vanish a ∧ r.Vanish b ∧ r.Cong 1 f (r.diag a b)

def Adjust (r : Run) (f g : Field) : Prop := r.Offset (f-g)

namespace Offset

theorem low (p : r.Mild 1 f) : r.Offset f := by
  refine ⟨0,0,Vanish.zero _,Vanish.zero _,(Cong.low p).eq ?_⟩
  simp [diag,show fixed (0:RF) = 0 from rfl]

theorem add (p : r.Offset f) (q : r.Offset g) : r.Offset (f+g) := by
  obtain ⟨a,b,s,t,p⟩ := p
  obtain ⟨c,d,u,v,q⟩ := q
  refine ⟨_,_,s.add u,t.add v,(p.add q).eq ?_⟩
  funext z x
  simp only [diag,fixed,Pi.add_apply,Pi.mul_apply]
  ring

theorem sub (p : r.Offset f) (q : r.Offset g) : r.Offset (f-g) := by
  obtain ⟨a,b,s,t,p⟩ := p
  obtain ⟨c,d,u,v,q⟩ := q
  refine ⟨_,_,s.sub u,t.sub v,(p.sub q).eq ?_⟩
  funext z x
  simp only [diag,fixed,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
  ring

theorem mul (p : r.Offset f) (h : r.frame.Smooth a) : r.Offset (fixed a*f) := by
  obtain ⟨b,c,s,t,p⟩ := p
  refine ⟨_,_,s.mul h,t.mul h,(p.mul (r.fixed_sm h)).eq ?_⟩
  funext z x
  simp only [diag,fixed,Pi.add_apply,Pi.mul_apply]
  ring

theorem two (p : r.Offset f) : r.Offset (2*f) := by rw [two_mul]; exact p.add p

end Offset

theorem Cong.adjust (e : r.Cong 1 f g) : r.Adjust f g := Offset.low e

namespace Adjust

theorem low (p : r.Offset f) : r.Adjust f 0 := by rwa [Adjust,sub_zero]
theorem zero (p : r.Adjust f 0) : r.Offset f := by rwa [Adjust,sub_zero] at p
theorem refl (f) : r.Adjust f f := (Cong.refl _).adjust

theorem symm (e : r.Adjust f g) : r.Adjust g f := by
  unfold Adjust
  rw [show g-f = 0-(f-g) by ring]
  exact (Offset.low r.mildZero).sub e

theorem trans (e : r.Adjust f g) (t : r.Adjust g h) : r.Adjust f h := by
  unfold Adjust
  rw [← sub_add_sub_cancel f g h]
  exact Offset.add e t

theorem eq (e : r.Adjust f g) (t : g = h) : r.Adjust f h := t ▸ e
theorem shift (e : r.Adjust f g) (t : f = h) : r.Adjust h g := t ▸ e

theorem add (e : r.Adjust f g) (t : r.Adjust h k) : r.Adjust (f+h) (g+k) := by
  unfold Adjust
  rw [add_sub_add_comm]
  exact Offset.add e t

theorem sub (e : r.Adjust f g) (t : r.Adjust h k) : r.Adjust (f-h) (g-k) := by
  unfold Adjust
  rw [sub_sub_sub_comm]
  exact Offset.sub e t

theorem mul (e : r.Adjust f g) (p : r.frame.Smooth a) : r.Adjust (fixed a*f) (fixed a*g) := by
  unfold Adjust
  rw [← mul_sub]
  exact Offset.mul e p

theorem two (e : r.Adjust f g) : r.Adjust (2*f) (2*g) := by
  rw [two_mul,two_mul]; exact e.add e

theorem use (e : r.Adjust f g) (q : r.Offset g) : r.Offset f := (e.trans (low q)).zero

end Adjust

end Run


end
end QS.CoreZero.Orbit
