module

public import QS.Proofs.CoreZeroGainEquation
public import QS.Proofs.CoreZeroGainDamped
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Controlling the magnetic derivative of the divergence source.
A second derivative of the tangential component loses just one order. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

structure Along (r : Run) (a : Sig) (n : ℕ) (f : Field) : Prop where
  base : r.Jet a n f
  next : r.Jet a n (r.d f)

variable {r : Run} {f g : Field} {n j : ℕ} {a : Sig}

namespace Along

theorem eq (h : r.Along a n f) (s : r.Sm g) (e : r.same f g) : r.Along a n g :=
  ⟨h.base.eq s e,h.next.eq (smAct r.frame.sB s) (eq_act e r.b.B)⟩

theorem add (h : r.Along a n f) (k : r.Along a n g) : r.Along a n (f+g) :=
  ⟨h.base.add k.base,(h.next.add k.next).eq
    (smAct r.frame.sB (f := f+g) (h.base.sm.add k.base.sm))
    fun _ hz => (r.act_add r.b.B h.base.sm k.base.sm _ hz).symm⟩

theorem mul (h : r.Along a n f) (s : r.Sm g) : r.Along a n (g*f) :=
  ⟨h.base.mul s,((h.next.mul s).add (h.base.mul (smAct r.frame.sB s))).eq
    (smAct r.frame.sB (f := g*f) (s.mul h.base.sm))
    fun _ hz => (r.act_mul r.b.B s h.base.sm _ hz).symm⟩

theorem twice (h : r.Along a n f) (k : r.Along a n (r.d f)) (s : r.Sm g) :
    r.Along a n (r.d (g*f)) :=
  ((k.mul s).add (h.mul (smAct r.frame.sB s))).eq
    (smAct r.frame.sB (f := g*f) (s.mul h.base.sm))
    fun _ hz => (r.act_mul r.b.B s h.base.sm _ hz).symm

end Along

theorem Order.short (h : r.Order 0 f) (e : n < j) :
    r.Jet (r.damp j) n f :=
  (h n).scale (((r.monoJ (show n ≤ j-1 by omega)).trans
    (left (r.pJ _) r.pM)).trans (r.I_damp _))

theorem alongU (r : Run) (e : n < j) : r.Along (r.damp j) n r.phi :=
  ⟨r.ordU.short e,r.ordDU.short e⟩
theorem alongZ (r : Run) (e : n < j) : r.Along (r.damp j) n r.psi :=
  ⟨r.ordZ.short e,r.ordDZ.short e⟩
theorem alongT (r : Run) (e : n < j) : r.Along (r.damp j) n r.tang :=
  ⟨r.ordT.short e,r.ordDT.short e⟩

namespace Complete

theorem alongV (p : r.Complete j) (e : n < j) : r.Along (r.damp j) n r.chi := by
  have k := (r.ordDV.short e).sub
    ((p.jetU.trim (show n+1 ≤ j from e)).act (show r.frame.Smooth r.N from r.frame.sN))
  rw [add_sub_cancel_right] at k
  exact ⟨r.ordV.short e,k⟩

theorem alongW (p : r.Complete j) (e : n < j) : r.Along (r.damp j) n r.eta :=
  ⟨r.ordW.short e,by
    have k := (r.ordDW.short e).sub
      ((p.jetU.trim (show n+1 ≤ j from e)).act (show r.frame.Smooth r.L from r.frame.sL))
    rwa [add_sub_cancel_right] at k⟩

theorem alongDU (p : r.Complete j) (e : n < j) : r.Along (r.damp j) n (r.d r.phi) :=
  ((((p.alongV e).mul (r.fixed_sm r.sC)).add
    ((r.alongU e).mul (r.fixed_sm r.sA₁))).add
    ((r.alongZ e).mul (r.fixed_sm r.sA₂))).eq r.ordDU.sm fun _ hz => (r.equationU _ hz).symm

theorem alongDZ (p : r.Complete j) (e : n < j) : r.Along (r.damp j) n (r.d r.psi) :=
  (((p.alongW e).add ((r.alongU e).mul (r.fixed_sm r.sB₁))).add
    ((r.alongZ e).mul (r.fixed_sm r.sB₂))).eq r.ordDZ.sm fun _ hz => (r.equationZ _ hz).symm

theorem alongDT (p : r.Complete j) (e : n < j) : r.Along (r.damp j) n (r.d r.tang) :=
  (((r.alongU e).twice (p.alongDU e) (r.fixed_sm r.sP₁)).add
    ((r.alongZ e).twice (p.alongDZ e) (r.fixed_sm r.sP₂))).eq r.ordDT.sm fun _ hz =>
      (r.act_add r.b.B (r.ordU.mul (r.fixed_sm r.sP₁)).sm
        (r.ordZ.mul (r.fixed_sm r.sP₂)).sm _ hz).symm

theorem alongSource (p : r.Complete j) (e : n < j) :
    r.Along (r.damp j) n r.sourceV :=
  (((((p.alongDT e).mul (r.fixed_sm (r.frame.sSpeed.inv fun _ h => r.frame.speed_ne h))).add
    ((r.alongT e).mul (r.fixed_sm (r.smDiv r.frame.sT)))).add
    ((p.alongV e).mul (r.fixed_sm (r.smDiv r.frame.sN)))).add
    ((p.alongW e).mul (r.fixed_sm (r.smDiv r.frame.sL)))).mul contDiffOn_const

end Complete
end Run

end
end QS.CoreZero.Orbit
