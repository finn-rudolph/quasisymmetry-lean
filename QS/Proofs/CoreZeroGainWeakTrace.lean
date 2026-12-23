module

public import QS.Proofs.CoreZeroGainVanishingTrace
public import QS.Proofs.CoreZeroGainLapOrder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Magnetic derivatives of all four Laplacian terms in the sixth
row may be charged to the current degree, with a soft error. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {n : ℕ} {f g : Field} {a : RF} {X : VF}

theorem Weak.dprod (p : r.Sm f) (q : r.Sm g) (t : r.Weak n (g*r.d f))
    (h : r.Weak n (r.d g*f)) : r.Weak n (r.d (g*f)) :=
  (t.add h).eq (smAct r.frame.sB (f := g*f) (q.mul p)) (r.act_mul _ q p).flip

theorem Weak.dsum (p : r.Sm f) (q : r.Sm g) (t : r.Weak n (r.d f))
    (h : r.Weak n (r.d g)) : r.Weak n (r.d (f+g)) :=
  (t.add h).eq (smAct r.frame.sB (f := f+g) (p.add q)) (r.act_add _ p q).flip

theorem Weak.product (p : r.Weak n f) (q : r.Weak n (r.d f))
    (s : r.Sm g) : r.Weak n (r.d (g*f)) :=
  Weak.dprod p.sm s (q.mul s) (p.mul (smAct r.frame.sB s))

theorem Weak.fading (p : r.Order n f) (q : r.Order n (r.d f)) (s : r.Vanish a) :
    r.Weak n (r.d (fixed a*f)) :=
  Weak.dprod p.sm (r.fixed_sm s.sm) (q.fade s) (p.fade s.magnetic)

theorem Weak.lapAdd (p : r.Order 0 f) (q : r.Order 0 g) (a : r.Weak 2 (r.d (r.lap f)))
    (b : r.Weak 2 (r.d (r.lap g))) : r.Weak 2 (r.d (r.lap (f+g))) :=
  (Weak.dsum p.lap.sm q.lap.sm a b).eq (smAct r.frame.sB (p.add q).lap.sm)
    (eq_act (Run.lapAdd p.sm q.sm) _).flip

theorem Weak.lapMul (p : r.Mild 0 f) (s : r.Sm g) (a : r.Weak 2 (r.d (g*r.lap f))) :
    r.Weak 2 (r.d (r.lap (g*f))) :=
  (lapBasic s p).rateExtend (p.mul s).ord.lap.sm (p.ord.lap.mul s).sm a

variable (r)

theorem weakStress : r.Weak 2 (r.stress r.phi) :=
  (((((r.ordU.act r.frame.sN).act r.frame.sN).fade r.vanα).add
    (((r.ordU.act r.frame.sL).act r.frame.sN).fade r.vanβ)).add
    (((r.ordU.act r.frame.sN).act r.frame.sL).fade r.vanδ)).add
    (((r.ordU.act r.frame.sL).act r.frame.sL).fade r.vanε)

theorem weakRateLap : r.Weak 2 (r.d (r.lap r.phi)) :=
  r.dLapR.extend (r.weakStress.mul r.smTwo)

theorem weakAccel : r.Weak 2 (r.d (r.lap r.accel)) := by
  have u := r.ordU.mul (r.fixed_sm r.sAxU)
  have z := r.ordZ.mul (r.fixed_sm r.sAxZ)
  have v := r.ordV.mul (r.fixed_sm r.sAxV)
  have w := r.ordW.mul (r.fixed_sm r.sAxW)
  have i := Weak.lapMul r.mildU (r.fixed_sm r.sAxU)
    ((r.lapU.weak (by decide : 1 < 2)).product r.weakRateLap (r.fixed_sm r.sAxU))
  have j := Weak.lapMul r.mildZ (r.fixed_sm r.sAxZ)
    (Weak.fading r.ordZ.lap (rateLap r.ordZ r.ordDZ) r.vanAxZ)
  have k := Weak.lapMul r.mildV (r.fixed_sm r.sAxV)
    (Weak.fading r.ordV.lap (rateLapV r.ordV r.ordDV r.frame.sN) r.vanAxV)
  have h := Weak.lapMul r.mildW (r.fixed_sm r.sAxW)
    (Weak.fading r.ordW.lap (rateLapV r.ordW r.ordDW r.frame.sL) r.vanAxW)
  exact Weak.lapAdd ((u.add z).add v) w (Weak.lapAdd (u.add z) v (Weak.lapAdd u z i j) k) h

end Run


end
end QS.CoreZero.Orbit
