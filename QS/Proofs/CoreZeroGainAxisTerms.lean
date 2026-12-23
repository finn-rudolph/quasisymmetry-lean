module

public import QS.Proofs.CoreZeroGainLapProduct
import QS.Proofs.AngularDefectCurrent
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Core values needed to evaluate the diagonal. These are finite
conditions on the Frenet frame and the first derivatives of c. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

def bend := r.c/r.sqSpeed
def pivot := r.c*r.bend

theorem sBend : r.frame.Smooth r.bend := r.sC.div r.sSq fun _ hx =>
  (r.b.fill.equilibrium.strengthSq_pos (r.frame.sub hx)).ne'

theorem sPivot : r.frame.Smooth r.pivot := r.sC.mul r.sBend

theorem pivotUnit : r.here r.pivot =Θ[sweep] (1:Sig) :=
  r.here_unit r.sPivot fun _ hx => mul_ne_zero (r.frame.force_ne hx)
    (div_ne_zero (r.frame.force_ne hx) (r.b.fill.equilibrium.strengthSq_pos (r.frame.sub hx)).ne')

structure AxisTerms : Prop where
  gradN : r.Vanish (D r.N r.c-3*r.pivot)
  gradL : r.Vanish (D r.L r.c)
  normal : r.Vanish (r.timePart r.BN-(-2*r.bend))
  side : r.Vanish (r.timePart r.BL)
  twist : r.Parallel (bracket r.L r.N)

variable {r} {X Y : VF} {f g h k : Field} {a b : RF}

theorem Adjust.sum (p : r.Adjust (act X f) g) (q : r.Adjust (act X h) k)
    (s : r.Sm f) (t : r.Sm h) (u : r.frame.Smooth X) :
    r.Adjust (act X (f+h)) (g+k) := Adjust.dirSum u s t p q

theorem Adjust.four (p : r.Adjust f g) : r.Adjust (4*f) (4*g) :=
  p.two.two.shift (by ring) |>.eq (by ring)

theorem timeProjection (s : r.frame.Smooth X) (t : r.frame.Smooth Y) :
    r.Cong 1 (act X (act Y (r.d r.phi)))
      (-(fixed (r.timePart Y)*(fixed r.c*act X (r.x r.phi))) +
      fixed (r.horizontal Y)*act X (r.x (r.d r.phi)) +
        fixed (r.verticalPart Y)*act X (r.y (r.d r.phi))) := by
  have p := (r.mildU.step r.frame.sN).mul (r.fixed_sm r.sC)
  have q : r.Match (r.d (r.d r.phi)) (-(fixed r.c*r.x r.phi)) := by
    rw [← mul_neg]; exact r.matchDU
  have a := project₂ r.basicDU r.basicU.second (Match.self r _ _) s t
  have k := Cong.negdir q r.basicU.second.sm p.sm s
  have h := Cong.coef (r.mildU.step r.frame.sN) s (r.fixed_sm r.sC)
  have u := ((Cong.refl (r := r) (n := 1) 0).sub h).shift (zero_sub _)
  have v := (k.trans (u.eq (zero_sub _))).mul (r.fixed_sm (r.sTime t))
  exact a.trans (((v.eq (mul_neg _ _)).add (Cong.refl _)).add (Cong.refl _))

def timeCorrections (r : Run) :=
  -(fixed (r.timePart r.BN)*(fixed r.c*r.x (r.x r.phi))) +
  -(fixed (r.timePart r.BL)*(fixed r.c*r.y (r.x r.phi)))

theorem cornersD (r : Run) : r.Cong 1 (r.corners (r.d r.phi))
    (r.timeCorrections-r.stress (r.d r.phi)) := by
  have k := (timeProjection r.frame.sN r.sBN).add (timeProjection r.frame.sL r.sBL)
  have p := (Cong.refl r.timeCorrections).add (r.short_eq r.mildDU)
  apply (k.eq ?_).trans (p.eq (sub_eq_add_neg _ _).symm)
  unfold timeCorrections shortCorners x y
  rw [show r.frame.N = r.N from rfl,show r.frame.L = r.L from rfl]
  ring

def leading (r : Run) := fixed r.pivot*r.x (r.x r.phi)

theorem AxisTerms.time (p : r.AxisTerms) :
    r.Adjust r.timeCorrections (2*r.leading) := by
  have n := (p.normal.xx.mul r.sC)
  have a := p.side.yx.mul r.sC
  have k := ((Offset.low (r.mildZero (n := 1))).sub n).sub a
  unfold Adjust timeCorrections leading pivot
  rw [show fixed (r.c*r.bend) = fixed r.c*fixed r.bend from rfl]
  change r.Offset (0 - fixed r.c*((fixed (r.timePart r.BN) - (-2*fixed r.bend))*r.x (r.x r.phi)) -
    fixed r.c*(fixed (r.timePart r.BL)*r.y (r.x r.phi))) at k
  convert k using 1
  ring

end Run


end
end QS.CoreZero.Orbit
