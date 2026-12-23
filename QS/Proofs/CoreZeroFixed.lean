module

public import QS.Proofs.CoreZeroCommuted
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Return to derivatives with fixed ambient directions. The commuted identities give the two real
parts of the required complex equation and its L derivative. -/

@[expose] public section

namespace QS.CoreZero.Frame

open Set Filter Topology Asymptotics Background
open scoped ContDiff

noncomputable section

variable (c : Frame)

def atL (X : VF) (f : RF) (x : E3) := fderiv ℝ (fderiv ℝ f) x (c.L x) (X x)
def secondReal := c.atL c.N c.rePart + c.atL c.L c.imPart + c.speed * c.atL c.L c.J
def secondImag := c.atL c.N c.imPart - c.atL c.L c.rePart - c.speed * c.atL c.N c.J

variable {x : E3}

theorem d_real (hx : x ∈ c.patch) :
    D c.L c.realResidual x = c.secondReal x + D (D c.L c.N) c.rePart x +
      D (D c.L c.L) c.imPart x + c.speed x * D (D c.L c.L) c.J x +
      D c.L c.speed x * D c.L c.J x := by
  unfold realResidual
  erw [c.d_add c.L ((c.dir c.sRe c.sN).add (c.dir c.sIm c.sL))
    (c.sSpeed.mul (c.dir c.sJ c.sL)) hx,
    c.d_add c.L (c.dir c.sRe c.sN) (c.dir c.sIm c.sL) hx,
    c.d_mul c.L c.sSpeed (c.dir c.sJ c.sL) hx,
    c.d_D c.L c.sN c.sRe hx, c.d_D c.L c.sL c.sIm hx, c.d_D c.L c.sL c.sJ hx]
  simp only [secondReal, Pi.add_apply, Pi.mul_apply, atL]
  ring

theorem d_imag (hx : x ∈ c.patch) :
    D c.L c.imagResidual x = c.secondImag x + D (D c.L c.N) c.imPart x -
      D (D c.L c.L) c.rePart x - c.speed x * D (D c.L c.N) c.J x -
      D c.L c.speed x * D c.N c.J x := by
  unfold imagResidual
  erw [c.d_sub c.L ((c.dir c.sIm c.sN).sub (c.dir c.sRe c.sL))
    (c.sSpeed.mul (c.dir c.sJ c.sN)) hx,
    c.d_sub c.L (c.dir c.sIm c.sN) (c.dir c.sRe c.sL) hx,
    c.d_mul c.L c.sSpeed (c.dir c.sJ c.sN) hx,
    c.d_D c.L c.sN c.sIm hx, c.d_D c.L c.sL c.sRe hx, c.d_D c.L c.sN c.sJ hx]
  simp only [secondImag, Pi.sub_apply, Pi.mul_apply, atL]
  ring

variable {c} {g : Scalar}

theorem Measured.sndReal (h : c.Measured g) : c.test c.secondReal =O[atTop] g := by
  have a := c.along_R.all h.grow h.nR h.lR (c.dir c.sN c.sL)
  have d := c.along_I.all h.grow h.nI h.lI (c.dir c.sL c.sL)
  have j := c.prod_bound c.sSpeed (c.along_J.all h.grow h.nJ h.lJ (c.dir c.sL c.sL))
  have k := c.prod_bound (c.dir c.sSpeed c.sL) h.lJ
  have e := (((h.real.diff.sub k).sub j).sub d).sub a
  have eq : (((c.test (D c.L c.realResidual) - c.test (D c.L c.speed * D c.L c.J)) -
      c.test (c.speed * D (D c.L c.L) c.J)) - c.test (D (D c.L c.L) c.imPart)) -
      c.test (D (D c.L c.N) c.rePart) = c.test c.secondReal := by
    funext i
    simp only [test, Pi.sub_apply, Function.comp_apply, Pi.mul_apply, c.d_real (c.mem i)]
    ring
  rw [← eq]
  exact e

theorem Measured.sndImag (h : c.Measured g) : c.test c.secondImag =O[atTop] g := by
  have a := c.along_I.all h.grow h.nI h.lI (c.dir c.sN c.sL)
  have d := c.along_R.all h.grow h.nR h.lR (c.dir c.sL c.sL)
  have j := c.prod_bound c.sSpeed (c.along_J.all h.grow h.nJ h.lJ (c.dir c.sN c.sL))
  have k := c.prod_bound (c.dir c.sSpeed c.sL) h.nJ
  have e := (((h.imag.diff.add k).add j).add d).sub a
  have eq : (((c.test (D c.L c.imagResidual) + c.test (D c.L c.speed * D c.N c.J)) +
      c.test (c.speed * D (D c.L c.N) c.J)) + c.test (D (D c.L c.L) c.rePart)) -
      c.test (D (D c.L c.N) c.imPart) = c.test c.secondImag := by
    funext i
    simp only [test, Pi.add_apply, Pi.sub_apply, Function.comp_apply, Pi.mul_apply,
      c.d_imag (c.mem i)]
    ring
  rw [← eq]
  exact e

end

end QS.CoreZero.Frame
