module

public import QS.Proofs.CoreZeroUpgrade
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

/-! Commute the two transverse derivatives on u and v. The real and imaginary combinations have
only first-order errors and differentiated fit errors. -/

@[expose] public section

namespace QS.CoreZero.Frame

open Set Filter Topology Asymptotics Background
open scoped ContDiff

noncomputable section

variable (c : Frame)

def realComb := D c.N c.hR + D c.L c.hI + D c.L c.hJ
def imagComb := D c.N c.hI - D c.L c.hR - D c.N c.hJ

theorem double_u : EqOn (c.errR - c.twist) (c.hR + (D c.L c.u + D c.L c.u)) c.patch := by
  intro x hx
  simp only [Pi.sub_apply, Pi.add_apply, ← c.rowR hx, ← c.rowT hx]
  ring

theorem double_v : EqOn (c.errR + c.twist) (c.hR + (D c.N c.v + D c.N c.v)) c.patch := by
  intro x hx
  simp only [Pi.add_apply, ← c.rowR hx, ← c.rowT hx]
  ring

theorem double_N : EqOn (c.errI + c.errJ) (c.hI + c.hJ - (D c.N c.u + D c.N c.u)) c.patch := by
  intro x hx
  simp only [Pi.sub_apply, Pi.add_apply, ← c.rowI hx, ← c.rowJ hx]
  ring

theorem double_L : EqOn (c.errI - c.errJ) (c.hI - c.hJ + (D c.L c.v + D c.L c.v)) c.patch := by
  intro x hx
  simp only [Pi.sub_apply, Pi.add_apply, ← c.rowI hx, ← c.rowJ hx]
  ring

variable {c} {g : Scalar}

theorem Flux.realComb (h : c.Flux g) : c.Band g c.realComb := by
  have k := h.u.step _ (c.sBracket c.sN c.sL)
  have a := (h.errR.sub h.twist).step _ c.sN
  have d := (h.errI.add h.errJ).step _ c.sL
  refine ((a.add d).sub (k.add k)).congr ?_
  intro x hx
  simp only [Frame.realComb, Pi.sub_apply, Pi.add_apply]
  have l := c.dir c.su c.sL
  have n := c.dir c.su c.sN
  erw [c.d_eq c.N c.double_u hx, c.d_eq c.L c.double_N hx,
    c.d_add c.N c.shR (l.add l) hx, c.d_add c.N l l hx,
    c.d_sub c.L (c.shI.add c.shJ) (n.add n) hx, c.d_add c.L n n hx,
    c.d_add c.L c.shI c.shJ hx, ← c.commute c.sN c.sL c.su hx]
  ring

theorem Flux.imagComb (h : c.Flux g) : c.Band g c.imagComb := by
  have k := h.v.step _ (c.sBracket c.sN c.sL)
  have a := (h.errI.sub h.errJ).step _ c.sN
  have d := (h.errR.add h.twist).step _ c.sL
  refine ((a.sub d).sub (k.add k)).congr ?_
  intro x hx
  simp only [Frame.imagComb, Pi.sub_apply]
  have l := c.dir c.sv c.sL
  have n := c.dir c.sv c.sN
  erw [c.d_eq c.N c.double_L hx, c.d_eq c.L c.double_v hx,
    c.d_add c.N (c.shI.sub c.shJ) (l.add l) hx, c.d_add c.N l l hx,
    c.d_add c.L c.shR (n.add n) hx, c.d_add c.L n n hx,
    c.d_sub c.N c.shI c.shJ hx, Pi.add_apply, ← c.commute c.sN c.sL c.sv hx]
  ring

variable (c)

def realResidual := D c.N c.rePart + D c.L c.imPart + c.speed * D c.L c.J
def imagResidual := D c.N c.imPart - D c.L c.rePart - c.speed * D c.N c.J

theorem real_eq {x : E3} (hx : x ∈ c.patch) : c.realComb x -
    D c.N c.height x * c.rePart x - D c.L c.height x * c.imPart x -
    D c.L c.A x * c.J x = c.realResidual x * c.height x := by
  simp only [realComb, hR, hI, hJ, Pi.add_apply, realResidual, Pi.mul_apply]
  rw [c.d_mul c.N c.sHeight c.sRe hx, c.d_mul c.L c.sHeight c.sIm hx, c.d_mul c.L c.sA c.sJ hx,
    ← c.pairing hx]
  ring

theorem imag_eq {x : E3} (hx : x ∈ c.patch) : c.imagComb x -
    D c.N c.height x * c.imPart x + D c.L c.height x * c.rePart x +
    D c.N c.A x * c.J x = c.imagResidual x * c.height x := by
  simp only [imagComb, hR, hI, hJ, Pi.sub_apply, imagResidual, Pi.mul_apply]
  rw [c.d_mul c.N c.sHeight c.sIm hx, c.d_mul c.L c.sHeight c.sRe hx, c.d_mul c.N c.sA c.sJ hx,
    ← c.pairing hx]
  ring

variable {c}

theorem Measured.R (h : c.Measured g) : c.Band g c.rePart := ⟨c.sRe, c.along_R.size, h.lR⟩
theorem Measured.I (h : c.Measured g) : c.Band g c.imPart := ⟨c.sIm, c.along_I.size, h.lI⟩
theorem Measured.J (h : c.Measured g) : c.Band g c.J := ⟨c.sJ, c.along_J.size, h.lJ⟩

theorem Measured.real (h : c.Measured g) : c.Band g c.realResidual := by
  have e := ((h.flux.realComb.sub (h.R.left h.grow (c.dir c.sHeight c.sN))).sub
    (h.I.left h.grow (c.dir c.sHeight c.sL))).sub (h.J.left h.grow (c.dir c.sA c.sL))
  refine (e.right h.grow (c.sHeight.inv fun _ hx => c.height_ne hx)).congr ?_
  intro x hx
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.inv_apply, c.real_eq hx]
  field_simp [c.height_ne hx]

theorem Measured.imag (h : c.Measured g) : c.Band g c.imagResidual := by
  have e := ((h.flux.imagComb.sub (h.I.left h.grow (c.dir c.sHeight c.sN))).add
    (h.R.left h.grow (c.dir c.sHeight c.sL))).add (h.J.left h.grow (c.dir c.sA c.sN))
  refine (e.right h.grow (c.sHeight.inv fun _ hx => c.height_ne hx)).congr ?_
  intro x hx
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.inv_apply, c.imag_eq hx]
  field_simp [c.height_ne hx]

end

end QS.CoreZero.Frame
