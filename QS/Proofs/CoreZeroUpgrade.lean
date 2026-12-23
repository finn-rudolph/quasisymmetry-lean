module

public import QS.Proofs.CoreZeroAlong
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

/-! Recover the differentiated flux error at the scale of the first transverse derivatives of
shear and current. This replaces estimating the full third derivative by inversion on cubics. -/

@[expose] public section

namespace QS.CoreZero.Frame

open Set Filter Topology Asymptotics Background
open scoped ContDiff

noncomputable section

variable (c : Frame)

structure Measured (g : Scalar) : Prop where
  grow : c.s =O[atTop] g
  nR : c.test (D c.N c.rePart) =O[atTop] g
  lR : c.test (D c.L c.rePart) =O[atTop] g
  nI : c.test (D c.N c.imPart) =O[atTop] g
  lI : c.test (D c.L c.imPart) =O[atTop] g
  nJ : c.test (D c.N c.J) =O[atTop] g
  lJ : c.test (D c.L c.J) =O[atTop] g

theorem measured_one : c.Measured 1 :=
  ⟨c.hc.bounded, c.bound (c.dir c.sRe c.sN), c.bound (c.dir c.sRe c.sL),
    c.bound (c.dir c.sIm c.sN), c.bound (c.dir c.sIm c.sL),
    c.bound (c.dir c.sJ c.sN), c.bound (c.dir c.sJ c.sL)⟩

variable {g : Scalar}

theorem low_from_plane (hs : c.s =O[atTop] g) {Y : VF} (hy : c.Smooth Y)
    (hn : c.Band g (D c.N (D Y c.b.Ψ))) (hl : c.Band g (D c.L (D Y c.b.Ψ))) :
    c.Low g (D Y c.b.Ψ) := by
  refine Low.of_step hs (c.dir c.sΨ hy) (c.small_prim Y hy) ?_
  intro X hx
  have ht := ((c.low_prim (c.sBracket c.sT hy)).up hs).congr (c.T_prim hy).symm
  exact (((ht.left hs (c.prod hx c.sT)).add (hn.left hs (c.prod hx c.sN))).add
    (hl.left hs (c.prod hx c.sL))).congr fun _ hz => (c.proj hz X _).symm

variable {c} {f k : RF}

theorem Band.half (h : c.Band g f) (hs : c.s =O[atTop] g)
    (he : ∀ x ∈ c.patch, f x = 2 * k x) : c.Band g k := by
  refine (h.left hs (contDiffOn_const (c := (1 : ℝ)/2))).congr ?_
  intro x hx
  rw [Pi.mul_apply, he x hx]
  ring

theorem Measured.realRow (h : c.Measured g) : c.Band g c.hR :=
  Band.left (r := c.rePart) ⟨c.sRe,c.along_R.size,h.lR⟩ h.grow c.sHeight

theorem Measured.imagRow (h : c.Measured g) : c.Band g c.hI :=
  Band.left (r := c.imPart) ⟨c.sIm,c.along_I.size,h.lI⟩ h.grow c.sHeight

theorem Measured.currentRow (h : c.Measured g) : c.Band g c.hJ :=
  Band.left (r := c.J) ⟨c.sJ,c.along_J.size,h.lJ⟩ h.grow c.sA

theorem Measured.flux (h : c.Measured g) : c.Flux g := by
  have a := (c.flux_one.errR.up h.grow).sub h.realRow
  have d := c.flux_one.twist.up h.grow
  have r := h.imagRow.sub (c.flux_one.errI.up h.grow)
  have j := h.currentRow.sub (c.flux_one.errJ.up h.grow)
  have ha (x) (hx : x ∈ c.patch) : (c.errR - c.hR) x = D c.N c.v x + D c.L c.u x := by
    rw [Pi.sub_apply, ← c.rowR hx]; ring
  have hr (x) (hx : x ∈ c.patch) : (c.hI - c.errI) x = D c.N c.u x - D c.L c.v x := by
    rw [Pi.sub_apply, ← c.rowI hx]; ring
  have hj (x) (hx : x ∈ c.patch) : (c.hJ - c.errJ) x = D c.N c.u x + D c.L c.v x := by
    rw [Pi.sub_apply, ← c.rowJ hx]; ring
  have nu : c.Band g (D c.N c.u) := (j.add r).half h.grow fun x hx => by
    rw [Pi.add_apply, hj x hx, hr x hx]; ring
  have lu : c.Band g (D c.L c.u) := (a.sub d).half h.grow fun x hx => by
    rw [Pi.sub_apply, ha x hx, ← c.rowT hx]; ring
  have nv : c.Band g (D c.N c.v) := (a.add d).half h.grow fun x hx => by
    rw [Pi.add_apply, ha x hx, ← c.rowT hx]; ring
  have lv : c.Band g (D c.L c.v) := (j.sub r).half h.grow fun x hx => by
    rw [Pi.sub_apply, hj x hx, hr x hx]; ring
  exact ⟨h.grow, c.low_from_plane h.grow c.sN nu lu, c.low_from_plane h.grow c.sL nv lv⟩

end

end QS.CoreZero.Frame
