module

public import QS.Proofs.CoreZeroFrameRate
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import QS.Proofs.AngularDefectFlow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Velocity components, spatial basis and initial conditions for the actual fit. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


namespace Patch

variable (c : Patch) {p : Pair} {v : Spatial}

def component (v : Spatial) := dot (delta c.b) v / c.N

theorem scomp (sv : c.Sm v) : c.Sm (c.component v) :=
  (c.sdot c.sdelta sv).div c.sN fun _ hp => c.nn hp

def m : Motion c.basis where
  u := c.component c.X
  h := c.component c.D
  w := c.component c.Y
  su := c.scomp c.sX
  sh := c.scomp c.sD
  sw := c.scomp c.sY

def g := dot c.B c.X / c.d
def k := dot c.B c.Y / c.d

theorem sg : c.Sm c.g := (c.sdot c.sB c.sX).div c.sd fun _ hp => c.dn hp
theorem sk : c.Sm c.k := (c.sdot c.sB c.sY).div c.sd fun _ hp => c.dn hp

theorem departure (hp : p ∈ c.U) :
    delta c.b p = c.m.u p • c.X p + c.m.w p • c.Y p + c.m.h p • c.D p :=
  c.resolve hp _

theorem departure_eq : EqOn (delta c.b) (c.m.u • c.X + c.m.w • c.Y + c.m.h • c.D) c.U :=
  fun _ hp => c.departure hp

theorem generator (hp : p ∈ c.U) : c.m.speed p = (0,c.b.K p.2) := by
  have h : c.b.K p.2 - c.D p = _ := c.departure hp
  change (0,c.D p) + c.m.u p • (0,c.X p) + c.m.w p • (0,c.Y p) + c.m.h p • (0,c.D p) =
    ((0,c.b.K p.2) : Pair)
  apply Prod.ext
  · simp
  · simp only [Prod.snd_add,Prod.smul_snd]
    rw [sub_eq_iff_eq_add.mp h]
    abel

theorem scoord (s : c.Sm v) (i : Fin 3) : c.Sm (fun p => v p i) :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn s

theorem coords : c.m.Coordinates c.b := by
  refine ⟨c.inc,fun _ h => h.1.2.1,?_,?_⟩
  · intro v
    refine ⟨_,_,_,c.scoeff c.sX v,c.scoeff c.sY v,c.scoeff c.sD v,?_⟩
    intro p hp
    apply Prod.ext
    · simp [basis,lift]
    · exact c.resolve hp v
  · intro i
    have a : c.m.Span 0 c.m.u := .input ⟨0,0,0,le_rfl,.inl rfl⟩
    have b : c.m.Span 0 c.m.w := .input ⟨0,0,0,le_rfl,.inr (.inl rfl)⟩
    have d : c.m.Span 0 c.m.h := .input ⟨0,0,0,le_rfl,.inr (.inr rfl)⟩
    have u : c.basis.Smooth (fun p => c.X p i) := c.scoord c.sX _
    have w : c.basis.Smooth (fun p => c.Y p i) := c.scoord c.sY _
    have h : c.basis.Smooth (fun p => c.D p i) := c.scoord c.sD _
    refine (((Motion.Span.mul u a).sum (.mul w b)).sum (.mul h d)).congr
      (c.scoord c.sdelta i) ?_
    intro p hp
    change _ = delta c.b p i
    rw [c.departure hp]
    simp [mul_comm]

theorem delta0 {z : E3} (h : (z,z) ∈ c.U) : delta c.b (z,z) = 0 :=
  sub_eq_zero.mpr (c.hw.fit z h.1.1).velocity

theorem derivDelta (v : Spatial) (hp : p ∈ c.U) :
    dir (lift v) (delta c.b) p =
    fderiv ℝ c.b.K p.2 (v p) - cross (c.e p) (v p) := by
  change fderiv ℝ (c.K - c.D) p (0,v p) = _
  rw [fderiv_sub (c.df c.sK hp) (c.df c.sD hp),sub_apply,frozen (c.df c.sK hp)]
  exact congrArg (_ - ·) (c.dD v hp)

theorem initial {z : E3} (hp : (z,z) ∈ c.U) :
    c.m.u (z,z) = 0 ∧ c.m.w (z,z) = 0 ∧ c.m.h (z,z) = 0 ∧
      dir c.basis.D c.m.w (z,z) = 0 := by
  have e (v) : c.component v (z,z) = 0 := by simp [component,dot,c.delta0 hp]
  refine ⟨e _,e _,e _,?_⟩
  have f := c.hw.fit z hp.1.1
  have k : dir (lift c.D) (dot (delta c.b) c.Y) (z,z) = 0 := by
    rw [dDot _ (c.df c.sdelta hp) (c.df c.sY hp),c.delta0 hp,inner_zero_left,zero_add,
      c.derivDelta _ hp,Y,real_inner_smul_right]
    have v := f.vertical
    rw [fderiv_rot_apply] at v
    have d : c.D (z,z) = c.b.K z := f.velocity.symm
    rw [d,show c.e (z,z) = fitAxis c.b.K z from rfl]
    exact mul_eq_zero_of_right _ v
  change dir (lift c.D) (dot (delta c.b) c.Y / c.N) (z,z) = 0
  unfold dir at *
  rw [div_eq_mul_inv,fderiv_mul (c.df (c.sdot c.sdelta c.sY) hp)
    (show DifferentiableAt ℝ (c.N⁻¹) (z,z) from (c.df c.sN hp).inv (c.nn hp))]
  simp [smul_apply,k,show dot (delta c.b) c.Y (z,z) = 0 by simp [dot,c.delta0 hp]]

end Patch

end

end QS.CoreZero.Cylinder
