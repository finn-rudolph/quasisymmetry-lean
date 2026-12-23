module

public import QS.Proofs.CoreZeroGainPrimitiveRate
public import QS.Proofs.CoreZeroGainFields
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

/-! Evaluation of the primitive on a moving test vector. -/

@[expose] public section

namespace QS.CoreZero

open Set CoreVariation Filter Topology
open scoped ContDiff

noncomputable section

namespace Background

variable {b : Background} {W : Set E3} {x z : E3}

theorem Ready.Y_add (hw : b.Ready W) (hz : z ∈ W) (hx : x ∈ W) (u v : E3) :
    b.Y z (u+v) x = b.Y z u x + b.Y z v x := by
  unfold Y averaged
  rw [← intervalIntegral.integral_add
    (((hw.primitive_row u).cont_time hw hz hx).intervalIntegrable _ _)
    (((hw.primitive_row v).cont_time hw hz hx).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [weighted,pairing,Q,rotatePoint_eq_rotateCLM,zero_add,sub_zero,
    map_add,inner_add_left,mul_add]

theorem Y_smul (b : Background) (z x : E3) (a : ℝ) (v : E3) :
    b.Y z (a • v) x = a * b.Y z v x := by
  unfold Y averaged
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [weighted,pairing,Q,rotatePoint_eq_rotateCLM,zero_add,sub_zero,
    map_smul,real_inner_smul_left]
  ring

def e3 (i : Fin 3) : E3 := EuclideanSpace.single i 1

theorem Ready.Y_eval (hw : b.Ready W) (hz : z ∈ W) (hx : x ∈ W) (v : E3) :
    b.Y z v x = v 0*b.Y z (e3 0) x + v 1*b.Y z (e3 1) x + v 2*b.Y z (e3 2) x := by
  conv_lhs => rw [E3.eq_sum_single v]
  rw [hw.Y_add hz hx,hw.Y_add hz hx,Y_smul,Y_smul,Y_smul]
  rfl

theorem Ready.Y_spin (hw : b.Ready W) (hz : z ∈ W) (hx : x ∈ W) (v : E3) :
    b.Y z (b.spin z v) x = v 0*b.Y z (b.spin z (e3 0)) x +
      v 1*b.Y z (b.spin z (e3 1)) x + v 2*b.Y z (b.spin z (e3 2)) x := by
  conv_lhs => rw [E3.eq_sum_single v]
  simp only [spin,cross_add_right',cross_smul_right',hw.Y_add hz hx,Y_smul,e3]

theorem Ready.Y_sub (hw : b.Ready W) (hz : z ∈ W) (hx : x ∈ W) (u v : E3) :
    b.Y z (u-v) x = b.Y z u x - b.Y z v x :=
  eq_sub_iff_add_eq.mpr (by rw [← hw.Y_add hz hx,sub_add_cancel])

end Background

namespace Orbit.Run

open Background

variable (r : Run) {x z : E3}

def probe (P : Vector) : Field := fun z x => r.b.Y z (P z x) x
def coordinate (P : Vector) (i : Fin 3) : Field := fun z x => P z x i
def basisY (i : Fin 3) : Field := fun z => r.b.Y z (e3 i)
def term (P : Vector) (i : Fin 3) := coordinate P i * r.basisY i

theorem probe_eq (P : Vector) :
    r.same (r.probe P) (r.term P 0 + r.term P 1 + r.term P 2) :=
  fun _ hz _ hx => r.hw.Y_eval hz.1 hx.1 _

theorem smooth_basis (i) : r.Sm (r.basisY i) :=
  (r.hw.sY _).mono (fun _ hp => ⟨hp.1.1,hp.2.1⟩)

theorem smooth_term {P : Vector} (s : r.Sm P) (i) : r.Sm (r.term P i) :=
  (r.sm_coord s i).mul (r.smooth_basis i)

theorem smooth_probe {P : Vector} (s : r.Sm P) : r.Sm (r.probe P) := by
  have h := r.smooth_term s
  refine (((h 0).add (h 1)).add (h 2)).congr fun p hp => r.probe_eq P _ hp.1 hp.2

def turning (P : Vector) : Vector :=
  fun z x => D r.b.K (P z) x - r.b.spin z (P z x)

theorem term_rate {P : Vector} (s : r.Sm P) (hz : z ∈ r.frame.patch)
    (hx : x ∈ r.frame.patch) (i : Fin 3) :
    D r.b.K (r.term P i z) x =
      P z x i * (r.b.err z x i - r.b.Y z (r.b.spin z (e3 i)) x) +
        D r.b.K (P z) x i * r.b.Y z (e3 i) x := by
  have d := r.frame.d_mul r.b.K (r.section_sm (r.sm_coord s i) hz)
    (r.section_sm (r.smooth_basis i) hz) hx
  have a : D r.b.K (r.basisY i z) x =
      r.b.err z x i - r.b.Y z (r.b.spin z (e3 i)) x := by
    have g := r.hw.dY hz.1 hx.1 (e3 i)
    rw [e3,EuclideanSpace.inner_single_left] at g
    simpa only [map_one,one_mul] using! g
  have b : D r.b.K (fun y => P z y i) x = D r.b.K (P z) x i :=
    fderiv_component (r.frame.df (r.section_sm s hz) hx) _ _
  rw [a,b] at d
  exact d

theorem probe_rate {P : Vector} (s : r.Sm P) (hz : z ∈ r.frame.patch)
    (hx : x ∈ r.frame.patch) :
    D r.b.K (r.probe P z) x =
      inner ℝ (P z x) (r.b.err z x) + r.probe (r.turning P) z x := by
  have d (i) := r.section_sm (r.smooth_term s i) hz
  have e := r.frame.d_eq r.b.K (r.probe_eq P z hz) hx
  simp only [Pi.add_apply] at e
  rw [e,r.frame.d_add (f := r.term P 0 z + r.term P 1 z) r.b.K ((d 0).add (d 1)) (d 2) hx,
    r.frame.d_add r.b.K (d 0) (d 1) hx]
  rw [r.term_rate s hz hx,r.term_rate s hz hx,r.term_rate s hz hx]
  unfold probe turning
  rw [r.hw.Y_sub hz.1 hx.1,r.hw.Y_spin hz.1 hx.1 (P z x),
    r.hw.Y_eval hz.1 hx.1 (D r.b.K (P z) x),inner_eq_sum3]
  ring

end Orbit.Run
end
end QS.CoreZero
