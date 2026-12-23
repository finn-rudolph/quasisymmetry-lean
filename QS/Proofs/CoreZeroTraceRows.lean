module

public import QS.Proofs.CoreZeroSkew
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

/-! First order equations for u=NΨ and v=LΨ. These suffice for the current contradiction without a
full ambient fourth tensor. -/

@[expose] public section

namespace QS.CoreZero.Frame

open Set Filter Topology Asymptotics Background
open scoped ContDiff

noncomputable section

variable (c : Frame)

def hR := c.height * c.rePart
def hI := c.height * c.imPart
def hJ := c.A * c.J

def errR := c.drift c.N c.N - c.drift c.L c.L +
  c.speed * (c.lossEntry c.N c.N - c.lossEntry c.L c.L)
def errI := c.drift c.N c.L + c.drift c.L c.N +
  c.speed * (c.lossEntry c.N c.L + c.lossEntry c.L c.N)
def errJ := c.drift c.N c.L - c.drift c.L c.N +
  c.speed * (c.lossEntry c.N c.L - c.lossEntry c.L c.N + (c.spin + c.spin)) +
  c.A * c.defct
def twist := D (bracket c.N c.L) c.b.Ψ

theorem shR : c.Smooth c.hR := c.sHeight.mul c.sRe
theorem shI : c.Smooth c.hI := c.sHeight.mul c.sIm
theorem shJ : c.Smooth c.hJ := c.sA.mul c.sJ

variable {x : E3}

/-- Use the pointwise parallel current, including the full defect. -/
theorem curl_normal (hx : x ∈ c.patch) :
    dot c.L (D c.N c.b.B) x - dot c.N (D c.L c.b.B) x =
      c.speed x * (c.J x - c.defct x) := by
  have he : c.J x - c.defct x = inner ℝ (curl c.b.B x) (c.b.B x) / c.speed x ^ 2 :=
    sub_sub_cancel _ _
  have h := c.speed_ne hx
  rw [he, dot, dot, D, D, real_inner_comm (fderiv ℝ c.b.B x (c.N x)),
    real_inner_comm (fderiv ℝ c.b.B x (c.L x)), inner_fderiv_sub_inner_fderiv,
    inner_cross_eq, c.NL hx, ← c.speed_smul hx, real_inner_smul_right]
  field_simp

theorem rowR (hx : x ∈ c.patch) :
    c.hR x + D c.N c.v x + D c.L c.u x = c.errR x := by
  rw [c.d_v hx, c.d_u hx, c.kNN, c.kLL]
  simp only [hR, rePart, errR, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  ring

theorem rowI (hx : x ∈ c.patch) :
    c.hI x - D c.N c.u x + D c.L c.v x = c.errI x := by
  rw [c.d_u hx, c.d_v hx, c.kNL hx, c.kLN hx]
  simp only [hI, imPart, errI, Pi.add_apply, Pi.mul_apply]
  ring

theorem rowJ (hx : x ∈ c.patch) :
    c.hJ x - D c.N c.u x - D c.L c.v x = c.errJ x := by
  rw [c.d_u hx, c.d_v hx, c.kNL hx, c.kLN hx]
  simp only [hJ, errJ, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, ← c.pairing hx]
  have he := c.curl_normal hx
  rw [sub_eq_iff_eq_add.mp he]
  ring

theorem rowT (hx : x ∈ c.patch) :
    D c.N c.v x - D c.L c.u x = c.twist x :=
  c.commute c.sN c.sL c.sΨ hx

/-- K's projection on T times the axial part of DK, using K·axisField. -/
theorem spin_eq (hx : x ∈ c.patch) :
    c.spin x = (c.helic x - dot c.b.K c.N x * dot c.N c.axisField x -
      dot c.b.K c.L x * dot c.L c.axisField x) * (c.height x)⁻¹ := by
  have h := c.height_ne hx
  have a : c.helic x = c.height x * c.spin x + dot c.b.K c.N x * dot c.N c.axisField x +
      dot c.b.K c.L x * dot c.L c.axisField x := by
    simp only [helic, spin, height, dot]
    conv_lhs => rw [c.resolve hx (c.b.K x)]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_comm (c.T x) (c.b.K x)]
  rw [a]
  field_simp
  ring

variable {g : Scalar}

structure Flux (g : Scalar) : Prop where
  grow : c.s =O[atTop] g
  u : c.Low g c.u
  v : c.Low g c.v

namespace Flux

variable {c}

theorem normal (h : c.Flux g) : c.Low g (dot c.b.K c.N) := by
  refine (h.v.right h.grow (c.sSpeed.inv fun _ hx => c.speed_ne hx)).congr ?_
  intro x hx
  simp only [Pi.mul_apply, Pi.inv_apply, c.v_eq hx]
  field_simp [c.speed_ne hx]

theorem binormal (h : c.Flux g) : c.Low g (dot c.b.K c.L) := by
  refine (h.u.right h.grow (c.sSpeed.inv fun _ hx => c.speed_ne hx).neg).congr ?_
  intro x hx
  simp only [Pi.mul_apply, Pi.inv_apply, c.u_eq hx, neg_mul_neg]
  field_simp [c.speed_ne hx]

theorem spin (h : c.Flux g) : c.Low g c.spin :=
  ((((c.low_helic h.grow).sub (h.normal.right h.grow (c.prod c.sN c.sAxis))).sub
    (h.binormal.right h.grow (c.prod c.sL c.sAxis))).right h.grow
      (c.sHeight.inv fun _ hx => c.height_ne hx)).congr fun _ hx => (c.spin_eq hx).symm

theorem drift (h : c.Flux g) {X Y : VF} (hx : c.Smooth X) (hy : c.Smooth Y)
    (hk : c.Low g (dot c.b.K Y)) : c.Low g (c.drift X Y) :=
  ((hk.left h.grow (c.dir c.sSpeed hx)).add
    (h.v.right h.grow (c.prod c.sN (c.dir hy hx)))).sub
      (h.u.right h.grow (c.prod c.sL (c.dir hy hx)))

theorem errR (h : c.Flux g) : c.Low g c.errR :=
  ((h.drift c.sN c.sN h.normal).sub (h.drift c.sL c.sL h.binormal)).add
    (((c.low_lossEntry h.grow c.sN c.sN).sub
      (c.low_lossEntry h.grow c.sL c.sL)).left h.grow c.sSpeed)

theorem errI (h : c.Flux g) : c.Low g c.errI :=
  ((h.drift c.sN c.sL h.binormal).add (h.drift c.sL c.sN h.normal)).add
    (((c.low_lossEntry h.grow c.sN c.sL).add
      (c.low_lossEntry h.grow c.sL c.sN)).left h.grow c.sSpeed)

theorem errJ (h : c.Flux g) : c.Low g c.errJ :=
  (((h.drift c.sN c.sL h.binormal).sub (h.drift c.sL c.sN h.normal)).add
    ((((c.low_lossEntry h.grow c.sN c.sL).sub (c.low_lossEntry h.grow c.sL c.sN)).add
      (h.spin.add h.spin)).left h.grow c.sSpeed)).add ((c.low_defct h.grow).left h.grow c.sA)

theorem dΨ (h : c.Flux g) {X : VF} (hx : c.Smooth X) : c.Low g (D X c.b.Ψ) :=
  ((h.u.left h.grow (c.prod hx c.sN)).add (h.v.left h.grow (c.prod hx c.sL))).congr
    fun _ hy => (c.transverse hy X).symm

theorem twist (h : c.Flux g) : c.Low g c.twist :=
  h.dΨ (c.sBracket c.sN c.sL)

end Flux

end

end QS.CoreZero.Frame
