module

public import QS.Proofs.CoreZeroFrame
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Moving derivative rules and pointwise flux identities. -/

@[expose] public section

namespace QS.CoreZero.Frame

open Set Filter Topology Asymptotics Background
open scoped ContDiff

noncomputable section

variable (c : Frame)

variable {X Y : VF} {f g : RF} {x : E3}

theorem d_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : E3 → E}
    (X : VF) (he : EqOn u v c.patch) (hx : x ∈ c.patch) :
    D X u x = D X v x := by
  have e : u =ᶠ[𝓝 x] v := he.eventuallyEq_of_mem (c.op.mem_nhds hx)
  exact DFunLike.congr_fun e.fderiv_eq _

theorem d_mul (X : VF) (hf : c.Smooth f) (hg : c.Smooth g) (hx : x ∈ c.patch) :
    D X (f * g) x = f x * D X g x + D X f x * g x := by
  unfold D
  rw [fderiv_mul (c.df hf hx) (c.df hg hx), add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]
  ring

theorem d_sub (X : VF) (hf : c.Smooth f) (hg : c.Smooth g) (hx : x ∈ c.patch) :
    D X (f - g) x = D X f x - D X g x := by
  unfold D
  rw [fderiv_sub (c.df hf hx) (c.df hg hx), sub_apply]

theorem d_add (X : VF) (hf : c.Smooth f) (hg : c.Smooth g) (hx : x ∈ c.patch) :
    D X (f + g) x = D X f x + D X g x := by
  unfold D
  rw [fderiv_add (c.df hf hx) (c.df hg hx), add_apply]

theorem d_dot (Z : VF) (hf : c.Smooth X) (hg : c.Smooth Y) (hx : x ∈ c.patch) :
    D Z (dot X Y) x = dot X (D Z Y) x + dot (D Z X) Y x :=
  fderiv_inner_apply ℝ (c.df hf hx) (c.df hg hx) _

theorem d_D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E3 → E}
    (X : VF) (hy : c.Smooth Y) (hf : c.Smooth u) (hx : x ∈ c.patch) :
    D X (D Y u) x =
      fderiv ℝ (fderiv ℝ u) x (X x) (Y x) + D (D X Y) u x := by
  unfold D
  rw [fderiv_clm_apply (c.df (hf.fderiv_of_isOpen c.op (by simp)) hx) (c.df hy hx)]
  simp [add_comm]

theorem sBracket (hX : c.Smooth X) (hY : c.Smooth Y) : c.Smooth (bracket X Y) :=
  (c.dir hY hX).sub (c.dir hX hY)

theorem commute (hX : c.Smooth X) (hY : c.Smooth Y) (hf : c.Smooth f) (hx : x ∈ c.patch) :
    D X (D Y f) x - D Y (D X f) x = D (bracket X Y) f x := by
  rw [c.d_D X hY hf hx, c.d_D Y hX hf hx,
    (hf.contDiffAt (c.op.mem_nhds hx)).isSymmSndFDerivAt (by simp) (X x) (Y x)]
  simp [bracket, D]

theorem d_prim (hx : x ∈ c.patch) (w : E3) :
    fderiv ℝ c.b.Ψ x w = c.speed x * inner ℝ (c.b.K x) (cross w (c.T x)) := by
  rw [fderiv_eq_inner_gradient, c.b.core.extended.primitive.gradient_eq x (c.sub hx),
    inner_cross_eq, real_inner_comm (cross (c.b.K x) w), inner_cross_eq, ← c.speed_smul hx,
    cross_smul_right, real_inner_smul_right]

theorem u_eq (hx : x ∈ c.patch) :
    c.u x = -(c.speed x * dot c.b.K c.L x) := by
  rw [u, D, c.d_prim hx, anti (c.N x) (c.T x), inner_neg_right, mul_neg]
  rfl

theorem v_eq (hx : x ∈ c.patch) :
    c.v x = c.speed x * dot c.b.K c.N x := by
  rw [v, D, c.d_prim hx, c.LT hx]
  rfl

theorem t_eq (hx : x ∈ c.patch) :
    D c.T c.b.Ψ x = 0 := by
  rw [D, c.d_prim hx]
  have h : cross (c.T x) (c.T x) = 0 := by
    apply E3.ext3 <;> simp [cross_apply_zero, cross_apply_one, cross_apply_two, mul_comm]
  rw [h, inner_zero_right, mul_zero]

theorem proj (hx : x ∈ c.patch) (X : VF) (f : RF) :
    D X f x = dot X c.T x * D c.T f x + dot X c.N x * D c.N f x + dot X c.L x * D c.L f x := by
  simp only [D, dot]
  conv_lhs => rw [c.resolve hx (X x)]
  simp only [map_add, map_smul, smul_eq_mul]

theorem transverse (hx : x ∈ c.patch) (X : VF) :
    D X c.b.Ψ x = dot X c.N x * c.u x + dot X c.L x * c.v x := by
  rw [c.proj hx X c.b.Ψ, c.t_eq hx, mul_zero, zero_add]
  rfl

theorem splitK (hx : x ∈ c.patch) : c.speed x • c.b.K x =
    c.height x • c.b.B x + c.v x • c.N x - c.u x • c.L x := by
  conv_lhs => rw [c.resolve hx (c.b.K x)]
  rw [c.u_eq hx, c.v_eq hx, height, dot, dot, dot, ← c.speed_smul hx,
    real_inner_comm (c.T x), smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    smul_smul, neg_smul, sub_neg_eq_add, mul_comm (c.speed x) (inner ℝ (c.T x) (c.b.K x))]

theorem normal_orth (hx : x ∈ c.patch) : dot c.b.B c.N x = 0 := by
  rw [dot, ← c.speed_smul hx, real_inner_smul_left, real_inner_comm, c.NT hx, mul_zero]

theorem binormal_orth (hx : x ∈ c.patch) : dot c.b.B c.L x = 0 := by
  rw [dot, ← c.speed_smul hx, real_inner_smul_left, real_inner_comm]
  exact mul_eq_zero_of_right _ (inner_cross_self_left _ _)

/-- Remainder in the projection derivative. -/
def drift (X Y : VF) :=
  D X c.speed * (dot c.b.K Y) + c.v * dot c.N (D X Y) - c.u * dot c.L (D X Y)

theorem proj_diff (hx : x ∈ c.patch) (X : VF) (hY : c.Smooth Y)
    (hy : ∀ y ∈ c.patch, dot c.b.B Y y = 0) :
    D X (c.speed * dot c.b.K Y) x = c.drift X Y x +
        c.speed x * dot Y (D X c.b.K) x - c.height x * dot Y (D X c.b.B) x := by
  have q := c.d_eq X (v := fun _ => 0) (u := dot c.b.B Y) (fun _ hz => hy _ hz) hx
  rw [c.d_dot X c.sB hY hx, D, fderiv_const_apply, zero_apply] at q
  have h := congrArg (fun a => inner ℝ a (D X Y x)) (c.splitK hx)
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at h
  rw [c.d_mul X c.sSpeed (c.prod c.sK hY) hx, c.d_dot X c.sK hY hx]
  simp only [drift, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, dot] at q ⊢
  rw [real_inner_comm (Y x) (D X c.b.B x)] at q
  rw [real_inner_comm (Y x) (D X c.b.K x)]
  linear_combination h + c.height x * q

theorem d_u (hx : x ∈ c.patch) (X : VF) : D X c.u x =
    c.height x * dot c.L (D X c.b.B) x - c.speed x * dot c.L (D X c.b.K) x -
      c.drift X c.L x := by
  have eq : EqOn c.u (-(c.speed * dot c.b.K c.L)) c.patch := fun _ h => c.u_eq h
  rw [c.d_eq X eq hx, D, fderiv_neg, neg_apply]
  have h := c.proj_diff hx X c.sL (fun _ h => c.binormal_orth h)
  unfold D at h ⊢
  rw [h]
  ring

theorem d_v (hx : x ∈ c.patch) (X : VF) : D X c.v x =
    c.drift X c.N x + c.speed x * dot c.N (D X c.b.K) x -
      c.height x * dot c.N (D X c.b.B) x :=
  (c.d_eq X (v := c.speed * dot c.b.K c.N) (fun _ h => c.v_eq h) hx).trans
    (c.proj_diff hx X c.sN fun _ h => c.normal_orth h)

end

end QS.CoreZero.Frame
