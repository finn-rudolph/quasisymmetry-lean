module

public import QS.Proofs.CoreZeroTrace
public import QS.Proofs.CoreZeroLimit
public import QS.Proofs.CoreZeroRecovery
import QS.Proofs.AxialStrengthAxis
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp

/-! Moving orthonormal directions along a sequence of critical points. The operators D X below
differentiate their argument, including any moving directions inside it. -/

@[expose] public section

namespace QS.CoreZero

open Set Filter Topology Asymptotics Background
open scoped ContDiff

noncomputable section

abbrev VF := E3 → E3
abbrev RF := E3 → ℝ

def D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : VF) (f : E3 → E) (x : E3) := fderiv ℝ f x (X x)
def dot (X Y : VF) (x : E3) := inner ℝ (X x) (Y x)
def bracket (X Y : VF) := D X Y - D Y X

structure Frame where
  b : Background
  W : Set E3
  hw : b.Ready W
  hs : b.SmallFit W
  p : ℕ → E3
  hc : b.Critical W p

namespace Frame

variable (c : Frame)

def patch := c.W ∩ {x | fieldCurvature c.b.B x ≠ 0}
def T := fieldTangent c.b.B
def N := normal c.b.B
def L := binormal c.b.B
def speed (x : E3) := ‖c.b.B x‖
def height := dot c.T c.b.K
def A := angularPairing c.b.B c.b.K
def J := current c.b.B c.b.Φ
def defct := currentDefect c.b.B c.b.Φ
def u := D c.N c.b.Ψ
def v := D c.L c.b.Ψ
def rePart := dot c.N (D c.N c.b.B) - dot c.L (D c.L c.b.B)
def imPart := dot c.N (D c.L c.b.B) + dot c.L (D c.N c.b.B)

abbrev Smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E3 → E) :=
  ContDiffOn ℝ ∞ f c.patch

theorem sub : c.patch ⊆ c.b.U := fun _ hx => (c.hw.within hx.1).1
theorem op : IsOpen c.patch :=
  ((ZeroMoment.contDiffOn_fieldCurvature c.b.fill.equilibrium).mono
    (show c.W ⊆ c.b.U from fun _ hx => (c.hw.within hx).1)).continuousOn.isOpen_inter_preimage
    c.hw.open_fit isClosed_singleton.isOpen_compl

theorem mem (n : ℕ) : c.p n ∈ c.patch := ⟨(c.hc.mem n).1, c.hc.curved n⟩
theorem core : c.b.Γ ⊆ c.patch :=
  fun x hx => ⟨c.hw.around hx, norm_pos_iff.mp (c.b.core.curvature_pos x hx)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem df {f : E3 → E} (h : c.Smooth f) {x} (hx : x ∈ c.patch) :
    DifferentiableAt ℝ f x := (h.contDiffAt (c.op.mem_nhds hx)).differentiableAt (by simp)

theorem dir {f : E3 → E} {X : VF} (hf : c.Smooth f) (hX : c.Smooth X) :
    c.Smooth (D X f) := ZeroMoment.contDiffOn_dir hf hX c.op

theorem prod {X Y : VF} (hx : c.Smooth X) (hy : c.Smooth Y) :
    c.Smooth (dot X Y) := hx.inner ℝ hy

theorem sB : c.Smooth c.b.B := c.b.fill.equilibrium.field_smooth.mono c.sub
theorem sK : c.Smooth c.b.K := c.b.core.extended.action.generator_smooth.mono c.sub
theorem sΨ : c.Smooth c.b.Ψ := c.b.core.extended.primitive.smooth.mono c.sub
theorem sT : c.Smooth c.T := (ZeroMoment.contDiffOn_fieldTangent c.b.fill.equilibrium).mono c.sub
theorem sN : c.Smooth c.N := by
  have h := (ZeroMoment.contDiffOn_fieldCurvature c.b.fill.equilibrium).mono c.sub
  exact ((h.norm ℝ fun _ hx => hx.2).inv fun _ hx => norm_ne_zero_iff.mpr hx.2).smul h
theorem sL : c.Smooth c.L := contDiffOn_cross c.sT c.sN
theorem sSpeed : c.Smooth c.speed :=
  c.sB.norm ℝ fun _ hx => c.b.fill.equilibrium.nonzero _ (c.sub hx)
theorem sHeight : c.Smooth c.height := c.prod c.sT c.sK
theorem sA : c.Smooth c.A := c.prod c.sB c.sK
theorem sJ : c.Smooth c.J := c.hw.identity.mean_smooth.mono c.sub
theorem sDefct : c.Smooth c.defct := c.hw.identity.defect_smooth.mono c.sub
theorem su : c.Smooth c.u := c.dir c.sΨ c.sN
theorem sv : c.Smooth c.v := c.dir c.sΨ c.sL
theorem sRe : c.Smooth c.rePart :=
  (c.prod c.sN (c.dir c.sB c.sN)).sub (c.prod c.sL (c.dir c.sB c.sL))
theorem sIm : c.Smooth c.imPart :=
  (c.prod c.sN (c.dir c.sB c.sL)).add (c.prod c.sL (c.dir c.sB c.sN))

variable {x : E3}

theorem speed_ne (hx : x ∈ c.patch) : c.speed x ≠ 0 :=
  norm_ne_zero_iff.mpr (c.b.fill.equilibrium.nonzero x (c.sub hx))

theorem speed_smul (hx : x ∈ c.patch) : c.speed x • c.T x = c.b.B x :=
  smul_inv_smul₀ (c.speed_ne hx) _

theorem pairing (hx : x ∈ c.patch) : c.speed x * c.height x = c.A x := by
  rw [height, dot, ← real_inner_smul_left, c.speed_smul hx]
  rfl

theorem A_ne (hx : x ∈ c.patch) : c.A x ≠ 0 :=
  ne_of_gt (show 0 < angularPairing c.b.B c.b.K x from (c.hw.within hx.1).2)

theorem height_ne (hx : x ∈ c.patch) : c.height x ≠ 0 :=
  right_ne_zero_of_mul (by rw [c.pairing hx]; exact c.A_ne hx)

theorem TT (hx : x ∈ c.patch) : inner ℝ (c.T x) (c.T x) = 1 := by
  rw [real_inner_self_eq_norm_sq, T, fieldTangent, norm_smul, norm_inv,
    Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (show ‖c.b.B x‖ ≠ 0 from c.speed_ne hx), one_pow]

theorem NN (hx : x ∈ c.patch) : inner ℝ (c.N x) (c.N x) = 1 := by
  rw [real_inner_self_eq_norm_sq, N, normal, norm_smul, norm_inv,
    Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx.2), one_pow]

theorem NT (hx : x ∈ c.patch) : inner ℝ (c.N x) (c.T x) = 0 := by
  simp only [N, T, normal, fieldTangent, real_inner_smul_left, real_inner_smul_right,
    Axial.inner_fieldCurvature_field (c.df c.sB hx)
      (c.b.fill.equilibrium.nonzero x (c.sub hx)), mul_zero]

theorem LN (hx : x ∈ c.patch) : cross (c.L x) (c.N x) = -c.T x := by
  change cross (cross (c.T x) (c.N x)) _ = _
  rw [cross_cross_eq_left, real_inner_comm (c.N x), c.NT hx, c.NN hx, zero_smul, one_smul,
    zero_sub]

theorem LT (hx : x ∈ c.patch) : cross (c.L x) (c.T x) = c.N x := by
  change cross (cross (c.T x) (c.N x)) _ = _
  rw [cross_cross_eq_left, c.TT hx, c.NT hx, zero_smul, one_smul, sub_zero]

theorem anti (a d : E3) : cross a d = -cross d a := by
  apply E3.ext3 <;>
    simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.neg_apply] <;> ring

theorem NL (hx : x ∈ c.patch) : cross (c.N x) (c.L x) = c.T x := by
  rw [anti, c.LN hx, neg_neg]

/-- Resolution in the moving frame, by a double cross product. -/
theorem resolve (hx : x ∈ c.patch) (w : E3) : w =
    inner ℝ w (c.T x) • c.T x + inner ℝ w (c.N x) • c.N x + inner ℝ w (c.L x) • c.L x := by
  have ht : cross (c.T x) (c.L x) = -c.N x := by rw [anti, c.LT hx]
  have hw : cross w (c.L x) = inner ℝ w (c.N x) • c.T x - inner ℝ w (c.T x) • c.N x := by
    rw [anti]
    change -cross (cross (c.T x) (c.N x)) w = _
    rw [cross_cross_eq_left, neg_sub, real_inner_comm w, real_inner_comm w (c.T x)]
  have hl : inner ℝ (c.L x) (c.L x) = 1 := by
    change inner ℝ (cross (c.T x) (c.N x)) (c.L x) = _
    rw [inner_cross_eq, c.NL hx, c.TT hx]
  have h := cross_cross_eq_left w (c.L x) (c.L x)
  rw [hw, cross_sub_left, cross_smul_left, ht, cross_smul_left, c.NL hx, hl, one_smul] at h
  rw [← sub_eq_zero]
  calc
    _ = (inner ℝ w (c.N x) • -c.N x - inner ℝ w (c.T x) • c.T x -
      (inner ℝ w (c.L x) • c.L x - w)) := by module
    _ = 0 := by rw [h, sub_self]

end Frame
end
end QS.CoreZero
