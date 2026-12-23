module

public import QS.Proofs.SliceDriftDisk
public import QS.Proofs.SliceDriftLink
public import QS.Proofs.SliceDriftStrip
public import QS.Defs.BinormalMoments
import QS.Lib.RankDiskFrameAxis
import QS.Lib.RankDiskFrameCurl
import QS.Lib.RankDiskFrame
import QS.Lib.RankDiskFrenet
import QS.Lib.RankDiskFrameLinear
import QS.Lib.RankDiskReconstructCalculus
import QS.Proofs.RankSliceEnergy
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Identification of the strip invariants on the central orbit.
The normalization and sign of the binormal here are fixed by the
linear chart lemma Xy_center. -/

@[expose] public section

namespace QS.SliceDrift.Chart

open RankOne Matrix
open scoped ContDiff

noncomputable section

variable {d : Disk} {U : Set E3} {B : E3 → E3} {p : E3 → ℝ}
    (hd : IsStrengthDisk U B p d)

def center (l : ℝ) : d.domain := ⟨(l,0),trivial,times_zero hd.radius_pos⟩

theorem sample_center (a : Fn d) (l : ℝ) : sample hd.radius_pos 0 l a = eval (center hd l) a :=
  sample_eq _ _ (times_zero hd.radius_pos) _

theorem deriv_center {f : ℝ → ℝ} {a : Fn d} (he : ∀ l, eval (center hd l) a = f l) (l : ℝ) :
    eval (center hd l) (D d a) = deriv f l := by
  have h := sample_space hd.radius_pos a 0 (times_zero hd.radius_pos) l
  rw [sample_center hd] at h
  exact (h.congr_of_eventuallyEq (f₁ := f)
    (Filter.Eventually.of_forall fun x => ((sample_center hd a x).trans (he x)).symm)).deriv.symm

theorem vec_D {f : ℝ → E3} {a : Vec (Fn d)} (he : ∀ l, vec (center hd l) a = f l)
    {l : ℝ} {v : E3} (hv : HasDerivAt f v l) :
    vec (center hd l) (vd (D d) a) = v := by
  ext i
  change eval (center hd l) (D d (a i)) = _
  rw [deriv_center hd (f := fun x => f x i)
    (fun x => congrArg (fun y : E3 => y i) (he x))]
  exact ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (f l) i).comp_hasDerivAt l hv).deriv

theorem axis_B (l : ℝ) : vec (center hd l) (surface hd).B =
    Frenet.curvature d.axis l • Frenet.binormal d.axis l :=
  (vec_transverse hd _).trans (RankDisk.Xy_center hd l)

theorem axis_Q (l : ℝ) : vec (center hd l) (surface hd).Q =
    Frenet.curvature d.axis l • Frenet.normal d.axis l :=
  vec_D hd (a := tangent hd) (fun s => (vec_tangent hd _).trans (RankDisk.tangent_eq hd s).symm)
    (RankDisk.Frame.hasDerivAt_tangent hd.smooth_axis hd.curvature_pos l)

theorem axis_DQ (l : ℝ) : vec (center hd l) (vd (D d) (surface hd).Q) =
    deriv (Frenet.curvature d.axis) l • Frenet.normal d.axis l +
      Frenet.curvature d.axis l • deriv (Frenet.normal d.axis) l := by
  have hk := ((RankDisk.curvature_contDiff hd.smooth_axis hd.curvature_pos).differentiable
    (by simp) l).hasDerivAt
  rw [add_comm]
  exact vec_D hd (f := fun x => Frenet.curvature d.axis x • Frenet.normal d.axis x)
    (axis_Q hd) (hk.smul (RankDisk.Frame.hasDerivAt_normal_deriv hd.smooth_axis hd.curvature_pos l))

theorem axis_w (l : ℝ) : eval (center hd l) (surface hd).w = d.data.K l := by
  change eval (center hd l) (transverse hd ⬝ᵥ transverse hd) = _
  rw [eval_dot,real_inner_self_eq_norm_sq,vec_transverse]
  exact RankDisk.norm_Xy_sq hd l

theorem axis_n (l : ℝ) : eval (center hd l) (surface hd).n = (d.data.K l)⁻¹ :=
  (eval_inverse (weight hd) (ha := fun z => (weight_pos hd z).ne') _).trans (congrArg Inv.inv (axis_w hd l))

theorem axis_z (rows : d.HasRows) (l : ℝ) : eval (center hd l) (surface hd).z = d.data.L₀ l := by
  have he := congrArg (eval (center hd l)) (surface hd).Dw
  change eval (center hd l) (D d (surface hd).w) = _ at he
  rw [deriv_center hd (axis_w hd),RankSlice.deriv_K rows.regular,
    map_mul,map_mul,map_ofNat,axis_w hd] at he
  exact (mul_left_cancel₀ (mul_ne_zero (by norm_num) (RankSlice.K_pos rows.regular l).ne') he).symm

theorem axis_τ (l : ℝ) : eval (center hd l) (surface hd).τ = Frenet.torsion d.axis l := by
  rw [Surface.τ,map_mul,axis_n,eval_dot,axis_B]
  change _ * inner ℝ _ (vec (center hd l) (vd (D d) (surface hd).Q)) = _
  rw [axis_DQ hd,real_inner_comm,real_inner_smul_right,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,RankDisk.Frame.inner_normal_binormal]
  change (Frenet.curvature d.axis l ^ 2)⁻¹ * _ = _
  have hk := (hd.curvature_pos l).ne'
  rw [Frenet.torsion]
  field_simp
  ring

theorem axis_y (l : ℝ) : eval (center hd l) (surface hd).y = d.data.y l := by
  rw [Surface.y,map_sub,axis_τ]
  exact congrArg (fun z => Frenet.torsion d.axis l - z) (eval_scalar _ _)

theorem axis_P (l : ℝ) : vec (center hd l) (surface hd).P = d.Xx (l,0) := by
  change vec (center hd l) (shear hd) = _
  rw [vec_shear,lam,map_mul,map_neg,eval_t]
  change d.Xx (l,0) - (-(0 : ℝ)*_) • _ = _
  rw [neg_zero,zero_mul,zero_smul,sub_zero]

theorem axis_s (l : ℝ) : eval (center hd l) (surface hd).s = d.data.s l := by
  rw [Surface.s,map_mul,axis_n,eval_dot,axis_B,axis_P,real_inner_comm,real_inner_smul_right]
  change (Frenet.curvature d.axis l ^ 2)⁻¹ * _ = inner ℝ _ _ / Frenet.curvature d.axis l
  have hk := (hd.curvature_pos l).ne'
  field_simp

theorem axis_r (l : ℝ) : eval (center hd l) (surface hd).r =
    d.data.s l ^ 2 + (d.data.K l)⁻¹ ^ 2 := by
  rw [Surface.r,map_add,map_pow,map_pow,axis_s,axis_n]

theorem eval_T_base {a : Fn d} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f d.base)
    (he : ∀ z : d.domain, eval z a = f z.val.2) (l : ℝ) :
    eval (center hd l) (T d a) = BoozerDisk.jet f 0 1 := by
  have ha : a = baseFn d f := ext fun z => (he z).trans (eval_base hf z).symm
  rw [ha,eval_delta_base hf]
  have h := RankDisk.jet_dv (base_open d) (times_zero hd.radius_pos) hf 0 0
  rw [RankDisk.jet_zero_zero] at h
  norm_num at h
  exact h

theorem axis_c (rows : d.HasRows) (l : ℝ) : eval (center hd l) (T d (b d)) = 0 := by
  have hb : ContDiffOn ℝ ∞ d.Hx d.base :=
    (hd.H_smooth.fderiv_of_isOpen (base_open d) (by simp)).clm_apply contDiffOn_const
  rw [eval_T_base hd hb (eval_b hd)]
  have h := RankDisk.jet_du (base_open d) (times_zero hd.radius_pos) hd.H_smooth 0 1
  rw [rows.diagonal,mul_zero] at h
  exact h

theorem axis_d (hL : d.data.c.InL) (l : ℝ) : eval (center hd l) (T d (u d)) = 0 := by
  have hu : ContDiffOn ℝ ∞ d.Hy d.base :=
    (hd.H_smooth.fderiv_of_isOpen (base_open d) (by simp)).clm_apply contDiffOn_const
  rw [eval_T_base hd hu (eval_u hd)]
  have h := RankDisk.jet_dv (base_open d) (times_zero hd.radius_pos) hd.H_smooth 0 1
  norm_num at h
  exact h.trans hL.2.1

theorem axis_size (rows : d.HasRows) (hL : d.data.c.InL) (l : ℝ) :
    eval (center hd l) ((surface hd).size (H d)) = 0 := by
  change eval (center hd l) (sizeSq (H d) (b d) (u d) (T d (b d)) (T d (u d))) = 0
  simp only [sizeSq,map_pow,map_add,eval_H hd,eval_b hd,eval_u hd,axis_c hd rows,axis_d hd hL]
  change d.H 0 ^ 2 + d.Hx 0 ^ 2 + d.Hy 0 ^ 2 + _ + _ = 0
  rw [hd.H_zero,RankDisk.Hx_center hd,RankDisk.Hy_center hd]
  norm_num

end

end QS.SliceDrift.Chart
