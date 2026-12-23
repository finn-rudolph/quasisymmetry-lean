module

public import QS.Proofs.SliceDriftBase
public import QS.Proofs.SliceDriftVector
import QS.Lib.RankDiskFrameAxis
import QS.Lib.Vector3
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Embedding and velocity in the ring of periodic chart functions. -/

@[expose] public section

namespace QS.SliceDrift.Chart

open Filter Topology Set RankOne Matrix
open scoped ContDiff

noncomputable section

variable {d : Disk} {U : Set E3} {B : E3 → E3} {p : E3 → ℝ}

def vec (l : d.domain) (Z : Vec (Fn d)) : E3 :=
  WithLp.toLp 2 (fun i => eval l (Z i))

theorem eval_dot (l : d.domain) (Y Z : Vec (Fn d)) :
    eval l (Y ⬝ᵥ Z) = inner ℝ (vec l Y) (vec l Z) := by
  rw [vec3_dotProduct,inner_eq_sum3]
  simp only [map_add,map_mul]
  rfl

theorem vec_cross (l : d.domain) (Y Z : Vec (Fn d)) :
    vec l (Y ⨯₃ Z) = cross (vec l Y) (vec l Z) :=
  congrArg (WithLp.toLp 2) (vm_cross (eval l).toRingHom Y Z)

theorem vec_sub (l : d.domain) (Y Z : Vec (Fn d)) :
    vec l (Y-Z) = vec l Y - vec l Z := by
  ext i
  exact map_sub (eval l) _ _

theorem vec_add (l : d.domain) (Y Z : Vec (Fn d)) :
    vec l (Y+Z) = vec l Y + vec l Z := by
  ext i
  exact map_add (eval l) _ _

theorem vec_smul (l : d.domain) (a : Fn d) (Z : Vec (Fn d)) :
    vec l (a • Z) = eval l a • vec l Z := by
  ext i
  exact map_mul (eval l) _ _

variable (hd : IsStrengthDisk U B p d)

include hd in
theorem shift_X (z : Space) (hz : z ∈ d.domain) : d.X (z + shift d) = d.X z := by
  apply (hd.fibers _ ((shift_mem d z).mpr hz) _ hz).mpr
  exact ⟨by simp [shift,show ((0 : ℝ),(0 : ℝ)) = (0 : ℝ × ℝ) from rfl],
    1,by simp [shift]⟩

def embedding : Vec (Fn d) := fun i =>
  lift d (fun z => d.X z i) ((contDiffOn_piLp 2).mp hd.smooth i)
    (fun z hz => congrFun (congrArg WithLp.ofLp (shift_X hd z hz)) i)

def tangent : Vec (Fn d) := vd (D d) (embedding hd)
def transverse : Vec (Fn d) := vd (T d) (embedding hd)
def radial : Vec (Fn d) := vd (F d) (embedding hd)
def shear : Vec (Fn d) := radial hd - lam d • tangent hd
def velocity : Vec (Fn d) :=
  g d • tangent hd - u d • shear hd + b d • transverse hd

theorem vec_delta (l : d.domain) (v : Space) :
    vec l (vd (delta d v) (embedding hd)) = fderiv ℝ d.X l v := by
  ext i
  change eval l (delta d v (embedding hd i)) = _
  rw [eval_delta_of (f := fun z => d.X z i) (fun _ => rfl)]
  exact fderiv_component (RankDisk.hasFDerivAt_X hd l.property).differentiableAt i v

theorem vec_tangent (l : d.domain) : vec l (tangent hd) = d.Xl l := vec_delta hd l _
theorem vec_transverse (l : d.domain) : vec l (transverse hd) = d.Xy l := vec_delta hd l _
theorem vec_radial (l : d.domain) : vec l (radial hd) = d.Xx l := vec_delta hd l _
theorem vec_shear (l : d.domain) :
    vec l (shear hd) = d.Xx l - eval l (lam d) • d.Xl l := by
  rw [shear,vec_sub,vec_smul,vec_tangent,vec_radial]

theorem TV : vd (T d) (tangent hd) = vd (D d) (transverse hd) :=
  vd_commute _ _ _ (commute _ _)

theorem XV : vd (X d) (tangent hd) = vd (D d) (shear hd) := by
  rw [shear,vd_sub,vd_smul,Dlam,zero_smul,zero_add]
  have he : vd (X d) (tangent hd) =
      vd (F d) (tangent hd) - lam d • vd (D d) (tangent hd) := rfl
  rw [he]
  exact congrArg (fun v => v - lam d • vd (D d) (tangent hd))
    (vd_commute _ _ _ (commute _ _))

theorem XB : vd (X d) (transverse hd) = vd (T d) (shear hd) + T d (lam d) • tangent hd := by
  have he : vd (X d) (transverse hd) =
      vd (F d) (transverse hd) - lam d • vd (D d) (transverse hd) := rfl
  have hf : vd (F d) (transverse hd) = vd (T d) (radial hd) :=
    vd_commute _ _ _ (commute _ _)
  rw [he,hf,shear,vd_sub,vd_smul,TV]
  abel

theorem velocity_eq : velocity hd =
    q d • tangent hd - u d • radial hd + b d • transverse hd := by
  funext i
  simp only [velocity,g,shear,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem field_eq (l : d.domain) : B (d.X l) = (1 + l.val.2.1)^2 • vec l (velocity hd) := by
  rw [hd.velocity _ l.property,velocity_eq,vec_add,vec_sub,vec_smul,vec_smul,vec_smul,
    vec_tangent,vec_radial,vec_transverse,q,eval_base hd.speed_smooth,eval_b hd,eval_u hd,
    Disk.Y,RankDisk.clm_triple,neg_smul,← sub_eq_add_neg]
  rfl

theorem norm : (1+x d)^2 * (velocity hd ⬝ᵥ velocity hd) = 1 := by
  apply ext
  intro l
  rw [map_mul,map_pow,map_add,map_one,eval_dot,eval_x,real_inner_self_eq_norm_sq]
  have h := hd.strength _ l.property
  have hpos := hd.strength_pos _ l.property.2
  rw [field_eq hd,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at h
  have he : (1+l.val.2.1) * ‖vec l (velocity hd)‖ = 1 := by
    apply mul_left_cancel₀ hpos.ne'
    linear_combination h
  rw [← mul_pow,he,one_pow]

theorem area : (1+x d)^2 * (shear hd ⬝ᵥ (transverse hd ⨯₃ tangent hd)) = 1 := by
  apply ext
  intro l
  rw [shear,sub_dotProduct,smul_dotProduct,dot_cross_self,smul_zero,sub_zero,
    map_mul,map_pow,map_add,map_one,eval_dot,eval_x,vec_cross,vec_transverse,vec_tangent,
    vec_radial]
  exact hd.area _ l.property

def rho : Fn d := lift d d.ρ hd.multiplier_smooth (by
  intro z hz
  rw [show z + shift d = (z.1+d.period,z.2) by ext <;> simp [shift]]
  exact hd.multiplier_periodic z.2 hz.2 z.1)

theorem covP : (1+x d)^2 * (velocity hd ⬝ᵥ shear hd) =
    lam d * (1-prof d d.a) + rho hd*b d := by
  apply ext
  intro l
  rw [map_mul,map_pow,map_add,map_one,eval_dot,eval_x,← real_inner_smul_left,← field_eq hd,
    vec_shear,inner_sub_right,real_inner_smul_right,hd.covariant_x _ l.property,
    hd.covariant_l _ l.property]
  simp only [map_mul,map_add,map_sub,map_one,eval_prof hd hd.pairing_smooth,eval_b hd,
    lam,Λ,map_neg,eval_t,eval_base hd.lambda_smooth,rho,eval_lift]
  ring

theorem covB : (1+x d)^2 * (velocity hd ⬝ᵥ transverse hd) =
    x d*Λ d + rho hd*u d := by
  apply ext
  intro l
  rw [map_mul,map_pow,map_add,map_one,eval_dot,eval_x,← real_inner_smul_left,← field_eq hd,
    vec_transverse,hd.covariant_y _ l.property]
  simp only [map_mul,map_add,eval_x,Λ,eval_base hd.lambda_smooth,rho,eval_lift,eval_u hd]

end

end QS.SliceDrift.Chart
