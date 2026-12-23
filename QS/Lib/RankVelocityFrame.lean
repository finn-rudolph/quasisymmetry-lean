module

public import QS.Lib.RankVelocityJet
public import QS.Lib.RankDiskReconstructSource
import QS.Lib.RankDiskFrenet
import QS.Lib.RankDiskFrame
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The physical velocity in the moving frame of the rank-one disk.

Work in the variables `(l,x,z)`, with `y = z - s(l)x`. A straight line with the
moving velocity maps to a curve with the original velocity `(q,-H_y,H_x)`
at time zero. Differentiate the three projections of the displacement along
this line using the Frenet equations. -/

@[expose] public section

namespace QS.RankDisk

open QS.RankOne Longitudinal
open scoped ContDiff

noncomputable section

/-- `B/F = dX(Y)` in the moving variables `(l, x, z)`. -/
def movingField (d : RankOne.Disk) (x : ℝ × ℝ × ℝ) : E3 :=
  fderiv ℝ d.X (x.1, d.unshear x) (d.Y (d.unshear x))

/-- The component of `B/F` along `N/k`. -/
def fieldN (d : RankOne.Disk) (x : ℝ × ℝ × ℝ) : ℝ :=
  Frenet.curvature d.axis x.1 * inner ℝ (movingField d x) (Frenet.normal d.axis x.1)

/-- The component of `B/F` along `kL`. -/
def fieldL (d : RankOne.Disk) (x : ℝ × ℝ × ℝ) : ℝ :=
  inner ℝ (movingField d x) (Frenet.binormal d.axis x.1) / Frenet.curvature d.axis x.1

/-- The component of `B/F` along `T`. -/
def fieldT (d : RankOne.Disk) (x : ℝ × ℝ × ℝ) : ℝ :=
  inner ℝ (movingField d x) (deriv d.axis x.1)

namespace Velocity

variable {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : RankOne.Disk}

/-! Joint smoothness in the sheared chart. -/

theorem unshear_smooth (hd : IsStrengthDisk V B p d) : ContDiff ℝ ∞ d.unshear := by
  unfold Disk.unshear
  have hs := tilt_contDiff hd
  fun_prop

theorem tube_open (hd : IsStrengthDisk V B p d) : IsOpen (tube (shearBase d)) :=
  (base_isOpen d).preimage (unshear_smooth hd).continuous

theorem displacement_smooth (hd : IsStrengthDisk V B p d) :
    ContDiffOn ℝ ∞ d.displacement (tube (shearBase d)) := by
  have hc : ContDiff ℝ ∞ (fun x => (x.1, d.unshear x)) := contDiff_fst.prodMk (unshear_smooth hd)
  have hx : ContDiffOn ℝ ∞ (fun x => d.X (x.1, d.unshear x)) (tube (shearBase d)) :=
    hd.smooth.comp hc.contDiffOn fun _ h => ⟨trivial, h⟩
  exact hx.sub (hd.smooth_axis.comp contDiff_fst).contDiffOn

theorem normal_smooth (hd : IsStrengthDisk V B p d) :
    ContDiffOn ℝ ∞ d.normal (tube (shearBase d)) := by
  have hk := curvature_contDiff hd.smooth_axis hd.curvature_pos
  have hn := normal_contDiff hd.smooth_axis hd.curvature_pos
  exact (hk.comp contDiff_fst).contDiffOn.mul
    ((displacement_smooth hd).inner ℝ (hn.comp contDiff_fst).contDiffOn)

theorem binormal_smooth (hd : IsStrengthDisk V B p d) :
    ContDiffOn ℝ ∞ d.binormal (tube (shearBase d)) := by
  have hk := curvature_contDiff hd.smooth_axis hd.curvature_pos
  have hb := binormal_contDiff hd.smooth_axis hd.curvature_pos
  exact ((displacement_smooth hd).inner ℝ (hb.comp contDiff_fst).contDiffOn).div
    (hk.comp contDiff_fst).contDiffOn fun x _ => (hd.curvature_pos x.1).ne'

theorem tangent_smooth (hd : IsStrengthDisk V B p d) :
    ContDiffOn ℝ ∞ d.tangent (tube (shearBase d)) := by
  have ht : ContDiff ℝ ∞ (deriv d.axis) := hd.smooth_axis.iterate_deriv 1
  exact (displacement_smooth hd).inner ℝ (ht.comp contDiff_fst).contDiffOn

/-- The derivative on scalar functions in the moving coordinates. The longitude
derivative holds `x,z` fixed. The transverse `x` derivative holds `l,z` fixed. -/
def transport (d : RankOne.Disk) (F : ℝ × ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  d.q (d.unshear x) * dir (1, 0) F x -
    partialAlong (0, 1) (d.H ∘ d.unshear) x * partialAlong (1, 0) F x +
    (partialAlong (1, 0) (d.H ∘ d.unshear) x +
      d.q (d.unshear x) * deriv d.tilt x.1 * x.2.1) * partialAlong (0, 1) F x

private def direction (d : RankOne.Disk) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (d.q (d.unshear x), -partialAlong (0, 1) (d.H ∘ d.unshear) x,
    partialAlong (1, 0) (d.H ∘ d.unshear) x + d.q (d.unshear x) * deriv d.tilt x.1 * x.2.1)

private def path (d : RankOne.Disk) (x : ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  x + t • direction d x

private theorem path_zero (x : ℝ × ℝ × ℝ) : path d x 0 = x := by simp [path]

private theorem line_deriv (a b : ℝ) : HasDerivAt (fun t => a + t * b) b (0 : ℝ) := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a

private theorem path_deriv (x : ℝ × ℝ × ℝ) :
    HasDerivAt (path d x) (direction d x) 0 :=
  (line_deriv x.1 _).prodMk ((line_deriv x.2.1 _).prodMk (line_deriv x.2.2 _))

private theorem transport_deriv (hd : IsStrengthDisk V B p d)
    {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (tube (shearBase d)))
    {x : ℝ × ℝ × ℝ} (hx : x ∈ tube (shearBase d)) :
    HasDerivAt (F ∘ path d x) (transport d F x) 0 := by
  have hf := (hF.contDiffAt ((tube_open hd).mem_nhds hx)).differentiableAt (by simp)
  have he : direction d x = d.q (d.unshear x) • ((1, 0) : ℝ × ℝ × ℝ) -
      partialAlong (0, 1) (d.H ∘ d.unshear) x • ((0, 1, 0) : ℝ × ℝ × ℝ) +
      (partialAlong (1, 0) (d.H ∘ d.unshear) x + d.q (d.unshear x) * deriv d.tilt x.1 * x.2.1) •
        ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    ext <;> simp [direction]
  have he' : transport d F x = fderiv ℝ F x (direction d x) := by
    obtain ⟨l, z⟩ := x
    rw [he, map_add, map_sub, map_smul, map_smul, map_smul, transport,
      slice_partial hf, slice_partial hf]
    rfl
  rw [he']
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (path_deriv x) (path_zero x).symm

/-- The derivative of the inverse shear cancels the extra `q s' x` term.
The two remaining tilt terms cancel by the chain rule for the sheared potential. -/
private theorem unshear_deriv (hd : IsStrengthDisk V B p d)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ tube (shearBase d)) :
    HasDerivAt (fun t => ((path d x t).1, d.unshear (path d x t))) (d.Y (d.unshear x)) 0 := by
  have hl : HasDerivAt (fun t => (path d x t).1) (d.q (d.unshear x)) 0 :=
    line_deriv x.1 _
  have hu : HasDerivAt (fun t => (path d x t).2.1) (direction d x).2.1 0 :=
    line_deriv x.2.1 _
  have hv : HasDerivAt (fun t => (path d x t).2.2) (direction d x).2.2 0 :=
    line_deriv x.2.2 _
  have hs := ((tilt_contDiff hd).differentiable (by simp) x.1).hasDerivAt
  have ht := hs.comp_of_eq 0 hl (by rw [path_zero])
  have hx₁ : partialAlong (1, 0) (d.H ∘ d.unshear) x =
      d.Hx (d.unshear x) - d.tilt x.1 * d.Hy (d.unshear x) :=
    fderiv_shear_x (d.tilt x.1) (base_isOpen d) hd.H_smooth hx
  have hx₂ : partialAlong (0, 1) (d.H ∘ d.unshear) x = d.Hy (d.unshear x) :=
    fderiv_shear_z (d.tilt x.1) (base_isOpen d) hd.H_smooth hx
  have hy : HasDerivAt (fun t => (d.unshear (path d x t)).2) (d.Hx (d.unshear x)) 0 := by
    have h := hv.sub (ht.mul hu)
    have he : (direction d x).2.2 -
        (deriv d.tilt x.1 * d.q (d.unshear x) * (path d x 0).2.1 +
          d.tilt (path d x 0).1 * (direction d x).2.1) = d.Hx (d.unshear x) := by
      simp only [direction, hx₁, hx₂, path_zero]
      ring
    rw [← he]
    exact h
  have hu' : (direction d x).2.1 = -d.Hy (d.unshear x) := congrArg Neg.neg hx₂
  rw [hu'] at hu
  exact hl.prodMk (hu.prodMk hy)

private theorem axial_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {g' : E} {x : ℝ × ℝ × ℝ} (hg : HasDerivAt g g' x.1) :
    HasDerivAt (fun t => g (path d x t).1) (d.q (d.unshear x) • g') 0 :=
  hg.scomp_of_eq 0 (h := fun t => (path d x t).1) (line_deriv x.1 _) (by rw [path_zero])

private theorem displacement_deriv (hd : IsStrengthDisk V B p d)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ tube (shearBase d)) :
    HasDerivAt (d.displacement ∘ path d x)
      (movingField d x - d.q (d.unshear x) • deriv d.axis x.1) 0 := by
  have hX := (hd.smooth.contDiffAt ((domain_isOpen d).mem_nhds
    (show (x.1, d.unshear x) ∈ d.domain from ⟨trivial, hx⟩))).differentiableAt (by simp)
  have hγ := (hd.smooth_axis.differentiable (by simp) x.1).hasDerivAt
  exact (hX.hasFDerivAt.comp_hasDerivAt_of_eq 0 (unshear_deriv hd hx)
    (by rw [path_zero])).sub (axial_deriv hγ)

private theorem k_deriv (hd : IsStrengthDisk V B p d) (x : ℝ × ℝ × ℝ) :
    HasDerivAt (fun t => Frenet.curvature d.axis (path d x t).1)
      (d.q (d.unshear x) * deriv (Frenet.curvature d.axis) x.1) 0 :=
  axial_deriv (((curvature_contDiff hd.smooth_axis hd.curvature_pos).differentiable
    (by simp) x.1).hasDerivAt)

theorem fieldN_eq (hd : IsStrengthDisk V B p d) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ tube (shearBase d)) :
    fieldN d x = transport d d.normal x + d.q (d.unshear x) *
      (-d.data.L₀ x.1 * d.normal x - d.data.K x.1 * d.data.τ x.1 * d.binormal x +
        d.data.K x.1 * d.tangent x) := by
  have hn := Frame.hasDerivAt_normal hd.smooth_axis hd.unit_speed hd.curvature_pos x.1
  have h := (transport_deriv hd (normal_smooth hd) hx).unique
    ((k_deriv hd x).mul ((displacement_deriv hd hx).inner ℝ (axial_deriv hn)))
  rw [h]
  simp only [Function.comp_apply, path_zero, inner_smul_right, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, inner_add_right, Frame.inner_tangent_normal hd.smooth_axis hd.unit_speed
    hd.curvature_pos, fieldN, Data.L₀, Data.K, Disk.data, Disk.normal, Disk.binormal, Disk.tangent]
  have hk := (hd.curvature_pos x.1).ne'
  field_simp
  ring

theorem fieldL_eq (hd : IsStrengthDisk V B p d) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ tube (shearBase d)) :
    fieldL d x = transport d d.binormal x + d.q (d.unshear x) *
      (d.data.L₀ x.1 * d.binormal x + d.data.τ x.1 / d.data.K x.1 * d.normal x) := by
  have hb := Frame.hasDerivAt_binormal hd.smooth_axis hd.unit_speed hd.curvature_pos x.1
  have hk := (hd.curvature_pos x.1).ne'
  have h := (transport_deriv hd (binormal_smooth hd) hx).unique
    (((displacement_deriv hd hx).inner ℝ (axial_deriv hb)).div (k_deriv hd x)
      (by rw [path_zero]; exact hk))
  rw [h]
  simp only [Function.comp_apply, path_zero, inner_smul_right, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, Frame.inner_tangent_binormal, fieldL, Data.L₀, Data.K, Disk.data,
    Disk.normal, Disk.binormal]
  field_simp
  ring

theorem fieldT_eq (hd : IsStrengthDisk V B p d) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ tube (shearBase d)) :
    fieldT d x = transport d d.tangent x + d.q (d.unshear x) * (1 - d.normal x) := by
  have ht := Frame.hasDerivAt_tangent hd.smooth_axis hd.curvature_pos x.1
  have h := (transport_deriv hd (tangent_smooth hd) hx).unique
    ((displacement_deriv hd hx).inner ℝ (axial_deriv ht))
  rw [h]
  simp only [Function.comp_apply, path_zero, inner_smul_right, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hd.unit_speed, fieldT, Disk.normal]
  ring

end Velocity

end

end QS.RankDisk
