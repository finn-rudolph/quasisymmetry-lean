module

public import QS.Lib.RankGaugeChart
public import QS.Lib.RankGaugeScale
import QS.Proofs.PrimitiveRankProjection
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! The position map on the whole longitude line, before and after scaling. -/

@[expose] public section

namespace QS.RankDisk.Gauge.Shift

open Set Filter Topology PrimitiveRank RankOne
open scoped ContDiff

noncomputable section

variable {i : Input} {R : Product i} {D : Plan R} {C : Shift D} {r : ℝ} {u : Cover}

theorem original_point (C : Shift D) (u : Cover) :
    original D.units i.ε (C.position u) = C.point u := i.original D.pos _

theorem field_point (C : Shift D) (u : Cover) :
    field D.units i.ε i.B (C.position u) = (i.ε / i.b) • i.B (C.point u) := i.field D.pos _

theorem Valid.inU (h : C.Valid u.2) : C.point u ∈ i.U := R.mem h.mem _

theorem Valid.coord_mem (h : C.Valid u.2) : C.coord u ∈ solidCover := h.mem

theorem Valid.coord_smooth (h : C.Valid u.2) : ContDiffAt ℝ ∞ C.coord u :=
  ((contDiffAt_fst.div_const D.g).sub (h.hf.comp u contDiffAt_snd)).prodMk
    (h.hT.comp u contDiffAt_snd)

theorem Valid.point_smooth (h : C.Valid u.2) : ContDiffAt ℝ ∞ C.point u :=
  (R.ws h.mem (C.phase u)).comp u h.coord_smooth

theorem Valid.position_smooth (h : C.Valid u.2) : ContDiffAt ℝ ∞ C.position u :=
  (h.point_smooth.const_smul D.d).const_smul i.ε

theorem Valid.rho_smooth (h : C.Valid u.2) : ContDiffAt ℝ ∞ C.rho u :=
  contDiffAt_const.mul ((i.potential_smooth h.inU).comp u h.point_smooth)

theorem Valid.coord_deriv (h : C.Valid u.2) (v : Cover) :
    fderiv ℝ C.coord u v =
      (v.1 / D.g - fderiv ℝ C.f u.2 v.2, fderiv ℝ D.T u.2 v.2) := by
  have hl := hasFDerivAt_fst (𝕜 := ℝ) (p := u)
  have hz := hasFDerivAt_snd (𝕜 := ℝ) (p := u)
  have he : HasFDerivAt C.coord _ u := ((divide_const hl D.g).sub
    ((h.hf.differentiableAt (by simp)).hasFDerivAt.comp u hz)).prodMk
    ((h.hT.differentiableAt (by simp)).hasFDerivAt.comp u hz)
  rw [he.fderiv]
  simp [div_eq_inv_mul]

theorem Valid.coord_bij (h : C.Valid u.2) :
    Function.Bijective (fderiv ℝ C.coord u) := by
  constructor
  · intro v w he
    rw [h.coord_deriv,h.coord_deriv] at he
    have hz : v.2 = w.2 := h.bijective.1 (congrArg Prod.snd he)
    have hh := congrArg Prod.fst he
    simp only [hz, sub_left_inj] at hh
    exact Prod.ext ((div_left_inj₀ D.gp.ne').mp hh) hz
  · intro v
    obtain ⟨w,hw⟩ := h.bijective.2 v.2
    refine ⟨(D.g*(v.1 + fderiv ℝ C.f u.2 w),w),?_⟩
    rw [h.coord_deriv]
    simp [hw, mul_div_cancel_left₀ _ D.gp.ne']

theorem Valid.point_bij (h : C.Valid u.2) :
    Function.Bijective (fderiv ℝ C.point u) := by
  have he : C.point = R.W ∘ C.coord := rfl
  rw [he,fderiv_comp u (product_differentiableAt R.prod h.coord_mem)
    (h.coord_smooth.differentiableAt (by simp))]
  exact (R.prod.bijective_deriv _ h.coord_mem).comp h.coord_bij

theorem Valid.point_deriv (h : C.Valid u.2) (v : Cover) :
    fderiv ℝ C.point u v = fderiv ℝ R.W (C.coord u)
      (v.1 / D.g - fderiv ℝ C.f u.2 v.2, fderiv ℝ D.T u.2 v.2) := by
  rw [show C.point = R.W ∘ C.coord from rfl,fderiv_comp u
    (product_differentiableAt R.prod h.coord_mem) (h.coord_smooth.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,h.coord_deriv]

theorem Valid.position_deriv (h : C.Valid u.2) (v : Cover) :
    fderiv ℝ C.position u v = (i.ε * D.d) • fderiv ℝ C.point u v := by
  have he : HasFDerivAt C.position _ u :=
    (((h.point_smooth.differentiableAt (by simp)).hasFDerivAt.const_smul D.d).const_smul i.ε)
  rw [he.fderiv,smul_apply,smul_apply,smul_smul]

theorem Valid.point_time (h : C.Valid u.2) :
    fderiv ℝ C.point u (1,0) = D.g⁻¹ • i.K (C.point u) := by
  rw [h.point_deriv,map_zero,map_zero,sub_zero,one_div]
  have ht : ((D.g⁻¹,0) : Cover) = D.g⁻¹ • ((1,0) : Cover) := by simp
  rw [ht,map_smul]
  exact congrArg (D.g⁻¹ • ·) (product_fderiv_time R.prod i.act h.mem (C.phase u))

theorem Valid.point_disk (h : C.Valid u.2) (v : Plane) :
    fderiv ℝ C.point u (0,v) =
      -(fderiv ℝ C.f u.2 v) • i.K (C.point u) +
      fderiv ℝ R.W (C.coord u) (0,fderiv ℝ D.T u.2 v) := by
  rw [h.point_deriv,zero_div,zero_sub]
  have he (a : ℝ) (b : Plane) : ((a,b) : Cover) = a • ((1,0) : Cover) + (0,b) := by simp
  rw [he,map_add,map_smul]
  have ht : fderiv ℝ R.W (C.coord u) (1,0) = i.K (C.point u) :=
    product_fderiv_time R.prod i.act h.mem _
  rw [ht]

theorem Valid.generator (h : C.Valid u.2) :
    D.g • fderiv ℝ C.position u (1,0) = spatial D.units i.ε (i.K (C.point u)) := by
  rw [h.position_deriv,h.point_time,smul_comm D.g (i.ε * D.d),smul_inv_smul₀ D.gp.ne']
  simp [spatial,Plan.units,DiskScale.dilate,smul_smul]

theorem Valid.strength_eq (h : C.Valid u.2) :
    ‖i.B (C.point u)‖ = i.b * (1 + u.2.1) := by
  exact (R.norm_eq h.mem (C.phase u)).trans (by rw [h.strength])

theorem Valid.norm_field (h : C.Valid u.2) :
    ‖field D.units i.ε i.B (C.position u)‖ = 1 + u.2.1 := by
  rw [field_point,norm_smul,h.strength_eq,Real.norm_eq_abs,abs_div,i.abs_sign,abs_of_pos i.bp]
  field_simp [i.bp.ne']

theorem Valid.strength_pos (h : C.Valid u.2) : 0 < 1 + u.2.1 := by
  have hh := norm_pos_iff.mpr (i.eqm.nonzero _ h.inU)
  rw [h.strength_eq] at hh
  exact pos_of_mul_pos_right hh i.bp.le

theorem Valid.action (h : C.Valid u.2) (v : ℝ) :
    C.point (u.1 + D.g*v,u.2) = i.Φ v (C.point u) := by
  have hp : C.phase (u.1 + D.g*v,u.2) = C.phase u + v := by
    simp only [phase, add_div,mul_div_cancel_left₀ _ D.gp.ne']
    ring
  unfold point coord
  rw [hp]
  exact R.prod.equivariant _ h.mem _ v

theorem Local.fibers (h : C.Local r) {u v : Cover}
    (hu : u ∈ (C.disk r).domain) (hv : v ∈ (C.disk r).domain) :
    C.position u = C.position v ↔
    u.2 = v.2 ∧ ∃ k : ℤ, u.1 - v.1 = (k:ℝ) * (2 * Real.pi * D.g) := by
  have hinj : Function.Injective (spatial D.units i.ε) :=
    (smul_right_injective _ i.ep).comp (smul_right_injective _ D.pos.ne')
  unfold position point
  rw [hinj.eq_iff,R.prod.fibers _ (h.valid u.2 hu.2).coord_mem _ (h.valid v.2 hv.2).coord_mem]
  change (D.T u.2 = D.T v.2 ∧ SameAngle (C.phase u) (C.phase v)) ↔ _
  rw [h.inj.eq_iff hu.2 hv.2]
  refine and_congr_right fun he => ?_
  unfold SameAngle phase
  rw [he,sub_sub_sub_cancel_right,← sub_div]
  apply exists_congr
  intro k
  rw [div_eq_iff D.gp.ne',mul_assoc]

end
end QS.RankDisk.Gauge.Shift
