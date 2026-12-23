module

public import QS.Lib.RankGaugeMap
import QS.Proofs.PrimitiveRankHessian
import QS.Proofs.AxialStrengthAxis
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The central curve has the prescribed image, one turn per period and
positive curvature in both orientations. -/

public section

namespace QS.RankDisk.Gauge.Shift

open Set RankOne PrimitiveRank
open scoped ContDiff

variable {i : Input} {R : Product i} {D : Plan R} {C : Shift D} {r : ℝ}

theorem point_axis (C : Shift D) (l : ℝ) :
    C.point (l,0) = i.Φ (C.phase (l,0)) R.x := by
  unfold point coord
  rw [D.zero,R.axis]

theorem axis_mem (C : Shift D) (l : ℝ) : C.point (l,0) ∈ i.Γ := by
  rw [point_axis]
  exact orbit_mem_core i.core R.core _

theorem core (C : Shift D) (r : ℝ) :
    range (C.disk r).axis = spatial D.units i.ε '' i.Γ := by
  ext x
  constructor
  · rintro ⟨l,rfl⟩
    exact ⟨_,C.axis_mem l,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    rw [← i.core.orbit _ R.core] at hy
    obtain ⟨v,rfl⟩ := hy
    let l := D.g * (v + C.f 0)
    refine ⟨l,?_⟩
    have he : C.phase (l,0) = v := by simp [phase,l,mul_div_cancel_left₀ _ D.gp.ne']
    change spatial D.units i.ε (C.point (l,0)) = _
    rw [point_axis,he]

namespace Local

variable (h : C.Local r)
include h

theorem axis_point_deriv (l : ℝ) :
    HasDerivAt (fun t => C.point (t,0)) (D.d⁻¹ • fieldTangent i.B (C.point (l,0))) l := by
  have hv := h.valid 0 h.zero
  have hd := ((Valid.point_smooth (u := (l,0)) hv).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt l
      ((hasDerivAt_id l).prodMk (hasDerivAt_const l (0:Plane)))
  have he : fderiv ℝ C.point (l,0) (1,0) = D.d⁻¹ • fieldTangent i.B (C.point (l,0)) := by
    rw [Valid.point_time (u := (l,0)) hv,i.core.generator _ (C.axis_mem l),
      fieldTangent,i.axial_norm (C.axis_mem l),← i.b2,Plan.g,smul_smul,smul_smul]
    congr 1
    field_simp [D.pos.ne',i.bp.ne',i.ap.ne']
  rw [← he]
  exact hd

theorem axis_deriv (l : ℝ) :
    HasDerivAt (C.disk r).axis (i.ε • fieldTangent i.B (C.point (l,0))) l := by
  have hh := ((h.axis_point_deriv l).const_smul D.d).const_smul i.ε
  rw [smul_inv_smul₀ D.pos.ne'] at hh
  exact hh

theorem smooth_axis : ContDiff ℝ ∞ (C.disk r).axis := by
  rw [contDiff_iff_contDiffAt]
  intro l
  exact (Valid.position_smooth (u := (l,0)) (h.valid _ h.zero)).comp l
    (contDiffAt_id.prodMk contDiffAt_const)

theorem unit_speed (l : ℝ) : ‖deriv (C.disk r).axis l‖ = 1 := by
  rw [(h.axis_deriv l).deriv,norm_smul,Real.norm_eq_abs,i.abs_sign,one_mul,fieldTangent,
    norm_smul,Real.norm_eq_abs,i.axial_norm (C.axis_mem l),abs_of_pos (inv_pos.mpr i.bp),
    inv_mul_cancel₀ i.bp.ne']

theorem curvature (l : ℝ) : 0 < Frenet.curvature (C.disk r).axis l := by
  have hm := core_subset i.fill (C.axis_mem l)
  have hb := (i.eqm.field_smooth.contDiffAt (i.eqm.isOpen.mem_nhds hm)).differentiableAt (by simp)
  have ht := Axial.differentiableAt_fieldTangent hb (i.eqm.nonzero _ hm)
  have hd := (ht.hasFDerivAt.comp_hasDerivAt l (h.axis_point_deriv l)).const_smul i.ε
  have he : deriv (C.disk r).axis = fun t => i.ε • fieldTangent i.B (C.point (t,0)) :=
    funext fun t => (h.axis_deriv t).deriv
  have h2 : HasDerivAt (deriv (C.disk r).axis)
      (i.ε • D.d⁻¹ • fieldCurvature i.B (C.point (l,0))) l := by
    rw [he]
    rw [map_smul] at hd
    exact hd
  rw [Frenet.curvature,h2.deriv,norm_smul,norm_smul]
  exact mul_pos (norm_pos_iff.mpr i.ep) (mul_pos (norm_pos_iff.mpr (inv_ne_zero D.pos.ne'))
    (i.core.curvature_pos _ (C.axis_mem l)))

theorem closed : IsClosedCurve (C.disk r).axis (C.disk r).period where
  period_pos := mul_pos (mul_pos (by norm_num) Real.pi_pos) D.gp
  periodic l := by
    exact (h.fibers (u := (l+(C.disk r).period,0)) (v := (l,0))
      ⟨trivial,h.zero⟩ ⟨trivial,h.zero⟩).2 ⟨rfl,1,by simp [Disk.period,disk]⟩
  contDiff := h.smooth_axis.of_le (by simp)
  injOn l hl v hv he := by
    obtain ⟨_,k,hk⟩ := (h.fibers (u := (l,0)) (v := (v,0))
      ⟨trivial,h.zero⟩ ⟨trivial,h.zero⟩).1 he
    let L := (C.disk r).period
    change l-v = k*L at hk
    have hp : 0 < L := mul_pos (mul_pos (by norm_num) Real.pi_pos) D.gp
    have ha : -L < (k:ℝ)*L := by rw [← hk]; linarith [hl.1,hv.2]
    have hb : (k:ℝ)*L < L := by rw [← hk]; linarith [hl.2,hv.1]
    have hu : (k:ℝ) < 1 := by nlinarith
    have hd : (-1:ℝ) < k := by nlinarith
    have hu' : k < 1 := by exact_mod_cast hu
    have hd' : -1 < k := by exact_mod_cast hd
    rw [show k = 0 by omega,Int.cast_zero,zero_mul] at hk
    exact sub_eq_zero.mp hk
  deriv_ne_zero l := norm_pos_iff.mp (by rw [h.unit_speed]; norm_num)

end Local
end QS.RankDisk.Gauge.Shift
