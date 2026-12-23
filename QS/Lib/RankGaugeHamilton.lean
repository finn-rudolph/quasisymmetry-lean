module

public import QS.Lib.RankGaugeMap
import QS.Proofs.PrimitiveRankProjection
import QS.Proofs.PrimitiveRankHessian
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.LinearCombination

/-! Signed area, velocity and transport in the shifted coordinates. -/

public section

namespace QS.RankDisk.Gauge.Shift

open Set Filter Topology PrimitiveRank RankOne
open scoped ContDiff

variable {i : Input} {R : Product i} {D : Plan R} {C : Shift D} {u : Cover} {z : Plane}

theorem Valid.density (h : C.Valid z) :
    D.d^2 * i.ε * R.j (D.T z) * jac D.T z = i.A₀ * i.b := by
  have ha := h.area
  unfold Product.density at ha
  have h1 := i.ap.ne'
  have h2 := i.bp.ne'
  field_simp at ha
  linear_combination ha

theorem Valid.hamilton (h : C.Valid z) (w : Plane) :
    fderiv ℝ (diskPrimitive R.W i.Ψ) (D.T z) (fderiv ℝ D.T z w) =
      i.ε * (i.A₀ / D.d) * part w D.H z := by
  rw [← D.primitive_deriv h.mem h.hT]
  have hp : DifferentiableAt ℝ i.Ψ (R.sec (D.T z)) :=
    primitive_differentiableAt i.fill i.core (D.section_mem h.mem)
  have hs : DifferentiableAt ℝ R.sec (D.T z) :=
    ((R.ws h.mem 0).differentiableAt (by simp)).comp _ ((differentiableAt_const _).prodMk
      differentiableAt_id)
  rw [show diskPrimitive R.W i.Ψ = i.Ψ ∘ R.sec from rfl,
    fderiv_comp _ hp hs,ContinuousLinearMap.comp_apply,Plan.sectionMap,
    fderiv_comp _ hs (h.hT.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,Function.comp_apply]

theorem Valid.transverse (h : C.Valid z) :
    fderiv ℝ D.T z (D.transverse z) = (i.b / D.d) • R.Z (D.T z) := by
  have hh (w : Plane) : det (D.transverse z) w = -part w D.H z := by
    unfold Plan.transverse det part
    rw [lin (fderiv ℝ D.H z) w,smul_eq_mul,smul_eq_mul]
    ring
  have he (v : Plane) :
      det (fderiv ℝ D.T z (D.transverse z)) v = det ((i.b/D.d) • R.Z (D.T z)) v := by
    obtain ⟨w,rfl⟩ := h.bijective.2 v
    have hh' := R.ham.hamiltonian _ h.mem (fderiv ℝ D.T z w)
    rw [h.hamilton] at hh'
    have hd : R.j (D.T z) * jac D.T z = i.ε * i.A₀ * i.b / D.d^2 := by
      rw [eq_div_iff (pow_ne_zero 2 D.pos.ne')]
      linear_combination i.ε * h.density -
        (D.d^2 * R.j (D.T z) * jac D.T z) * i.e2
    have hdet (a : ℝ) (v w : Plane) : det (a • v) w = a * det v w := by
      simp [det]
      ring
    rw [det_map,hh,hdet]
    apply mul_left_cancel₀ (R.ham.nonzero _ h.mem)
    unfold jac at hd
    rw [← mul_assoc,hd,mul_left_comm (R.j _) (i.b / D.d)]
    unfold det
    rw [hh']
    ring
  exact Prod.ext (by simpa [det,Y] using he Y) (by simpa [det,X] using he X)

theorem Valid.point_flow (h : C.Valid u.2) :
    fderiv ℝ C.point u (C.speed u.2, D.transverse u.2) =
      (i.b / D.d) • boozerField i.B (C.point u) := by
  rw [h.point_deriv,h.transverse]
  have he : C.speed u.2 / D.g - fderiv ℝ C.f u.2 (D.transverse u.2) =
      i.b / D.d * R.q (D.T u.2) := by
    rw [Shift.speed,add_div,mul_div_cancel_left₀ _ D.gp.ne',add_sub_cancel_right,Plan.g]
    field_simp [D.pos.ne',i.ap.ne',i.bp.ne']
  have hm : boozerField i.B (C.point u) =
      fderiv ℝ R.W (C.coord u) (R.q (D.T u.2),R.Z (D.T u.2)) :=
    R.ham.field _ h.mem (C.phase u)
  rw [he,hm,← map_smul]
  rfl

theorem Valid.velocity (h : C.Valid u.2) :
    field D.units i.ε i.B (C.position u) = (1+u.2.1)^2 •
      fderiv ℝ C.position u (C.speed u.2,D.transverse u.2) := by
  have hB := field_eq_smul_boozer i.fill h.inU
  rw [field_point,h.position_deriv,h.point_flow]
  conv_lhs => rw [hB]
  rw [strengthSq,h.strength_eq,smul_smul,smul_smul,smul_smul]
  congr 1
  field_simp [i.bp.ne',D.pos.ne']

theorem Valid.transport (h : C.Valid u.2) :
    fderiv ℝ C.rho u (C.speed u.2,D.transverse u.2) = 0 := by
  have he := ((i.potential_smooth h.inU).differentiableAt (by simp)).hasFDerivAt
  have hd : fderiv ℝ C.rho u = _ :=
    ((he.comp u (h.point_smooth.differentiableAt (by simp)).hasFDerivAt).const_mul
      (i.ε * i.A₀ / i.b)).fderiv
  rw [hd,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,h.point_flow,boozerField,
    map_smul,map_smul,Input.potential,i.ang.potential_transport _ h.inU,smul_zero,smul_zero,mul_zero]

theorem triple_shift (k a b : E3) (x y : ℝ) :
    inner ℝ (x • k + a) (cross (y • k + b) k) = inner ℝ k (cross a b) := by
  rw [cross_add_left,cross_smul_left,show cross k k = 0 by
    apply eq_of_coords <;> simp [cross_coord0,cross_coord1,cross_coord2,mul_comm],
    smul_zero,zero_add,inner_add_left,real_inner_smul_left,
    real_inner_comm (cross b k) k,inner_cross_self_right,mul_zero,zero_add,
    ← inner_cross_eq,real_inner_comm]

theorem triple_map_disk (k : E3) (L : Cover →L[ℝ] E3) (v w : Plane) :
    inner ℝ k (cross (L (0,v)) (L (0,w))) =
      det v w * inner ℝ k (cross (L (0,X)) (L (0,Y))) := by
  have hm (v : Plane) : L (0,v) = v.1 • L (0,X) + v.2 • L (0,Y) := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp [X,Y]
  have hz (a : E3) : cross a a = 0 := by
    apply eq_of_coords <;> simp [cross_coord0,cross_coord1,cross_coord2,mul_comm]
  rw [hm v,hm w]
  simp only [cross_add_left,cross_add_right',cross_smul_left,cross_smul_right,hz,smul_zero,
    zero_add,add_zero,inner_add_right,real_inner_smul_right]
  rw [cross_swap (L (0,Y)),inner_neg_right]
  unfold det
  ring

theorem Valid.area_point (h : C.Valid u.2) :
    strengthSq i.B (C.point u) * inner ℝ (fderiv ℝ C.point u (0,X))
      (cross (fderiv ℝ C.point u (0,Y)) (fderiv ℝ C.point u (1,0))) =
      D.g⁻¹ * jac D.T u.2 * R.j (D.T u.2) := by
  rw [h.point_disk,h.point_disk,h.point_time,cross_smul_right,real_inner_smul_right,
    triple_shift,triple_map_disk]
  have he : R.j (D.T u.2) = quotientDensity i.B i.K R.W (C.coord u) :=
    R.ham.density _ h.mem _
  rw [he]
  unfold quotientDensity jac point X Y
  ring

theorem Valid.area_norm (h : C.Valid u.2) :
    (1+u.2.1)^2 * inner ℝ (fderiv ℝ C.position u (0,X))
      (cross (fderiv ℝ C.position u (0,Y)) (fderiv ℝ C.position u (1,0))) = 1 := by
  rw [h.position_deriv,h.position_deriv,h.position_deriv,cross_smul_left,cross_smul_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right]
  have hh := h.area_point
  rw [strengthSq,h.strength_eq,Plan.g] at hh
  have hb := i.bp.ne'
  have hd := D.pos.ne'
  have ha := i.ap.ne'
  field_simp at hh
  apply mul_left_cancel₀ (mul_ne_zero ha hb)
  linear_combination i.ε*D.d^2*hh + h.density +
    (i.ε*i.A₀*i.b*D.d^3*(1+u.2.1)^2*inner ℝ (fderiv ℝ C.point u (0,X))
      (cross (fderiv ℝ C.point u (0,Y)) (fderiv ℝ C.point u (1,0)))) * i.e2

end QS.RankDisk.Gauge.Shift
