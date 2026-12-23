module

public import QS.Lib.RankGaugeHamilton
import QS.Proofs.PrimitiveRankProjection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination

/-! Actual pressure and pairing profiles from the signed label, and the covariant
components including the transported term. -/

public section

namespace QS.RankDisk.Gauge.Shift

open Set Filter Topology PrimitiveRank RankOne
open scoped ContDiff

variable {i : Input} {R : Product i} {D : Plan R} {C : Shift D} {u : Cover} {z : Plane}
  {r : ℝ}

theorem Valid.label (h : C.Valid u.2) :
    i.signed (C.point u) = i.A₀ / D.d * D.H u.2 := D.signed h.mem _

theorem Valid.primitive (h : C.Valid u.2) :
    D.g * D.H u.2 = i.ε * D.d^2 * (i.Ψ (C.point u) - i.Ψ₀) / i.b := by
  have hh := h.label
  unfold Input.signed at hh
  rw [Plan.g]
  field_simp [D.pos.ne',i.ap.ne',i.bp.ne'] at hh ⊢
  linear_combination -hh

theorem Valid.pressure_eq (h : C.Valid u.2) (r : ℝ) :
    pressure D.units i.ε i.p (C.position u) = (C.disk r).p (D.H u.2) := by
  rw [show pressure D.units i.ε i.p (C.position u) = _ from i.pressure D.pos (C.point u)]
  have hp : i.p (C.point u) = R.P (i.signed (C.point u)) := (R.profiles _ h.coord_mem).2.2
  rw [hp,h.label]
  rfl

theorem Valid.profile (h : C.Valid z) (r : ℝ) :
    (C.disk r).a (D.H z) = D.pair z / i.A₀ := by
  have hh := (R.profiles (0,D.T z) h.mem).2.1
  rw [D.signed h.mem 0] at hh
  exact congrArg (· / i.A₀) hh.symm

theorem Valid.range (h : C.Valid z) (r : ℝ) : D.H z ∈ Ico 0 (C.disk r).δ := by
  have hh := (R.profiles (0,D.T z) h.mem).1
  rw [D.signed h.mem 0] at hh
  have hp := div_pos i.ap D.pos
  exact ⟨nonneg_of_mul_nonneg_right hh.1 hp, (lt_div_iff₀ hp).2 (by rw [mul_comm]; exact hh.2)⟩

theorem maps_profile (C : Shift D) (r : ℝ) :
    MapsTo (fun t => i.A₀ / D.d * t) (Ico 0 (C.disk r).δ) (Ico 0 R.δ) := by
  have hp := div_pos i.ap D.pos
  intro t ht
  exact ⟨mul_nonneg hp.le ht.1,by dsimp only; rw [mul_comm]; exact (lt_div_iff₀ hp).mp ht.2⟩

theorem a_smooth (C : Shift D) (r : ℝ) :
    ContDiffOn ℝ ∞ (C.disk r).a (Ico 0 (C.disk r).δ) :=
  (R.sG.comp (by fun_prop) (C.maps_profile r)).div_const _

theorem p_smooth (C : Shift D) (r : ℝ) :
    ContDiffOn ℝ ∞ (C.disk r).p (Ico 0 (C.disk r).δ) :=
  (R.sP.comp (by fun_prop) (C.maps_profile r)).div_const _

theorem Valid.time_pair (h : C.Valid u.2) (r : ℝ) :
    inner ℝ (field D.units i.ε i.B (C.position u)) (fderiv ℝ C.position u (1,0)) =
      (C.disk r).a (D.H u.2) := by
  rw [h.profile,field_point,h.position_deriv,h.point_time,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right]
  have he : inner ℝ (i.B (C.point u)) (i.K (C.point u)) = D.pair u.2 :=
    D.pairing_time h.mem (C.phase u)
  rw [he,Plan.g]
  field_simp [i.bp.ne',D.pos.ne',i.ap.ne']
  simp [sq,i.e2]

theorem Valid.disk_pair (h : C.Valid u.2) (v : Plane) :
    inner ℝ (field D.units i.ε i.B (C.position u)) (fderiv ℝ C.position u (0,v)) =
      D.d/i.b * (D.β v u.2 - D.pair u.2 * part v C.f u.2) +
        C.rho u * part v D.H u.2 := by
  have he : inner ℝ (i.B (C.point u)) (i.K (C.point u)) = D.pair u.2 :=
    D.pairing_time h.mem (C.phase u)
  have hf : inner ℝ (i.B (C.point u)) (fderiv ℝ R.W (C.coord u) (0,fderiv ℝ D.T u.2 v)) =
      D.β v u.2 + i.potential (C.point u) *
        fderiv ℝ i.Ψ (D.sectionMap u.2) (fderiv ℝ D.sectionMap u.2 v) :=
    D.pairing_disk h.mem (h.hT.differentiableAt (by simp)) (C.phase u) v
  rw [field_point,h.position_deriv,h.point_disk,real_inner_smul_left,real_inner_smul_right,
    inner_add_right,real_inner_smul_right,he,hf,D.primitive_deriv h.mem h.hT]
  have hu : (i.ε / i.b) * (i.ε * D.d) = D.d / i.b := by
    rw [div_mul_eq_mul_div,← mul_assoc,i.e2,one_mul]
  rw [← mul_assoc,hu]
  unfold rho part
  field_simp [D.pos.ne',i.bp.ne']
  ring

theorem Valid.x_pair (h : C.Valid u.2) :
    inner ℝ (field D.units i.ε i.B (C.position u)) (fderiv ℝ C.position u (0,X)) =
      -u.2.2 * C.lambda u.2 + C.rho u * part X D.H u.2 := by
  rw [h.disk_pair,h.radial.1,lambda]; ring

theorem Valid.y_pair (h : C.Valid u.2) :
    inner ℝ (field D.units i.ε i.B (C.position u)) (fderiv ℝ C.position u (0,Y)) =
      u.2.1 * C.lambda u.2 + C.rho u * part Y D.H u.2 := by
  rw [h.disk_pair,h.radial.2,lambda]; ring

theorem dir (f : Plane → ℝ) (z v : Plane) :
    fderiv ℝ f z v = v.1 * part X f z + v.2 * part Y f z := lin _ _

theorem Valid.form (h : C.Valid u.2) (r : ℝ) (v : Cover) :
    inner ℝ (field D.units i.ε i.B (C.position u)) (fderiv ℝ C.position u v) =
      (C.disk r).a (D.H u.2)*v.1 + C.lambda u.2*det u.2 v.2 +
        C.rho u*fderiv ℝ D.H u.2 v.2 := by
  rw [apply_triple,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right]
  erw [h.time_pair r,h.x_pair,h.y_pair,dir D.H]
  unfold det
  ring

theorem Valid.normalized (h : C.Valid z) (r : ℝ) :
    (C.disk r).a (D.H z) * C.speed z = 1 - C.lambda z * fderiv ℝ D.H z z := by
  let u : Cover := (0,z)
  let B := field D.units i.ε i.B (C.position u)
  let v : Cover := (C.speed z,D.transverse z)
  have hv : B = (1+z.1)^2 • fderiv ℝ C.position u v := Valid.velocity (u := u) h
  have hn : ‖B‖ = 1+z.1 := Valid.norm_field (u := u) h
  have hp : 0 < 1+z.1 := Valid.strength_pos (u := u) h
  have hm : inner ℝ B (fderiv ℝ C.position u v) = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
    rw [← real_inner_smul_right,← hv,real_inner_self_eq_norm_sq,hn,mul_one]
  have he := Valid.form (u := u) h r v
  have he' := he.symm.trans hm
  change (C.disk r).a (D.H z) * C.speed z + C.lambda z * det z (D.transverse z) +
    C.rho u * fderiv ℝ D.H z (D.transverse z) = 1 at he'
  rw [dir D.H] at he' ⊢
  unfold Plan.transverse det at he'
  dsimp only at he'
  linear_combination he'

end QS.RankDisk.Gauge.Shift
