module

public import QS.Proofs.ZeroJoinFixedSelect
public import QS.Proofs.IsoFixedTransport
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination

/-! A meridional curvature test. On the join, at any critical point
of b ⟨x − o,T⟩ in direction T we have β ≠ 0. This locates a nonzero
normal derivative of the pressure increment at a prescribed limiting
value of a stationary marker. No continuation of analytic functions is
needed. -/

@[expose] public section

namespace QS.Meridian.Fixed.Scale

open Filter Topology
open High (terms)
open scoped ContDiff

variable {b : Scale .nonzero} {x : E3}

/-- D log ρ applied to the radial displacement is 1. -/
theorem radial (hx : x ∈ b.U) :
    inner ℝ (x - b.f.o) (b.f.T x) * b.f.t x +
      inner ℝ (x - b.f.o) (b.f.N x) * b.f.z x = 1 := by
  have he : inner ℝ (x - b.f.o) (b.f.E x) = 0 := by
    rw [E, inner_smul_right, real_inner_comm]
    change _ * inner ℝ (cross b.f.e (x - b.f.o)) (x - b.f.o) = 0
    rw [inner_cross_self_right, mul_zero]
  have hw := b.reg.expand hx (x - b.f.o)
  rw [he, zero_smul, add_zero] at hw
  have hd := congrArg (fderiv ℝ b.f.R x) hw
  rw [map_add, map_smul, map_smul, b.reg.dR_T hx, b.reg.dR_N hx, smul_smul, smul_smul,
    ← add_smul, R_deriv] at hd
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp (show (_ - 1 : ℝ) • b.f.R x = 0 from ?_)).resolve_right (b.reg.axis _ hx)
  rw [sub_smul, one_smul]
  exact sub_eq_zero.mpr hd.symm

noncomputable def radialTest (b : Scale .nonzero) (z : E3) :=
  b.f.b z * inner ℝ (z - b.f.o) (b.f.T z)

theorem radialTest_smooth (b : Scale .nonzero) : ContDiffOn ℝ ∞ b.radialTest b.U :=
  b.reg.smooth_b.mul ((contDiffOn_id.sub contDiffOn_const).inner ℝ b.reg.smooth_T)

theorem radialTest_diff (hx : x ∈ b.U) :
    along b.f.T b.radialTest x =
      b.f.b x * (1 + b.f.k x * inner ℝ (x - b.f.o) (b.f.N x) +
        b.f.g x * inner ℝ (x - b.f.o) (b.f.T x)) := by
  have hr : ContDiffOn ℝ ∞ (fun z => z - b.f.o) b.U := contDiffOn_id.sub contDiffOn_const
  have hv := hr.inner ℝ b.reg.smooth_T
  have hd := fderiv_inner_apply ℝ (b.reg.diff hr hx) (b.reg.diff b.reg.smooth_T hx) (b.f.T x)
  rw [b.reg.dT_T hx, inner_smul_right, fderiv_sub_const, fderiv_fun_id,
    ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, b.reg.norm_T hx] at hd
  have hg : along b.f.T b.f.b x = b.f.g x * b.f.b x :=
    (div_mul_cancel₀ _ (b.reg.b_pos hx).ne').symm
  unfold radialTest
  rw [diff_mul _ hx hv b.reg.smooth_b, hg, along, hd]
  ring

namespace Pick

variable (p : b.Pick)

theorem nonzero_at_critical (hd : along b.f.T b.radialTest p.point = 0) :
    (terms b.f).β p.point ≠ 0 := by
  intro hβ
  have hk : b.f.k p.point = b.f.η p.point * b.f.z p.point := sub_eq_zero.mp hβ
  rw [radialTest_diff p.inside, hk, p.slope] at hd
  have h := (mul_eq_zero.mp hd).resolve_left (b.reg.b_pos p.inside).ne'
  have he : 1 + b.f.η p.point = 0 := by
    linear_combination h - b.f.η p.point * (radial p.inside)
  linarith [eta_nn p.inside]

theorem curved_slice (m : Marker b ℂ) :
    ∃ q : b.Pick, m.lim q = m.lim p ∧ (terms b.f).β q.point ≠ 0 := by
  obtain ⟨q, -, he, hm⟩ := p.critical m (r := fun _ => b.radialTest) (fun _ => b.radialTest_smooth)
  refine ⟨q,he,q.nonzero_at_critical ?_⟩
  exact tendsto_nhds_unique
    (q.eval (b.reg.smooth_along b.reg.smooth_T b.radialTest_smooth).continuousOn)
    (tendsto_const_nhds.congr' (hm.mono fun _ h => h.2.symm))

end Pick
end QS.Meridian.Fixed.Scale
