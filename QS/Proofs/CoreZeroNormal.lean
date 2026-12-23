module

public import QS.Proofs.CoreZeroLayer
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.PrimitiveRankEstimates
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.PrimitiveRankLabel
import QS.Proofs.AxialStrengthLeaves
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import QS.Proofs.AngularDefect
import QS.Proofs.NonzeroJoinLines
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Realizing the normal derivative and the current slope on the two faces. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


open CoreVariation

variable {b} {t v C : ℝ} {i : Bool} {x : E3} {W : Set E3}

theorem dx_eq (hx : x ∈ b.U) : fderiv ℝ b.X x =
    (-(strengthSq b.B x ^ 2)⁻¹) • fderiv ℝ (strengthSq b.B) x := by
  have h := dif b.fill.equilibrium.isOpen b.fill.equilibrium.contDiffOn_strengthSq hx
  exact (((hasDerivAt_inv (b.fill.equilibrium.strengthSq_pos hx).ne').comp_hasFDerivAt
    x h.hasFDerivAt).sub_const b.F₀⁻¹).fderiv

theorem df_multiple (hv : v ∈ b.I) (hx : x ∈ b.face i v) :
    ∃ c : ℝ, fderiv ℝ (strengthSq b.B) x = c • fderiv ℝ b.s x := by
  obtain ⟨a,ha⟩ : ∃ a : ℝ, fderiv ℝ b.X x = a • fderiv ℝ b.s x := by
    have h := side_rate hv hx
    cases i
    · refine ⟨-b.rate x,?_⟩
      change fderiv ℝ (-b.X) x = _ at h
      rw [fderiv_neg] at h
      rw [neg_smul, ← h, neg_neg]
    exact ⟨_,h⟩
  rw [dx_eq hx.1.1.1] at ha
  have p : -(strengthSq b.B x ^ 2)⁻¹ ≠ 0 := by
    have h := b.fill.equilibrium.strengthSq_pos hx.1.1.1
    exact neg_ne_zero.mpr (by positivity)
  refine ⟨(-(strengthSq b.B x ^ 2)⁻¹)⁻¹ * a,?_⟩
  rw [← smul_smul, ← ha, inv_smul_smul₀ p]

theorem curvature_multiple (hw : b.Ready W) (hv : v ∈ b.I)
    (hx : x ∈ b.face i v) (hm : x ∈ b.region) :
    ∃ c : ℝ, fieldCurvature b.B x = c • gradient b.s x := by
  have hn : b.A (b.s x) ≠ 0 := by
    rw [← b.core.extended.regular.pairing _ hx.1.1]
    exact (show 0 < angularPairing b.B b.K x from hm.2).ne'
  obtain ⟨c,hc⟩ := df_multiple hv hx
  let m := PrimitiveRank.pressureSlope b.p b.s x + c / 2
  have h (w : E3) :
      fderiv ℝ (totalPressure b.B b.p) x w = m * fderiv ℝ b.s x w := by
    rw [hw.setting.fderiv_H hm,PrimitiveRank.pressure_fderiv_eq b.fill b.core hx.1.1 hn]
    have e := fderiv_strengthSq_apply' (hw.setting.dB hm) w
    rw [hc,smul_apply,smul_eq_mul] at e
    unfold m
    linarith
  have dz : driftH b.B b.p x = 0 := by
    unfold driftH
    rw [h,fderiv_eq_inner_gradient,real_inner_comm,b.fill.label.tangent _ hx.1.1,mul_zero]
  have eq : gradient (totalPressure b.B b.p) x = m • gradient b.s x := by
    apply ext_inner_right ℝ
    intro w
    rw [real_inner_smul_left,← fderiv_eq_inner_gradient,← fderiv_eq_inner_gradient,h]
  rw [curvature_at_critical hw hm dz,eq,smul_smul]
  exact ⟨_,rfl⟩

theorem Layer.normal_eq (d : b.Layer t C) (hw : b.Ready W) (hv : v ∈ b.I) (hl : v ≤ t)
    (hx : x ∈ b.face i v) (hm : x ∈ b.region) :
    |b.JN x| = ‖fderiv ℝ b.Jbar x‖ := by
  obtain ⟨z,hz,he,h⟩ := through hx.1
  obtain ⟨_,_,hu,_,sq⟩ := d.secant
  have j := sq.face_deriv hv (hl.trans_lt hu) hx hz he h
  obtain ⟨c,hc⟩ := curvature_multiple hw hv hx hm
  have ne := (d.estimates x (b.solid_inc hl (b.level_solid v hx.1))).1
  have p : c ≠ 0 := fun ec => ne (by rw [hc,ec,zero_smul])
  have q := b.fill.label.regular _ hx.1.1
  change |fderiv ℝ b.Jbar x (normal b.B x)| = _
  rw [j,smul_apply, smul_eq_mul, norm_smul,Real.norm_eq_abs,abs_mul,
    fderiv_eq_inner_gradient b.s,← PrimitiveRank.norm_gradient_eq, normal, hc,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos (mul_pos
      (abs_pos.mpr p) (norm_pos_iff.mpr q)),abs_mul,abs_of_nonneg (sq_nonneg ‖gradient b.s x‖)]
  have pn := norm_pos_iff.mpr q
  field_simp

theorem Layer.slope_bound (d : b.Layer t C) (hv : v ∈ b.I) (hl : v ≤ t)
    (ha : b.a v ≠ 0) (hx : x ∈ b.face i v) :
    |b.coeffX x| * b.width v ≤ b.val true v + b.val false v := by
  obtain ⟨y,hy⟩ := d.faces hv hl (!i)
  have e : b.Jbar x - b.Jbar y = b.coeffX x * (b.X x - b.X y) := by
    unfold coeffX slope X
    rw [hx.1.2,sub_sub_sub_cancel_right]
    have eq : -(b.A v * (fderiv ℝ b.p x (gradient b.s x) / ‖gradient b.s x‖^2) / b.a v) =
        -(b.A v * PrimitiveRank.pressureSlope b.p b.s x / b.a v) := by
      by_cases hn : b.A v = 0
      · rw [hn,zero_mul,zero_mul]
      have n : b.A (b.s x) ≠ 0 := hx.1.2.symm ▸ hn
      rw [PrimitiveRank.pressure_fderiv_eq b.fill b.core hx.1.1 n,
        PrimitiveRank.fderiv_gradient_self,
        mul_div_cancel_right₀ _ (PrimitiveRank.gradient_sq_ne b.fill hx.1.1)]
    rw [eq]
    exact PrimitiveRank.secant_eq b.fill b.core ha hx.1 hy.1
  have p := d.width_pos hv hl
  have dif : |b.X x - b.X y| = b.width v := by
    have ex := hx.2
    have ey := hy.2
    cases i
    · change -b.X x = b.radius false v at ex
      change b.X y = b.radius true v at ey
      rw [abs_sub_comm, show b.X y - b.X x = b.width v by unfold width; linarith,abs_of_pos p]
    · change b.X x = b.radius true v at ex
      change -b.X y = b.radius false v at ey
      rw [show b.X x - b.X y = b.width v by unfold width; linarith,abs_of_pos p]
  rw [← dif,← abs_mul,← e]
  apply (abs_sub _ _).trans
  rw [d.value hv hl hx,d.value hv hl hy]
  cases i <;> simp [add_comm]

end

end QS.CoreZero.Background
