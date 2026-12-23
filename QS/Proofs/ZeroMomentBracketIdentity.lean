module

public import QS.Defs.Equilibrium
public import QS.Defs.PhysicalMoments
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.AxialStrengthAxis
import QS.Proofs.ZeroMomentFields
import QS.Proofs.ZeroMomentBracketCross
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The bracket `[T, V]` in terms of `ξ` and `ρ`.

For a smooth nowhere-zero solenoidal field `B` in force balance on an open `U`, with
`T = B/|B|`, `κ = D_T T`, `V = T × κ`, `f = log |B|` (`logStrength`), `g = ∇f`,
`ξ = Tf` (`tangentLog`) and `ρ = κ - g` (`curvatureDefect`), at every point of `U`
(`bracket_eq`):

  `[T, V] = DV·T - DT·V = T × ∇ξ + ξ (T × g) + T × (Dρ·T) - DT (T × ρ)`.

It follows from `DV·T = T × (Dκ·T)`, the Hessian symmetry `dξ(v) = ⟨Dg·T, v⟩ + ⟨g, DT v⟩`,
`⟨DT v, T⟩ = 0`, `div T = -ξ` (from `div B = 0`) and the trace identity `inner_cross_trace`
(the linear algebra is `bracket_algebra`). Force balance gives
`ρ = ∇p/|B|² - ξ T` (`curvatureDefect_eq`), and `ξ = BF/(2|B|³)` for `F = |B|²`
(`tangentLog_eq`); hence `‖ρ‖ ≤ ‖dp‖/F + |ξ|` (`norm_curvatureDefect_le`). Nothing here uses the
core `Γ`. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff Topology
open Set Filter

/-- `f = log |B|`. -/
@[expose] noncomputable def logStrength (B : E3 → E3) (x : E3) : ℝ := Real.log ‖B x‖

/-- `ξ = T f`, the derivative of `log |B|` along the unit tangent. -/
@[expose] noncomputable def tangentLog (B : E3 → E3) (x : E3) : ℝ :=
  fderiv ℝ (logStrength B) x (fieldTangent B x)

/-- `ρ = D_T T - ∇ log |B|`. -/
@[expose] noncomputable def curvatureDefect (B : E3 → E3) (x : E3) : E3 :=
  fieldCurvature B x - gradient (logStrength B) x

/-! ### Linear algebra -/

/-- The identity at one point, from `⟨D v, t⟩ = 0`, the Hessian symmetry of `f` and
`tr D = -ξ`. Here `Dg`, `Dρ` stand for the derivatives of `g`, `ρ` and `dξ` for that of `ξ`. -/
theorem bracket_algebra (D Dg Dρ : E3 →L[ℝ] E3) (dξ : E3 →L[ℝ] ℝ) (t g ρ : E3) (ξ : ℝ)
    (h1 : ∀ v, inner ℝ (D v) t = 0)
    (h4 : ∀ v, dξ v = inner ℝ (Dg t) v + inner ℝ g (D v))
    (h5 : D (EuclideanSpace.single 0 1) 0 + D (EuclideanSpace.single 1 1) 1 +
      D (EuclideanSpace.single 2 1) 2 = -ξ) :
    cross t (Dg t + Dρ t) - D (cross t (g + ρ)) =
      cross t ((InnerProductSpace.toDual ℝ E3).symm dξ) + ξ • cross t g + cross t (Dρ t) -
        D (cross t ρ) := by
  apply ext_inner_right ℝ
  intro u
  have hgr : inner ℝ ((InnerProductSpace.toDual ℝ E3).symm dξ) (cross u t) = dξ (cross u t) :=
    InnerProductSpace.toDual_symm_apply
  have htr := inner_cross_trace D t g u
  rw [h5] at htr
  have hc1 := inner_cross_cycle t (Dg t) u
  have hc2 := inner_cross_cycle t ((InnerProductSpace.toDual ℝ E3).symm dξ) u
  have h1' := h1 (cross g u)
  have h4' := h4 (cross u t)
  rw [real_inner_comm] at h1'
  rw [real_inner_comm g (D (cross u t))] at htr
  simp only [cross_add_right', map_add, inner_add_left, inner_sub_left, real_inner_smul_left]
  linear_combination hc1 - hc2 - hgr - h4' - htr + h1'

/-! ### Pointwise facts in `U` -/

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ}

theorem norm_fieldTangent {z : E3} (h0 : B z ≠ 0) : ‖fieldTangent B z‖ = 1 := by
  rw [fieldTangent, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]

/-- `⟨Dg(z) w, v⟩ = D²f(z)(w, v)` for `g = ∇f`. -/
theorem inner_fderiv_gradient {f : E3 → ℝ} {z : E3} (hf : DifferentiableAt ℝ (fderiv ℝ f) z)
    (w v : E3) :
    inner ℝ (fderiv ℝ (gradient f) z w) v = fderiv ℝ (fderiv ℝ f) z w v := by
  let J : (E3 →L[ℝ] ℝ) →L[ℝ] E3 :=
    (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hg : gradient f = fun y => J (fderiv ℝ f y) := rfl
  have hd : HasFDerivAt (gradient f) (J.comp (fderiv ℝ (fderiv ℝ f) z)) z := by
    rw [hg]; exact J.hasFDerivAt.comp z hf.hasFDerivAt
  rw [hd.fderiv]
  exact InnerProductSpace.toDual_symm_apply

section Equilibrium

variable (hE : IsEquilibrium U B p)
include hE

theorem differentiableAt_of_equilibrium {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E3 → F} (hh : ContDiffOn ℝ ∞ h U) {z : E3} (hz : z ∈ U) : DifferentiableAt ℝ h z :=
  (hh.contDiffAt (hE.isOpen.mem_nhds hz)).differentiableAt (by simp)

theorem differentiableAt_fderiv_of_equilibrium {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {h : E3 → F} (hh : ContDiffOn ℝ ∞ h U) {z : E3} (hz : z ∈ U) :
    DifferentiableAt ℝ (fderiv ℝ h) z :=
  ((hh.contDiffAt (hE.isOpen.mem_nhds hz)).fderiv_right (m := 1) (by simp)).differentiableAt
    (by simp)

theorem contDiffOn_norm_field : ContDiffOn ℝ ∞ (fun y => ‖B y‖) U :=
  hE.field_smooth.norm ℝ hE.nonzero

theorem contDiffOn_logStrength : ContDiffOn ℝ ∞ (logStrength B) U :=
  (contDiffOn_norm_field hE).log fun y hy => norm_ne_zero_iff.2 (hE.nonzero y hy)

theorem contDiffOn_tangentLog : ContDiffOn ℝ ∞ (tangentLog B) U :=
  contDiffOn_dir (contDiffOn_logStrength hE) (contDiffOn_fieldTangent hE) hE.isOpen

theorem contDiffOn_gradient_logStrength : ContDiffOn ℝ ∞ (gradient (logStrength B)) U :=
  contDiffOn_gradient (contDiffOn_logStrength hE) hE.isOpen

theorem contDiffOn_curvatureDefect : ContDiffOn ℝ ∞ (curvatureDefect B) U :=
  (contDiffOn_fieldCurvature hE).sub (contDiffOn_gradient_logStrength hE)

/-- `⟨DT v, T⟩ = 0`, since `|T| = 1` on `U`. -/
theorem inner_fderiv_fieldTangent {z : E3} (hz : z ∈ U) (v : E3) :
    inner ℝ (fderiv ℝ (fieldTangent B) z v) (fieldTangent B z) = 0 := by
  have hT := differentiableAt_of_equilibrium hE (contDiffOn_fieldTangent hE) hz
  have h := hT.hasFDerivAt.norm_sq
  have he : (fun y => ‖fieldTangent B y‖ ^ 2) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
    filter_upwards [hE.isOpen.mem_nhds hz] with y hy
    rw [norm_fieldTangent (hE.nonzero y hy), one_pow]
  have h0 : HasFDerivAt (fun y => ‖fieldTangent B y‖ ^ 2) (0 : E3 →L[ℝ] ℝ) z :=
    (hasFDerivAt_const (1 : ℝ) z).congr_of_eventuallyEq he
  have hv := congrArg (fun L : E3 →L[ℝ] ℝ => L v) (h.unique h0)
  simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    innerSL_apply_apply, zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at hv
  rw [real_inner_comm]
  linarith

/-- `df = |B|⁻¹ d|B|`. -/
theorem fderiv_logStrength {z : E3} (hz : z ∈ U) :
    fderiv ℝ (logStrength B) z = ‖B z‖⁻¹ • fderiv ℝ (fun y => ‖B y‖) z :=
  ((differentiableAt_of_equilibrium hE (contDiffOn_norm_field hE) hz).hasFDerivAt.log
    (norm_ne_zero_iff.2 (hE.nonzero z hz))).fderiv

/-- `dF = 2|B| d|B|` for `F = |B|²`. -/
theorem fderiv_strengthSq_norm {z : E3} (hz : z ∈ U) (w : E3) :
    fderiv ℝ (strengthSq B) z w = 2 * ‖B z‖ * fderiv ℝ (fun y => ‖B y‖) z w := by
  have hn := (differentiableAt_of_equilibrium hE (contDiffOn_norm_field hE) hz).hasFDerivAt
  have hF : HasFDerivAt (strengthSq B)
      (‖B z‖ • fderiv ℝ (fun y => ‖B y‖) z + ‖B z‖ • fderiv ℝ (fun y => ‖B y‖) z) z := by
    have h := hn.mul hn
    have e : strengthSq B = fun y => ‖B y‖ * ‖B y‖ := by
      funext y; simp [strengthSq, sq]
    rw [e]; exact h
  rw [hF.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- `ξ = BF / (2|B|³)`. -/
theorem tangentLog_eq {z : E3} (hz : z ∈ U) :
    tangentLog B z = magneticDerivative B (strengthSq B) z / (2 * ‖B z‖ ^ 3) := by
  have hn : ‖B z‖ ≠ 0 := norm_ne_zero_iff.2 (hE.nonzero z hz)
  rw [tangentLog, fderiv_logStrength hE hz, magneticDerivative, fderiv_strengthSq_norm hE hz]
  simp only [smul_apply, fieldTangent, map_smul, smul_eq_mul]
  field_simp

/-- `div T = -ξ`, from `div B = 0`. -/
theorem divergence_fieldTangent {z : E3} (hz : z ∈ U) :
    divergence (fieldTangent B) z = -tangentLog B z := by
  have hB := differentiableAt_of_equilibrium hE hE.field_smooth hz
  have hn := differentiableAt_of_equilibrium hE (contDiffOn_norm_field hE) hz
  have hmz : ‖B z‖ ≠ 0 := norm_ne_zero_iff.2 (hE.nonzero z hz)
  have hninv : HasFDerivAt (fun y => ‖B y‖⁻¹)
      ((-(‖B z‖ ^ 2)⁻¹) • fderiv ℝ (fun y => ‖B y‖) z) z :=
    (hasDerivAt_inv hmz).comp_hasFDerivAt z hn.hasFDerivAt
  rw [show fieldTangent B = fun y => ‖B y‖⁻¹ • B y from rfl,
    divergence_smul hninv.differentiableAt hB, hE.solenoidal z hz, mul_zero, add_zero,
    hninv.fderiv, tangentLog, fderiv_logStrength hE hz]
  simp only [smul_apply, fieldTangent, map_smul, smul_eq_mul]
  field_simp

/-- `[T, V] = T × ∇ξ + ξ (T × ∇f) + T × (Dρ·T) - DT (T × ρ)` on `U`. -/
theorem bracket_eq {z : E3} (hz : z ∈ U) :
    fderiv ℝ (Moments.V B) z (fieldTangent B z) -
        fderiv ℝ (fieldTangent B) z (Moments.V B z) =
      cross (fieldTangent B z) (gradient (tangentLog B) z) +
        tangentLog B z • cross (fieldTangent B z) (gradient (logStrength B) z) +
        cross (fieldTangent B z) (fderiv ℝ (curvatureDefect B) z (fieldTangent B z)) -
        fderiv ℝ (fieldTangent B) z (cross (fieldTangent B z) (curvatureDefect B z)) := by
  set T := fieldTangent B with hTdef
  set f := logStrength B with hfdef
  set g := gradient f with hgdef
  set ρ := curvatureDefect B with hρdef
  have hTd : DifferentiableAt ℝ T z :=
    differentiableAt_of_equilibrium hE (contDiffOn_fieldTangent hE) hz
  have hκd : DifferentiableAt ℝ (fieldCurvature B) z :=
    differentiableAt_of_equilibrium hE (contDiffOn_fieldCurvature hE) hz
  have hgd : DifferentiableAt ℝ g z :=
    differentiableAt_of_equilibrium hE (contDiffOn_gradient_logStrength hE) hz
  have hρd : DifferentiableAt ℝ ρ z :=
    differentiableAt_of_equilibrium hE (contDiffOn_curvatureDefect hE) hz
  have hDf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    differentiableAt_fderiv_of_equilibrium hE (contDiffOn_logStrength hE) hz
  have hfz : ContDiffAt ℝ ∞ f z := (contDiffOn_logStrength hE).contDiffAt (hE.isOpen.mem_nhds hz)
  -- `κ = g + ρ`
  have hκ : fieldCurvature B = fun y => g y + ρ y := by
    funext y
    simp only [hρdef, curvatureDefect, hgdef, hfdef]
    abel
  have hDκ : fderiv ℝ (fieldCurvature B) z = fderiv ℝ g z + fderiv ℝ ρ z := by
    rw [hκ]; exact fderiv_fun_add hgd hρd
  -- `DV·T = T × (Dκ·T)`
  have hDV : fderiv ℝ (Moments.V B) z (T z) =
      cross (T z) (fderiv ℝ g z (T z) + fderiv ℝ ρ z (T z)) := by
    have hV : Moments.V B = fun y => cross (T y) (fieldCurvature B y) := rfl
    rw [hV, fderiv_cross_apply hTd hκd, hDκ]
    have hc : fderiv ℝ T z (T z) = fieldCurvature B z := rfl
    rw [hc, cross_self_eq_zero, zero_add]
    rfl
  have hVz : Moments.V B z = cross (T z) (g z + ρ z) := by
    show cross (T z) (fieldCurvature B z) = _
    rw [hκ]
  rw [hDV, hVz]
  -- the hypotheses of `bracket_algebra`
  have h1 : ∀ v, inner ℝ (fderiv ℝ T z v) (T z) = 0 := inner_fderiv_fieldTangent hE hz
  have h4 : ∀ v, fderiv ℝ (tangentLog B) z v =
      inner ℝ (fderiv ℝ g z (T z)) v + inner ℝ (g z) (fderiv ℝ T z v) := by
    intro v
    have hξ : tangentLog B = fun y => fderiv ℝ f y (T y) := rfl
    rw [hξ, fderiv_clm_apply hDf hTd]
    simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.flip_apply]
    rw [fderiv_eq_inner_gradient f z, inner_fderiv_gradient hDf,
      hfz.isSymmSndFDerivAt (by simp) v (T z)]
    ring
  have h5 : fderiv ℝ T z (EuclideanSpace.single 0 1) 0 +
      fderiv ℝ T z (EuclideanSpace.single 1 1) 1 + fderiv ℝ T z (EuclideanSpace.single 2 1) 2 =
        -tangentLog B z := by
    rw [trace_eq_divergence, divergence_fieldTangent hE hz]
  exact bracket_algebra _ _ _ _ _ _ _ _ h1 h4 h5

/-- Force balance: `ρ = ∇p/|B|² - ξ T`. -/
theorem curvatureDefect_eq {z : E3} (hz : z ∈ U) :
    curvatureDefect B z =
      (strengthSq B z)⁻¹ • gradient p z - tangentLog B z • fieldTangent B z := by
  have hB := differentiableAt_of_equilibrium hE hE.field_smooth hz
  have h0 := hE.nonzero z hz
  have hn : ‖B z‖ ≠ 0 := norm_ne_zero_iff.2 h0
  apply ext_inner_right ℝ
  intro u
  have hκ := Axial.fieldCurvature_eq_general hB h0
  have hbal := inner_fderiv_sub_inner_fderiv B z (B z) u
  rw [hE.balance z hz] at hbal
  have hF1 := Axial.fderiv_strengthSq_apply hB u
  have hF2 := Axial.fderiv_strengthSq_apply hB (B z)
  rw [fderiv_strengthSq_norm hE hz] at hF1 hF2
  have hQ : inner ℝ (B z) (fderiv ℝ B z (B z)) =
      ‖B z‖ * fderiv ℝ (fun y => ‖B y‖) z (B z) := by linarith
  have hSv : inner ℝ (fderiv ℝ B z u) (B z) = ‖B z‖ * fderiv ℝ (fun y => ‖B y‖) z u := by
    rw [real_inner_comm]; linarith
  have hg : inner ℝ (gradient (logStrength B) z) u =
      ‖B z‖⁻¹ * fderiv ℝ (fun y => ‖B y‖) z u := by
    rw [← fderiv_eq_inner_gradient, fderiv_logStrength hE hz]; rfl
  have hξ : tangentLog B z =
      ‖B z‖⁻¹ * (‖B z‖⁻¹ * fderiv ℝ (fun y => ‖B y‖) z (B z)) := by
    rw [tangentLog, fderiv_logStrength hE hz]
    simp only [smul_apply, fieldTangent, map_smul, smul_eq_mul]
  have hS : strengthSq B z = ‖B z‖ ^ 2 := rfl
  simp only [curvatureDefect, inner_sub_left, real_inner_smul_left, hκ, hg, hξ, fieldTangent,
    ← hbal, hS, hQ, hSv]
  field_simp
  ring

/-- `‖ρ‖ ≤ ‖dp‖/|B|² + |ξ|`. -/
theorem norm_curvatureDefect_le {z : E3} (hz : z ∈ U) :
    ‖curvatureDefect B z‖ ≤ (strengthSq B z)⁻¹ * ‖fderiv ℝ p z‖ + |tangentLog B z| := by
  rw [curvatureDefect_eq hE hz]
  have hF : 0 < strengthSq B z := pow_pos (norm_pos_iff.2 (hE.nonzero z hz)) 2
  have hg : ‖gradient p z‖ = ‖fderiv ℝ p z‖ := by
    simp only [gradient, LinearIsometryEquiv.norm_map]
  calc _ ≤ ‖(strengthSq B z)⁻¹ • gradient p z‖ + ‖tangentLog B z • fieldTangent B z‖ :=
        norm_sub_le _ _
    _ = _ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hF), hg,
        norm_fieldTangent (hE.nonzero z hz), mul_one]

end Equilibrium

end QS.ZeroMoment
