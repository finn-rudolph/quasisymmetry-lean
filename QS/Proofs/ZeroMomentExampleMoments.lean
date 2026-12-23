module

public import QS.Proofs.ZeroMomentExampleCurrent
public import QS.Proofs.ZeroMomentExampleCircle
import QS.Proofs.ZeroMomentExampleQuartic
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.FillingExampleCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The moment data of the signed witness of `ZeroHessianMoments` at shear `m ≡ 1`:
`E = 1/4`, `λ₀ = γ = 0`, `(a₄, b₄, c₄, d₄, e₄) = ε (4, -2, 4/3, -1, 1)`, `(α, β) = (4ε, -4ε)`.
The Frenet data of the unit circle are constant (`w = 1`, `x = y = 0`), so both moments are
constant and both forcings equal their means. -/

@[expose] public section

namespace QS.ZeroMomentExample

open FillingExample Real
open scoped ContDiff

theorem ηc_mem (l : ℝ) : ηc l ∈ Γ := ηc_mem_Γ l

/-- The periodic system of `PeriodicMomentRigidity` with the witness constants. -/
theorem isPeriodicMomentSolution (ε : ℝ) :
    IsPeriodicMomentSolution (2 * π) (1 / 4) (2 * (1 / 4) ^ 2 - 0 ^ 2 * (1 / 4) / 2) 0
      (0 - 0 / 2) (4 * ε) (-4 * ε) (3 / 1 * (-2 * ε)) (3 / 1 * (4 / 3 * ε)) (3 / 1 * (-ε))
      (3 / 1 * ε)
      (fun l => Frenet.curvature ηc l ^ 2)
      (fun l => deriv (Frenet.curvature ηc) l / Frenet.curvature ηc l)
      (fun l => Frenet.torsion ηc l - 0 / 2) (fun _ => 1) := by
  have hw : (fun l => Frenet.curvature ηc l ^ 2) = fun _ => (1 : ℝ) := by
    funext l; rw [curvature_ηc]; norm_num
  have hx : (fun l => deriv (Frenet.curvature ηc) l / Frenet.curvature ηc l) =
      fun _ => (0 : ℝ) := by
    funext l; rw [curvature_ηc_fun]; simp
  have hy : (fun l => Frenet.torsion ηc l - 0 / 2) = fun _ => (0 : ℝ) := by
    funext l; rw [torsion_ηc]; norm_num
  have hS : Moments.S (1 / 4) (fun _ => (0 : ℝ)) (fun _ => 0) = fun _ => 0 := by
    funext s; simp [Moments.S, Moments.r]
  have hT : Moments.T (1 / 4) (2 * (1 / 4) ^ 2 - 0 ^ 2 * (1 / 4) / 2) 0 (0 - 0 / 2)
      (fun _ => (1 : ℝ)) (fun _ => 0) (fun _ => 0) (fun _ => 1) = fun _ => 3 / 16 := by
    funext s
    simp only [Moments.T, Moments.G, hS]
    simp
    norm_num
  rw [hw, hx, hy]
  exact {
    period_pos := by positivity
    w_periodic := fun _ => rfl
    x_periodic := fun _ => rfl
    y_periodic := fun _ => rfl
    m_periodic := fun _ => rfl
    w_smooth := contDiff_const
    x_smooth := contDiff_const
    y_smooth := contDiff_const
    m_smooth := contDiff_const
    w_pos := fun _ => one_pos
    energy_pos := by norm_num
    w_deriv := fun s => by simp
    m_deriv := fun s => by simp
    energy := fun s => by norm_num [Moments.r]
    first := fun s => by rw [hS]; simp; ring
    second := fun s => by rw [hT]; simp; ring }

theorem forcingMean_const (a b c : ℝ) :
    Moments.forcingMean (2 * π) a b c (fun l => Frenet.curvature ηc l ^ 2) (fun _ => 1) =
      a + 2 * b + 2 * c := by
  unfold Moments.forcingMean
  simp only [curvature_ηc]
  simp only [one_pow, inv_one, one_mul, mul_one]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have : (2 * π) ≠ 0 := by positivity
  field_simp
  ring

namespace IsSignedLabel

variable {W : Set E3} {v : E3 → ℝ} (h : IsSignedLabel W v)
include h

theorem quartic (ε : ℝ) :
    Moments.HasQuartic (prim ε v) ηc (fun _ => 1) (4 * ε) (-2 * ε) (4 / 3 * ε) (-ε) ε := by
  intro l a b
  have hx := ηc_mem l
  set d := a • Frenet.normal ηc l + b • Frenet.binormal ηc l with hd
  have hq := quartic_prim h.isOpen h.smooth ε d (h.axis hx) (h.value _ hx) (h.critical _ hx)
  have hH := h.hessian _ hx d d
  have hin : inner ℝ (ηc l) d = -a := by
    rw [hd, normal_ηc, binormal_ηc, inner_eq3]
    simp [ηc]
    linear_combination (-a) * sin_sq_add_cos_sq l
  have hd2 : d 2 = b := by rw [hd, normal_ηc, binormal_ηc]; simp
  show iteratedFDeriv ℝ 4 (fun y => ε * v y ^ 2) (ηc l) (fun _ => d) / 24 = _
  rw [hq, hH, hin, hd2, curvature_ηc]
  ring

theorem hasPhysicalMoments (ε : ℝ) :
    HasPhysicalMoments (rankOneField (prim ε v)) (prim ε v) ηc (2 * π) 1 (1 / 4) 0 0
      (fun _ => 1) (4 * ε) (-4 * ε) (4 * ε) (-2 * ε) (4 / 3 * ε) (-ε) ε where
  smooth := contDiff_ηc
  unit_speed := norm_deriv_ηc
  curvature_pos := fun l => by rw [curvature_ηc]; exact one_pos
  current := fun l => h.current_on_Γ ε (ηc_mem l)
  normal := fun l => by rw [h.fderiv_current_on_Γ ε (ηc_mem l)]; rfl
  binormal := fun l => by
    show fderiv ℝ (parallelCurrentCoeff _) (ηc l) _ = 0
    rw [h.fderiv_current_on_Γ ε (ηc_mem l)]; rfl
  first_current := fun l => by
    rw [h.fderiv_Vlambda_on_Γ ε (ηc_mem l), h.V_on_Γ ε (ηc_mem l)]
    simp [north]; ring
  second_current := fun l => by
    rw [h.fderiv_Vlambda_on_Γ ε (ηc_mem l), h.V_on_Γ ε (ηc_mem l), W_ηc]
    simp [north]; ring
  quartic := h.quartic ε
  solution := isPeriodicMomentSolution ε
  first_mean := by rw [forcingMean_const]; ring
  second_mean := by rw [forcingMean_const]; ring

end IsSignedLabel

end QS.ZeroMomentExample
