module

public import QS.Proofs.ZeroMomentCore
public import QS.Proofs.ZeroMomentBracketIdentity
public import QS.Proofs.ZeroMomentBracketCubic
import QS.Proofs.ZeroMomentCurve
import QS.Proofs.ZeroMomentFields
import QS.Proofs.ZeroMomentBracketCross
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! `[T, V] = O₂` on the core.

* `Setting.exists_cubic_bounds`: near each core point `x`, `|ξ y|` and `‖ρ y‖` are at most
  `C‖y - x‖³`. By `tangentLog_eq` and `norm_curvatureDefect_le` both are controlled by
  `|BF|` and `‖dp‖` where `|B| > 1/2`, and `PrimitiveRanks` bounds these by `C · dist(y, Γ)³`.
* `Setting.tangentLog_flat`, `Setting.curvatureDefect_flat`: `ξ` and `ρ` vanish on `Γ` with their
  first and second derivatives (`FlatTwo` of the map and of its derivative).
* `Setting.bracket_flat`: the derivative of `[T, V] = DV·T - DT·V` vanishes on `Γ`. In the
  identity `bracket_eq`, `[T, V] = T × ∇ξ + ξ (T × ∇f) + T × (Dρ·T) - DT (T × ρ)`, every term is
  flat to second order at `x` (`FlatTwo`), since `ξ, Dξ, D²ξ, ρ, Dρ, D²ρ` vanish there
  (`cubic_scalar`, `cubic_vec`). -/

public section

namespace QS.ZeroMoment

open scoped ContDiff Topology
open Set Filter

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {A₀ Ψ₀ σ : ℝ}

namespace Setting

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ)
include H

/-- `ξ = O₃` and `ρ = O₃` at each core point. -/
theorem exists_cubic_bounds {x : E3} (hx : x ∈ Γ) :
    ∃ W ∈ 𝓝 x, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ W,
      |tangentLog B y| ≤ C * ‖y - x‖ ^ 3 ∧ ‖curvatureDefect B y‖ ≤ C * ‖y - x‖ ^ 3 := by
  have hE := H.equilibrium
  have hxU := H.subset hx
  have hest := H.zeroRank.estimates
  dsimp only at hest
  obtain ⟨W, hWo, hΓW, hWU, C, hC, hb⟩ := hest
  have hBc : ContinuousAt (fun z => ‖B z‖) x :=
    (differentiableAt_of_equilibrium hE hE.field_smooth hxU).continuousAt.norm
  have hBx : ‖B x‖ = 1 := IsAxisParam.norm_field H.unit hx
  have hnear : ∀ᶠ y in 𝓝 x, (1 : ℝ) / 2 < ‖B y‖ :=
    hBc.eventually (lt_mem_nhds (by show (1 : ℝ) / 2 < ‖B x‖; rw [hBx]; norm_num))
  refine ⟨W ∩ {y | (1 : ℝ) / 2 < ‖B y‖}, inter_mem (hWo.mem_nhds (hΓW hx)) hnear, 8 * C,
    by positivity, ?_⟩
  rintro y ⟨hy, hy2⟩
  have hy2' : (1 : ℝ) / 2 < ‖B y‖ := hy2
  have hyU : y ∈ U := hWU hy
  have h := (hb y hy).2
  have hd : Metric.infDist y Γ ≤ ‖y - x‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hx
  have h0 : 0 ≤ Metric.infDist y Γ := Metric.infDist_nonneg
  have hp3 : Metric.infDist y Γ ^ 3 ≤ ‖y - x‖ ^ 3 := pow_le_pow_left₀ h0 hd 3
  have hp' := mul_le_mul_of_nonneg_left hp3 hC.le
  have h1 := norm_nonneg (fderiv ℝ Ψ y)
  have h2 := norm_nonneg (fderiv ℝ p y)
  have h3 := norm_nonneg (fderiv ℝ (angularPairing B K) y)
  have h4 := abs_nonneg (magneticDerivative B (strengthSq B) y)
  have h5 := abs_nonneg (magneticDerivative B (parallelCurrentCoeff B) y)
  have h6 := norm_nonneg (boozerField B y - (angularPairing B K y)⁻¹ • K y)
  have hP : ‖fderiv ℝ p y‖ ≤ C * ‖y - x‖ ^ 3 := by linarith
  have hF : |magneticDerivative B (strengthSq B) y| ≤ C * ‖y - x‖ ^ 3 := by linarith
  have hd0 : 0 ≤ C * ‖y - x‖ ^ 3 := by positivity
  have hn3 : (1 : ℝ) / 8 < ‖B y‖ ^ 3 := by
    have := pow_lt_pow_left₀ hy2' (by norm_num) (three_ne_zero)
    norm_num at this ⊢
    linarith
  have hξ : |tangentLog B y| ≤ 4 * |magneticDerivative B (strengthSq B) y| := by
    rw [tangentLog_eq hE hyU, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ‖B y‖ ^ 3),
      div_le_iff₀ (by positivity)]
    nlinarith
  have hFinv : (strengthSq B y)⁻¹ ≤ 4 := by
    have h4' : (1 : ℝ) / 4 < strengthSq B y := by
      show (1 : ℝ) / 4 < ‖B y‖ ^ 2
      nlinarith
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hρ := norm_curvatureDefect_le hE hyU
  have hFp : (strengthSq B y)⁻¹ * ‖fderiv ℝ p y‖ ≤ 4 * ‖fderiv ℝ p y‖ :=
    mul_le_mul_of_nonneg_right hFinv h2
  constructor
  · linarith
  · linarith

/-- `ξ = BF/(2|B|³)` vanishes on the core with its first and second derivatives; in particular
`Δξ = 0` there. -/
theorem tangentLog_flat {x : E3} (hx : x ∈ Γ) :
    FlatTwo (tangentLog B) x ∧ FlatTwo (fderiv ℝ (tangentLog B)) x := by
  obtain ⟨W, hW, C, hC, hb⟩ := H.exists_cubic_bounds hx
  exact cubic_scalar H.equilibrium.isOpen (H.subset hx) (contDiffOn_tangentLog H.equilibrium) hW
    hC fun y hy => (hb y hy).1

/-- `ρ = D_T T - ∇ log |B| = ∇p/|B|² - ξT` vanishes on the core with its first and second
derivatives. -/
theorem curvatureDefect_flat {x : E3} (hx : x ∈ Γ) :
    FlatTwo (curvatureDefect B) x ∧ FlatTwo (fderiv ℝ (curvatureDefect B)) x := by
  obtain ⟨W, hW, C, hC, hb⟩ := H.exists_cubic_bounds hx
  exact cubic_vec H.equilibrium.isOpen (H.subset hx) (contDiffOn_curvatureDefect H.equilibrium)
    hW hC fun y hy => (hb y hy).2

/-- `[T, V] = O₂`: the derivative of `DV·T - DT·V` vanishes at every core point. -/
theorem bracket_flat {x : E3} (hx : x ∈ Γ) :
    fderiv ℝ (fun z => fderiv ℝ (Moments.V B) z (fieldTangent B z) -
      fderiv ℝ (fieldTangent B) z (Moments.V B z)) x = 0 := by
  have hE := H.equilibrium
  have hxU := H.subset hx
  obtain ⟨hξ1, hξ2⟩ := H.tangentLog_flat hx
  obtain ⟨hρ1, hρ2⟩ := H.curvatureDefect_flat hx
  have hTd : DifferentiableAt ℝ (fieldTangent B) x :=
    differentiableAt_of_equilibrium hE (contDiffOn_fieldTangent hE) hxU
  have hDT : DifferentiableAt ℝ (fderiv ℝ (fieldTangent B)) x :=
    differentiableAt_fderiv_of_equilibrium hE (contDiffOn_fieldTangent hE) hxU
  have hgd : DifferentiableAt ℝ (gradient (logStrength B)) x :=
    differentiableAt_of_equilibrium hE (contDiffOn_gradient_logStrength hE) hxU
  have t1 := FlatTwo.cross_right hTd (FlatTwo.gradient hξ2)
  have t2 := FlatTwo.smul hξ1 (differentiableAt_cross hTd hgd)
  have t3 := FlatTwo.cross_right hTd (FlatTwo.clm_apply_left hρ2 hTd)
  have t4 := FlatTwo.clm_apply_right hDT (FlatTwo.cross_right hTd hρ1)
  have hsum := ((t1.add t2).add t3).sub t4
  have he : (fun z => fderiv ℝ (Moments.V B) z (fieldTangent B z) -
      fderiv ℝ (fieldTangent B) z (Moments.V B z)) =ᶠ[𝓝 x]
      fun z => cross (fieldTangent B z) (gradient (tangentLog B) z) +
        tangentLog B z • cross (fieldTangent B z) (gradient (logStrength B) z) +
        cross (fieldTangent B z) (fderiv ℝ (curvatureDefect B) z (fieldTangent B z)) -
        fderiv ℝ (fieldTangent B) z (cross (fieldTangent B z) (curvatureDefect B z)) := by
    filter_upwards [hE.isOpen.mem_nhds hxU] with z hz
    exact bracket_eq hE hz
  exact (hsum.congr he).fderiv_eq

end Setting

end QS.ZeroMoment
