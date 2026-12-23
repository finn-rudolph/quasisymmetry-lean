module

public import QS.Proofs.ZeroMomentCore
public import QS.Proofs.ZeroMomentTraceCurl
public import QS.Proofs.ZeroMomentTraceField
public import QS.Proofs.ZeroMomentBracketCubic
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.AxialStrengthAxis
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.ZeroMomentFields
import QS.Proofs.ZeroMomentTraceCore
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The current identity for `⟨β, ΔB⟩`.

On an equilibrium `U`, with `β = D_B B`, `J = curl B = λB + G` and the pressure current
`G = F⁻¹ B × ∇p` (`pressureCurrent`), and `ΔB = Σ_u D²B(u, u)` over any oriented orthonormal
frame (`laplacianFrame`):
* `cross_field_fieldAccel`: `B × β = |B|³ V`, with `V = T × κ` of `PhysicalMoments`.
* `laplacianFrame_eq`: `ΔB = -curl curl B` (`div B = 0`), and `curl_curl_field`:
  `curl J = λ J + ∇λ × B + curl G`.
* `inner_fieldAccel_laplacianFrame`, exact on `U`:
  `⟨β, ΔB⟩ = -|B|³ Vλ - λ² ⟨β, B⟩ - λ ⟨β, G⟩ - ⟨β, curl G⟩`.
* `Setting.flat_accel_laplacianFrame`: on the core `⟨β, ΔB⟩ + |B|³ Vλ` vanishes with its first
  derivative, since `⟨β, B⟩ = BF/2` and `∇p` are cubic (`PrimitiveRanks`, `Setting.cubic_bound`,
  `Setting.flat_pressureCurrent`, `Setting.flat_accel_field`).
* `Setting.fderiv_inner_accel_laplacianFrame`: hence at `x ∈ Γ`, for every `v`,
  `d⟨β, ΔB⟩(v) = -d(|B|³ Vλ)(v) = -d(Vλ)(v) - 3 Vλ ⟨β, v⟩` (`|B| = 1`, `dF = 2⟨β, ·⟩` on `Γ`);
  `fderiv_inner_accel_laplacianFrame_param`: with `β = kN` at `η l`,
  `d⟨β, ΔB⟩(v) = -d(Vλ)(v) - 3k ⟨N, v⟩ Vλ`. Only the cubic bounds of `PrimitiveRanks` on `∇p`
  and `BF` and `|B| = 1` on `Γ` are used. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff Topology
open Set Filter

/-- The pressure part `G = F⁻¹ B × ∇p` of the current. -/
@[expose] noncomputable def pressureCurrent (B : E3 → E3) (p : E3 → ℝ) (z : E3) : E3 :=
  (strengthSq B z)⁻¹ • cross (B z) (gradient p z)

/-- `ΔB = Σ_u D²B(u, u)` over the frame `(t, n, t × n)`. -/
@[expose] noncomputable def laplacianFrame (B : E3 → E3) (t n : E3) (z : E3) : E3 :=
  fderiv ℝ (fderiv ℝ B) z t t + fderiv ℝ (fderiv ℝ B) z n n +
    fderiv ℝ (fderiv ℝ B) z (cross t n) (cross t n)

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {A₀ Ψ₀ σ : ℝ}

/-- `B × D_B B = |B|³ V`. -/
theorem cross_field_fieldAccel {z : E3} (hB : DifferentiableAt ℝ B z) (h0 : B z ≠ 0) :
    cross (B z) (fieldAccel B z) = (‖B z‖ * strengthSq B z) • Moments.V B z := by
  have hn : ‖B z‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hF : strengthSq B z ≠ 0 := by
    rw [strengthSq]
    exact pow_ne_zero 2 hn
  rw [Moments.V, Axial.fieldCurvature_eq_general hB h0, fieldTangent, cross_smul_left,
    cross_sub_right', cross_smul_right, cross_smul_right, cross_self_eq_zero, smul_zero,
    sub_zero, smul_smul, smul_smul,
    show ‖B z‖ * strengthSq B z * ‖B z‖⁻¹ * (strengthSq B z)⁻¹ = 1 by field_simp, one_smul]
  rfl

section Equilibrium

variable (hE : IsEquilibrium U B p)
include hE

theorem contDiffOn_curl : ContDiffOn ℝ ∞ (curl B) U := by
  rw [curl_eq_curlCLM]
  exact curlCLM.contDiff.comp_contDiffOn (hE.field_smooth.fderiv_of_isOpen hE.isOpen (by simp))

theorem contDiffOn_pressureCurrent : ContDiffOn ℝ ∞ (pressureCurrent B p) U := by
  refine ((contDiffOn_curl hE).sub
    (hE.contDiffOn_parallelCurrentCoeff.smul hE.field_smooth)).congr fun y hy => ?_
  change _ = curl B y - parallelCurrentCoeff B y • B y
  rw [hE.curl_eq hy, pressureCurrent, add_sub_cancel_left]

/-- `ΔB = -curl curl B`, from `div B = 0` and the symmetry of `D²B`. -/
theorem laplacianFrame_eq {z : E3} (hz : z ∈ U) {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : inner ℝ t n = 0) : laplacianFrame B t n z = -curl (curl B) z := by
  have hBz : ContDiffAt ℝ ∞ B z := contDiffAt_of_on hE hE.field_smooth hz
  have hsym := hBz.isSymmSndFDerivAt (by simp)
  have hdD : DifferentiableAt ℝ (fderiv ℝ B) z :=
    (hBz.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have e : curl (curl B) z = curlCLM (fderiv ℝ (curl B) z) := by rw [curl_eq_curlCLM (curl B)]
  rw [laplacianFrame, sum_frame_bilin_std _ ht hn htn, e, (hasFDerivAt_curl hdD).fderiv,
    curlCLM_comp_curlCLM _ (fun u v => hsym u v) (traceCLM_fderiv_divergence_free hE hz),
    neg_neg]

/-- `curl J = λ J + ∇λ × B + curl G`. -/
theorem curl_curl_field {z : E3} (hz : z ∈ U) :
    curl (curl B) z = parallelCurrentCoeff B z • curl B z +
      cross (gradient (parallelCurrentCoeff B) z) (B z) + curl (pressureCurrent B p) z := by
  have hJ : curl B =ᶠ[𝓝 z] fun y => parallelCurrentCoeff B y • B y + pressureCurrent B p y := by
    filter_upwards [hE.isOpen.mem_nhds hz] with y hy
    exact hE.curl_eq hy
  have hl : DifferentiableAt ℝ (parallelCurrentCoeff B) z :=
    (contDiffAt_of_on hE hE.contDiffOn_parallelCurrentCoeff hz).differentiableAt (by simp)
  have hB := hE.differentiableAt_field hz
  have hG : DifferentiableAt ℝ (pressureCurrent B p) z :=
    (contDiffAt_of_on hE (contDiffOn_pressureCurrent hE) hz).differentiableAt (by simp)
  rw [curl_congr hJ, curl_add (hl.fun_smul hB) hG, curl_smul hl hB]

/-- Exact on `U`: `⟨β, ΔB⟩ = -|B|³ Vλ - λ² ⟨β, B⟩ - λ ⟨β, G⟩ - ⟨β, curl G⟩`. -/
theorem inner_fieldAccel_laplacianFrame {z : E3} (hz : z ∈ U) {t n : E3} (ht : ‖t‖ = 1)
    (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) :
    inner ℝ (fieldAccel B z) (laplacianFrame B t n z) =
      -(‖B z‖ * strengthSq B z * Moments.Vlambda B z) -
        parallelCurrentCoeff B z ^ 2 * inner ℝ (fieldAccel B z) (B z) -
        parallelCurrentCoeff B z * inner ℝ (fieldAccel B z) (pressureCurrent B p z) -
        inner ℝ (fieldAccel B z) (curl (pressureCurrent B p) z) := by
  have hJz : curl B z = parallelCurrentCoeff B z • B z + pressureCurrent B p z := hE.curl_eq hz
  have h1 : inner ℝ (fieldAccel B z) (cross (gradient (parallelCurrentCoeff B) z) (B z)) =
      ‖B z‖ * strengthSq B z * Moments.Vlambda B z := by
    rw [real_inner_comm, inner_cross_eq,
      cross_field_fieldAccel (hE.differentiableAt_field hz) (hE.nonzero z hz), inner_smul_right,
      ← fderiv_eq_inner_gradient]
    rfl
  rw [laplacianFrame_eq hE hz ht hn htn, curl_curl_field hE hz, hJz]
  simp only [inner_neg_right, inner_add_right, inner_smul_right, h1]
  ring

end Equilibrium

theorem FlatTwo.neg' {h : E3 → ℝ} {x : E3} (hh : FlatTwo h x) : FlatTwo (fun z => -h z) x :=
  ⟨by simp [hh.zero], by
    have h1 := hh.hasFDerivAt.fun_neg
    rwa [neg_zero] at h1⟩

namespace Setting

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ)
include H

/-- The cubic bounds of `PrimitiveRanks` used here: `|∇p|`, `|BF|` are `O(|y - x|³)` near `x ∈ Γ`. -/
theorem cubic_bound {x : E3} (hx : x ∈ Γ) :
    ∃ W ∈ 𝓝 x, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ W, y ∈ U ∧ ‖fderiv ℝ p y‖ ≤ C * ‖y - x‖ ^ 3 ∧
      |magneticDerivative B (strengthSq B) y| ≤ C * ‖y - x‖ ^ 3 := by
  have hest := H.zeroRank.estimates
  dsimp only at hest
  obtain ⟨W, hWo, hΓW, hWU, C, hC, hb⟩ := hest
  refine ⟨W, hWo.mem_nhds (hΓW hx), C, hC.le, fun y hy => ⟨hWU hy, ?_⟩⟩
  have h := (hb y hy).2
  have hd : Metric.infDist y Γ ≤ ‖y - x‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hx
  have h0 : 0 ≤ Metric.infDist y Γ := Metric.infDist_nonneg
  have hp : Metric.infDist y Γ ^ 3 ≤ ‖y - x‖ ^ 3 := pow_le_pow_left₀ h0 hd 3
  have hp' := mul_le_mul_of_nonneg_left hp hC.le
  have h1 := norm_nonneg (fderiv ℝ Ψ y)
  have h2 := norm_nonneg (fderiv ℝ p y)
  have h3 := norm_nonneg (fderiv ℝ (angularPairing B K) y)
  have h4 := abs_nonneg (magneticDerivative B (strengthSq B) y)
  have h5 := abs_nonneg (magneticDerivative B (parallelCurrentCoeff B) y)
  have h6 := norm_nonneg (boozerField B y - (angularPairing B K y)⁻¹ • K y)
  constructor <;> linarith

/-- `G = F⁻¹ B × ∇p` vanishes with its first two derivatives on the core. -/
theorem flat_pressureCurrent {x : E3} (hx : x ∈ Γ) :
    FlatTwo (pressureCurrent B p) x ∧ FlatTwo (fderiv ℝ (pressureCurrent B p)) x := by
  have hE := H.equilibrium
  have hxU := H.subset hx
  obtain ⟨W, hW, C, hC, hb⟩ := H.cubic_bound hx
  have hBx : 1 / 2 < ‖B x‖ := by
    have h1 := H.unit x hx
    rw [strengthSq] at h1
    nlinarith [norm_nonneg (B x)]
  have hev : ∀ᶠ y in 𝓝 x, 1 / 2 < ‖B y‖ :=
    continuousAt_const.eventually_lt (hE.differentiableAt_field hxU).continuousAt.norm hBx
  refine cubic_vec hE.isOpen hxU (contDiffOn_pressureCurrent hE) (inter_mem hW hev)
    (C := 2 * C) (by positivity) fun y hy => ?_
  obtain ⟨-, hp, -⟩ := hb y hy.1
  have hBy : 1 / 2 < ‖B y‖ := hy.2
  have hpos : 0 < ‖B y‖ := by linarith
  have hcr := PrimitiveRank.norm_cross_le (B y) (gradient p y)
  rw [PrimitiveRank.norm_gradient_eq] at hcr
  have hinv : ‖B y‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hpos two_pos]
    linarith
  calc ‖pressureCurrent B p y‖ = ‖B y‖⁻¹ ^ 2 * ‖cross (B y) (gradient p y)‖ := by
        rw [pressureCurrent, norm_smul, strengthSq, norm_inv, norm_pow, norm_norm, inv_pow]
    _ ≤ ‖B y‖⁻¹ ^ 2 * (‖B y‖ * ‖fderiv ℝ p y‖) :=
        mul_le_mul_of_nonneg_left hcr (by positivity)
    _ = ‖B y‖⁻¹ * ‖fderiv ℝ p y‖ := by field_simp
    _ ≤ 2 * (C * ‖y - x‖ ^ 3) :=
        mul_le_mul hinv hp (norm_nonneg _) (by norm_num)
    _ = 2 * C * ‖y - x‖ ^ 3 := by ring

/-- `⟨β, B⟩ = BF/2` vanishes with its first derivative on the core. -/
theorem flat_accel_field {x : E3} (hx : x ∈ Γ) :
    FlatTwo (fun z => inner ℝ (fieldAccel B z) (B z)) x := by
  have hE := H.equilibrium
  obtain ⟨W, hW, C, hC, hb⟩ := H.cubic_bound hx
  refine (cubic_scalar hE.isOpen (H.subset hx)
    ((contDiffOn_fieldAccel hE).inner ℝ hE.field_smooth) hW hC fun y hy => ?_).1
  obtain ⟨hyU, -, hF⟩ := hb y hy
  rw [inner_fieldAccel_field hE hyU, abs_div, abs_two]
  have := abs_nonneg (magneticDerivative B (strengthSq B) y)
  have := norm_nonneg (y - x)
  have : 0 ≤ C * ‖y - x‖ ^ 3 := by positivity
  linarith

/-- On the core, `⟨β, ΔB⟩ + |B|³ Vλ` vanishes with its first derivative. -/
theorem flat_accel_laplacianFrame {x : E3} (hx : x ∈ Γ) {t n : E3} (ht : ‖t‖ = 1)
    (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) :
    FlatTwo (fun z => inner ℝ (fieldAccel B z) (laplacianFrame B t n z) +
      ‖B z‖ * strengthSq B z * Moments.Vlambda B z) x := by
  have hE := H.equilibrium
  have hxU := H.subset hx
  have hl : DifferentiableAt ℝ (parallelCurrentCoeff B) x :=
    (contDiffAt_of_on hE hE.contDiffOn_parallelCurrentCoeff hxU).differentiableAt (by simp)
  have hβ : DifferentiableAt ℝ (fieldAccel B) x :=
    (contDiffAt_of_on hE (contDiffOn_fieldAccel hE) hxU).differentiableAt (by simp)
  obtain ⟨hG, hDG⟩ := H.flat_pressureCurrent hx
  have hcG : FlatTwo (curl (pressureCurrent B p)) x := by
    rw [curl_eq_curlCLM]
    exact hDG.clm_comp curlCLM
  have h1 : FlatTwo (fun z => inner ℝ (fieldAccel B z) (B z) • parallelCurrentCoeff B z ^ 2) x :=
    (H.flat_accel_field hx).smul (hl.pow 2)
  have h2 : FlatTwo (fun z => inner ℝ (fieldAccel B z) (pressureCurrent B p z)) x := by
    exact hG.bilin_right (innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ) hβ
  have h3 : FlatTwo (fun z => inner ℝ (fieldAccel B z) (curl (pressureCurrent B p) z)) x := by
    exact hcG.bilin_right (innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ) hβ
  refine (((h1.add (h2.smul hl)).add h3).neg').congr ?_
  filter_upwards [hE.isOpen.mem_nhds hxU] with z hz
  rw [inner_fieldAccel_laplacianFrame hE hz ht hn htn]
  simp only [smul_eq_mul]
  ring

/-- At `x ∈ Γ`, for every `v`: `d⟨β, ΔB⟩(v) = -d(Vλ)(v) - 3 Vλ ⟨β, v⟩` (with `β = kN`). -/
theorem fderiv_inner_accel_laplacianFrame {x : E3} (hx : x ∈ Γ) {t n : E3} (ht : ‖t‖ = 1)
    (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) (v : E3) :
    fderiv ℝ (fun z => inner ℝ (fieldAccel B z) (laplacianFrame B t n z)) x v =
      -fderiv ℝ (Moments.Vlambda B) x v - 3 * Moments.Vlambda B x * inner ℝ (fieldAccel B x) v := by
  have hE := H.equilibrium
  have hxU := H.subset hx
  have hB := hE.differentiableAt_field hxU
  have hN : DifferentiableAt ℝ (fun z => ‖B z‖) x := hB.norm ℝ (hE.nonzero x hxU)
  have hF : DifferentiableAt ℝ (strengthSq B) x :=
    (contDiffAt_of_on hE hE.contDiffOn_strengthSq hxU).differentiableAt (by simp)
  have hF1 : strengthSq B x = 1 := H.unit x hx
  have hN1 : ‖B x‖ = 1 := by
    have h1 := hF1
    rw [strengthSq] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have hsq := hN.hasFDerivAt.fun_mul hN.hasFDerivAt
  have e : (fun z => ‖B z‖ * ‖B z‖) = strengthSq B := funext fun z => by simp [strengthSq, sq]
  rw [e] at hsq
  have hFv : fderiv ℝ (strengthSq B) x v = 2 * fderiv ℝ (fun z => ‖B z‖) x v := by
    rw [hsq.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hN1]
    ring
  have hβv : inner ℝ (fieldAccel B x) v = fderiv ℝ (strengthSq B) x v / 2 := by
    rw [inner_fieldAccel hE hxU v, H.core.axial.pressure_critical x hx,
      ContinuousLinearMap.zero_apply, add_zero]
  have hV : DifferentiableAt ℝ (Moments.Vlambda B) x :=
    H.differentiableAt_of_on (contDiffOn_Vlambda hE) hx
  have hR := (H.flat_accel_laplacianFrame hx ht hn htn).hasFDerivAt
  have h := hR.fun_sub ((hN.hasFDerivAt.fun_mul hF.hasFDerivAt).fun_mul hV.hasFDerivAt)
  have e2 : (fun z => inner ℝ (fieldAccel B z) (laplacianFrame B t n z)) =
      fun z => (inner ℝ (fieldAccel B z) (laplacianFrame B t n z) +
        ‖B z‖ * strengthSq B z * Moments.Vlambda B z) -
        ‖B z‖ * strengthSq B z * Moments.Vlambda B z := funext fun z => by ring
  rw [e2, h.fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, smul_eq_mul]
  rw [hN1, hF1, hβv, hFv]
  ring

end Setting

section Core

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
  (hη : IsAxisParam Γ B η P)
include H hη

/-- At `x = η l`: `d⟨β, ΔB⟩(v) = -d(Vλ)(v) - 3k ⟨N, v⟩ Vλ`. -/
theorem fderiv_inner_accel_laplacianFrame_param (l : ℝ) {t n : E3} (ht : ‖t‖ = 1)
    (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) (v : E3) :
    fderiv ℝ (fun z => inner ℝ (fieldAccel B z) (laplacianFrame B t n z)) (η l) v =
      -fderiv ℝ (Moments.Vlambda B) (η l) v - 3 * Moments.Vlambda B (η l) *
        (Frenet.curvature η l * inner ℝ (Frenet.normal η l) v) := by
  have hβ : fieldAccel B (η l) = Frenet.curvature η l • Frenet.normal η l := by
    rw [fieldAccel, ← hη.velocity l, fderiv_field_tangent H hη l]
  rw [H.fderiv_inner_accel_laplacianFrame (hη.mem l) ht hn htn v, hβ, real_inner_smul_left]

end Core

end QS.ZeroMoment
