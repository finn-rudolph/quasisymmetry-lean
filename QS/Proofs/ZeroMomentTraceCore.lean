module

public import QS.Proofs.ZeroMomentCore
public import QS.Proofs.ZeroMomentTraceField
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.AxialStrengthAxis
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.ZeroMomentFields
import QS.Proofs.ZeroMomentFrenet
import QS.Proofs.ZeroMomentFrame
import QS.Proofs.ZeroMomentBracket
import QS.Proofs.ZeroMomentBracketCubic
import QS.Proofs.ZeroMomentBracketIdentity
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.LinearCombination

/-! The trace identity at a core point.

At `x = η l` on the unit-strength core, with the Frenet frame `(T, N, L)` of `η` at `l`,
`β = D_B B` (`fieldAccel`) and `ζ = ⟨β, B⟩ = BF/2`:
* `fderiv_fderiv_accel_field`: `D²ζ(x) = 0`, since `BF` is cubic (`PrimitiveRanks`).
* `fderiv_field_tangent`: `DB·T = kN`; with `fderiv_field_normal`, `fderiv_field_binormal`
  this is the whole matrix of `DB(x)` in the frame, and `frame_sums` evaluates
  `tr (DB)²`, `|DB|²` and `Σ ⟨DB DB u, DB u⟩ = -3k²x`.
* `Vlambda_param`: `Vλ = k (⟨D²B(L, N), L⟩ - ⟨D²B(L, L), N⟩)`, from `λF = ⟨curl B, B⟩`,
  `curl B = λB` and `dF(L) = 0` on `Γ`.
* `inner_fieldAccel_laplacian`: `⟨β, ΔB⟩ = -Vλ`, from `d(div B) = 0`, the symmetry of `Dβ`
  (`β = ∇(F/2 + p)`) and of `D²B`.
* `laplacian_accel_field`: exact on `U`, `Σ_u D²ζ(u, u) = d(tr (DB)² + Σ_u |DB u|²)(B) +
  2 Σ_u ⟨DB DB u, DB u⟩ + ⟨β, ΔB⟩` in any fixed frame.
* `fderiv_trace_param`: the sum over the frame of `D²ζ(x)(u, u) = 0` gives
  `d(tr (DB)² + Σ_u |DB u|²)(B) = 6k²x + Vλ`, where the first part comes from the third-order
  symmetry `⟨D²β(u, u), B⟩ = ⟨D²β(B, u), u⟩` and `tr Dβ = tr (DB)²`. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff Topology
open Set Filter

/-- `tr (DB)²`. -/
@[expose] noncomputable def traceSq (B : E3 → E3) (z : E3) : ℝ :=
  traceCLM ((fderiv ℝ B z).comp (fderiv ℝ B z))

/-- `Σ_u |DB u|²` over the fixed frame `(t, n, t × n)`. -/
@[expose] noncomputable def frobFrame (B : E3 → E3) (t n : E3) (z : E3) : ℝ :=
  inner ℝ (fderiv ℝ B z t) (fderiv ℝ B z t) + inner ℝ (fderiv ℝ B z n) (fderiv ℝ B z n) +
    inner ℝ (fderiv ℝ B z (cross t n)) (fderiv ℝ B z (cross t n))

/-- The three frame sums for a map with the matrix of `DB` on the core. -/
theorem frame_sums (M : E3 →L[ℝ] E3) {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : inner ℝ t n = 0) {k x τ c : ℝ} (hT : M t = k • n)
    (hN : M n = k • t + (-x) • n + c • cross t n)
    (hL : M (cross t n) = (-τ) • n + x • cross t n) :
    inner ℝ (M (M t)) t + inner ℝ (M (M n)) n + inner ℝ (M (M (cross t n))) (cross t n) =
        2 * k ^ 2 + 2 * x ^ 2 - 2 * τ * c ∧
    inner ℝ (M t) (M t) + inner ℝ (M n) (M n) + inner ℝ (M (cross t n)) (M (cross t n)) =
        2 * k ^ 2 + 2 * x ^ 2 + τ ^ 2 + c ^ 2 ∧
    inner ℝ (M (M t)) (M t) + inner ℝ (M (M n)) (M n) +
        inner ℝ (M (M (cross t n))) (M (cross t n)) = -3 * k ^ 2 * x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := frame_table ht hn htn
  simp only [hT, hN, hL, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  refine ⟨by ring, by ring, by ring⟩

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {A₀ Ψ₀ σ : ℝ}

/-- An exact identity on `U`: the frame sum of the second derivative of `ζ = ⟨β, B⟩ = BF/2`,
`β = D_B B`, is
`Σ_u D²ζ(u, u) = d(tr (DB)²)(B) + d(Σ_u |DB u|²)(B) + 2 Σ_u ⟨DB DB u, DB u⟩ + ⟨β, Σ_u D²B(u, u)⟩`
for any fixed oriented orthonormal frame `(t, n, t × n)`. It uses only `β = ∇(F/2 + p)`
(third-order symmetry), `Dβ u = D²B(u, B) + DB DB u` and `tr Dβ = tr (DB)²` (`div B = 0`).
Both sides are smooth functions of `z` on `U`, so the identity can be differentiated. -/
theorem laplacian_accel_field (hE : IsEquilibrium U B p) {z : E3} (hz : z ∈ U) {t n : E3}
    (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) :
    fderiv ℝ (fderiv ℝ (fun y => inner ℝ (fieldAccel B y) (B y))) z t t +
        fderiv ℝ (fderiv ℝ (fun y => inner ℝ (fieldAccel B y) (B y))) z n n +
        fderiv ℝ (fderiv ℝ (fun y => inner ℝ (fieldAccel B y) (B y))) z (cross t n) (cross t n) =
      fderiv ℝ (traceSq B) z (B z) + fderiv ℝ (frobFrame B t n) z (B z) +
        2 * (inner ℝ (fderiv ℝ B z (fderiv ℝ B z t)) (fderiv ℝ B z t) +
          inner ℝ (fderiv ℝ B z (fderiv ℝ B z n)) (fderiv ℝ B z n) +
          inner ℝ (fderiv ℝ B z (fderiv ℝ B z (cross t n))) (fderiv ℝ B z (cross t n))) +
        inner ℝ (fieldAccel B z) (fderiv ℝ (fderiv ℝ B) z t t + fderiv ℝ (fderiv ℝ B) z n n +
          fderiv ℝ (fderiv ℝ B) z (cross t n) (cross t n)) := by
  have hBz : ContDiffAt ℝ ∞ B z := contDiffAt_of_on hE hE.field_smooth hz
  have hsym := hBz.isSymmSndFDerivAt (by simp)
  have hdD : DifferentiableAt ℝ (fderiv ℝ B) z :=
    (hBz.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hβz : ContDiffAt ℝ ∞ (fieldAccel B) z := contDiffAt_of_on hE (contDiffOn_fieldAccel hE) hz
  have hdβ : DifferentiableAt ℝ (fderiv ℝ (fieldAccel B)) z :=
    (hβz.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  -- `D²ζ(u, u)` expanded
  have hz2 : ∀ u : E3,
      fderiv ℝ (fderiv ℝ (fun y => inner ℝ (fieldAccel B y) (B y))) z u u =
        inner ℝ (fderiv ℝ (fderiv ℝ (fieldAccel B)) z u u) (B z) +
        inner ℝ (fderiv ℝ (fieldAccel B) z u) (fderiv ℝ B z u) +
        inner ℝ (fderiv ℝ (fieldAccel B) z u) (fderiv ℝ B z u) +
        inner ℝ (fieldAccel B z) (fderiv ℝ (fderiv ℝ B) z u u) :=
    fun u => fderiv_fderiv_inner (hβz.of_le (by simp)) (hBz.of_le (by simp)) u u
  -- third-order symmetry
  have hsβ : ∀ᶠ y in 𝓝 z, ∀ a c : E3,
      inner ℝ (fderiv ℝ (fieldAccel B) y a) c = inner ℝ (fderiv ℝ (fieldAccel B) y c) a := by
    filter_upwards [hE.isOpen.mem_nhds hz] with y hy
    exact inner_fderiv_fieldAccel_symm hE hy
  have h3 : ∀ u : E3, inner ℝ (fderiv ℝ (fderiv ℝ (fieldAccel B)) z u u) (B z) =
      inner ℝ (fderiv ℝ (fderiv ℝ (fieldAccel B)) z (B z) u) u :=
    fun u => inner_fderiv_fderiv_symm hβz hsβ u (B z)
  -- the first part is `d(tr (DB)²)(B)`
  have hA : inner ℝ (fderiv ℝ (fderiv ℝ (fieldAccel B)) z (B z) t) t +
      inner ℝ (fderiv ℝ (fderiv ℝ (fieldAccel B)) z (B z) n) n +
      inner ℝ (fderiv ℝ (fderiv ℝ (fieldAccel B)) z (B z) (cross t n)) (cross t n) =
        fderiv ℝ (traceSq B) z (B z) := by
    rw [← traceCLM_frame ht hn htn]
    have he : (fun y => traceCLM (fderiv ℝ (fieldAccel B) y)) =ᶠ[𝓝 z] traceSq B := by
      filter_upwards [hE.isOpen.mem_nhds hz] with y hy
      exact traceCLM_fderiv_fieldAccel hE hy
    have hd : HasFDerivAt (fun y => traceCLM (fderiv ℝ (fieldAccel B) y))
        (traceCLM.comp (fderiv ℝ (fderiv ℝ (fieldAccel B)) z)) z :=
      traceCLM.hasFDerivAt.comp z hdβ.hasFDerivAt
    rw [← he.fderiv_eq, hd.fderiv]
    rfl
  -- `Dβ u = D²B(B, u) + DB(DB u)`
  have hB : ∀ u : E3, inner ℝ (fderiv ℝ (fieldAccel B) z u) (fderiv ℝ B z u) =
      inner ℝ (fderiv ℝ (fderiv ℝ B) z (B z) u) (fderiv ℝ B z u) +
        inner ℝ (fderiv ℝ B z (fderiv ℝ B z u)) (fderiv ℝ B z u) := by
    intro u
    rw [fderiv_fieldAccel_apply hE hz, inner_add_left, hsym u (B z)]
  -- the derivative of `Σ_u |DB u|²`
  have hdu : ∀ u : E3, DifferentiableAt ℝ (fun y => fderiv ℝ B y u) z :=
    fun u => differentiableAt_apply_const hdD u
  have hP : ∀ u : E3, fderiv ℝ (fun y => inner ℝ (fderiv ℝ B y u) (fderiv ℝ B y u)) z (B z) =
      2 * inner ℝ (fderiv ℝ (fderiv ℝ B) z (B z) u) (fderiv ℝ B z u) := by
    intro u
    rw [fderiv_inner_apply ℝ (hdu u) (hdu u), fderiv_apply_const hdD,
      real_inner_comm (fderiv ℝ B z u)]
    ring
  have hP2 : fderiv ℝ (frobFrame B t n) z (B z) =
      2 * inner ℝ (fderiv ℝ (fderiv ℝ B) z (B z) t) (fderiv ℝ B z t) +
        2 * inner ℝ (fderiv ℝ (fderiv ℝ B) z (B z) n) (fderiv ℝ B z n) +
        2 * inner ℝ (fderiv ℝ (fderiv ℝ B) z (B z) (cross t n)) (fderiv ℝ B z (cross t n)) := by
    have hi : ∀ u : E3,
        DifferentiableAt ℝ (fun y => inner ℝ (fderiv ℝ B y u) (fderiv ℝ B y u)) z :=
      fun u => (hdu u).inner ℝ (hdu u)
    unfold frobFrame
    rw [fderiv_fun_add ((hi _).fun_add (hi _)) (hi _), fderiv_fun_add (hi _) (hi _), add_apply,
      add_apply, hP, hP, hP]
  rw [hz2, hz2, hz2, h3, h3, h3, hB, hB, hB, ← hA, hP2, inner_add_right, inner_add_right]
  ring

namespace Setting

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ)
include H

/-- `ζ = ⟨D_B B, B⟩ = BF/2` has zero second derivative on the core since `BF` is cubic by
`PrimitiveRanks`. -/
theorem fderiv_fderiv_accel_field {x : E3} (hx : x ∈ Γ) :
    fderiv ℝ (fderiv ℝ (fun z => inner ℝ (fieldAccel B z) (B z))) x = 0 := by
  have hE := H.equilibrium
  have hest := H.zeroRank.estimates
  dsimp only at hest
  obtain ⟨W, hWo, hΓW, hWU, C, hC, hb⟩ := hest
  have hζ : ContDiffOn ℝ ∞ (fun z => inner ℝ (fieldAccel B z) (B z)) U :=
    (contDiffOn_fieldAccel hE).inner ℝ hE.field_smooth
  refine cubic_fderiv_fderiv hE.isOpen (H.subset hx) hζ (hWo.mem_nhds (hΓW hx)) hC.le
    fun y hy => ?_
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
  rw [inner_fieldAccel_field hE (hWU hy), abs_div, abs_two]
  linarith

end Setting

section Core

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
  (hη : IsAxisParam Γ B η P)
include H hη

/-- `DB·T = kN` on the core. -/
theorem fderiv_field_tangent (l : ℝ) :
    fderiv ℝ B (η l) (deriv η l) = Frenet.curvature η l • Frenet.normal η l := by
  have hE := H.equilibrium
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  have hx := hη.mem l
  have hB := hE.differentiableAt_field (H.subset hx)
  have h0 := hE.nonzero _ (H.subset hx)
  have hκ := Axial.fieldCurvature_eq_general hB h0
  have hF : strengthSq B (η l) = 1 := H.unit _ hx
  have hBB : inner ℝ (B (η l)) (fderiv ℝ B (η l) (B (η l))) = 0 := by
    rw [H.inner_field_fderiv hx, fieldCurvature_eq_normal H hη, ← hη.velocity l,
      real_inner_smul_left, real_inner_comm, Frenet3.inner_tangent_normal hs hu hk l, mul_zero]
  rw [hF, hBB, inv_one, one_smul, one_pow, mul_zero, zero_smul, sub_zero] at hκ
  rw [hη.velocity l, ← hκ, fieldCurvature_eq_normal H hη]

variable {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam)
include hlam

/-- The three frame sums of `DB` on the core. -/
theorem frame_sums_param (l : ℝ) :
    inner ℝ (fderiv ℝ B (η l) (fderiv ℝ B (η l) (deriv η l))) (deriv η l) +
        inner ℝ (fderiv ℝ B (η l) (fderiv ℝ B (η l) (Frenet.normal η l))) (Frenet.normal η l) +
        inner ℝ (fderiv ℝ B (η l) (fderiv ℝ B (η l) (Frenet.binormal η l)))
          (Frenet.binormal η l) =
        2 * Frenet.curvature η l ^ 2 + 2 * xf η l ^ 2 -
          2 * Frenet.torsion η l * (lam - Frenet.torsion η l) ∧
    inner ℝ (fderiv ℝ B (η l) (deriv η l)) (fderiv ℝ B (η l) (deriv η l)) +
        inner ℝ (fderiv ℝ B (η l) (Frenet.normal η l)) (fderiv ℝ B (η l) (Frenet.normal η l)) +
        inner ℝ (fderiv ℝ B (η l) (Frenet.binormal η l))
          (fderiv ℝ B (η l) (Frenet.binormal η l)) =
        2 * Frenet.curvature η l ^ 2 + 2 * xf η l ^ 2 + Frenet.torsion η l ^ 2 +
          (lam - Frenet.torsion η l) ^ 2 ∧
    inner ℝ (fderiv ℝ B (η l) (fderiv ℝ B (η l) (deriv η l))) (fderiv ℝ B (η l) (deriv η l)) +
        inner ℝ (fderiv ℝ B (η l) (fderiv ℝ B (η l) (Frenet.normal η l)))
          (fderiv ℝ B (η l) (Frenet.normal η l)) +
        inner ℝ (fderiv ℝ B (η l) (fderiv ℝ B (η l) (Frenet.binormal η l)))
          (fderiv ℝ B (η l) (Frenet.binormal η l)) =
      -3 * Frenet.curvature η l ^ 2 * xf η l := by
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  have hN := fderiv_field_normal H hη hlam l
  have hL := fderiv_field_binormal H hη hlam l
  rw [Frenet3.binormal_eq] at hN hL ⊢
  exact frame_sums (fderiv ℝ B (η l)) (hu l) (Frenet3.norm_normal hk l)
    (Frenet3.inner_tangent_normal hs hu hk l) (fderiv_field_tangent H hη l) hN hL

omit hlam in
/-- `Vλ = k (⟨D²B(L, N), L⟩ - ⟨D²B(L, L), N⟩)` on the core. -/
theorem Vlambda_param (l : ℝ) :
    Moments.Vlambda B (η l) = Frenet.curvature η l *
      (inner ℝ (fderiv ℝ (fderiv ℝ B) (η l) (Frenet.binormal η l) (Frenet.normal η l))
          (Frenet.binormal η l) -
        inner ℝ (fderiv ℝ (fderiv ℝ B) (η l) (Frenet.binormal η l) (Frenet.binormal η l))
          (Frenet.normal η l)) := by
  have hE := H.equilibrium
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  have hx := hη.mem l
  have hxU := H.subset hx
  have hBz : ContDiffAt ℝ ∞ B (η l) := contDiffAt_of_on hE hE.field_smooth hxU
  have hdD : DifferentiableAt ℝ (fderiv ℝ B) (η l) :=
    (hBz.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hB : DifferentiableAt ℝ B (η l) := hE.differentiableAt_field hxU
  have hlamd : DifferentiableAt ℝ (parallelCurrentCoeff B) (η l) :=
    (contDiffAt_of_on hE hE.contDiffOn_parallelCurrentCoeff hxU).differentiableAt (by simp)
  have hF : DifferentiableAt ℝ (strengthSq B) (η l) :=
    (contDiffAt_of_on hE hE.contDiffOn_strengthSq hxU).differentiableAt (by simp)
  -- `λF = ⟨curl B, B⟩`
  have hg := (hasFDerivAt_curl hdD).inner ℝ hB.hasFDerivAt
  have heq : (fun z => inner ℝ (curl B z) (B z)) =ᶠ[𝓝 (η l)]
      fun z => parallelCurrentCoeff B z * strengthSq B z := by
    filter_upwards [hE.isOpen.mem_nhds hxU] with z hz
    unfold parallelCurrentCoeff
    rw [div_mul_cancel₀ _ (hE.strengthSq_pos hz).ne']
  have hprod := (hlamd.hasFDerivAt.mul hF.hasFDerivAt).congr_of_eventuallyEq heq
  have huniq := congrArg (fun L : E3 →L[ℝ] ℝ => L (Frenet.binormal η l)) (hprod.unique hg)
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply] at huniq
  -- values on the core
  have hF1 : strengthSq B (η l) = 1 := H.unit _ hx
  have hFb : fderiv ℝ (strengthSq B) (η l) (Frenet.binormal η l) = 0 := by
    rw [H.fderiv_strength hx, fieldCurvature_eq_normal H hη, real_inner_smul_left,
      Frenet3.inner_normal_binormal, mul_zero, mul_zero]
  have hgp : gradient p (η l) = 0 := by
    simp [gradient, H.core.axial.pressure_critical (η l) hx]
  have hcurl : curl B (η l) = parallelCurrentCoeff B (η l) • B (η l) := by
    rw [hE.curl_eq hxU, hgp, cross_zero_right, smul_zero, add_zero]
  have hcb : inner ℝ (curl B (η l)) (fderiv ℝ B (η l) (Frenet.binormal η l)) = 0 := by
    rw [hcurl, real_inner_smul_left, H.inner_field_fderiv hx, fieldCurvature_eq_normal H hη,
      real_inner_smul_left, Frenet3.inner_normal_binormal, mul_zero, mul_zero]
  have hframe := inner_curlCLM_frame (Frenet3.norm_normal hk l)
    (Frenet3.inner_tangent_normal hs hu hk l)
    (fderiv ℝ (fderiv ℝ B) (η l) (Frenet.binormal η l))
  rw [← Frenet3.binormal_eq, hη.velocity l] at hframe
  rw [hF1, hFb, hcb, hframe] at huniq
  -- `Vλ = dλ(kL)`
  show fderiv ℝ (parallelCurrentCoeff B) (η l) (Moments.V B (η l)) = _
  rw [V_eq H hη, map_smul, smul_eq_mul]
  congr 1
  linarith

omit hlam in
/-- `⟨D_B B, ΔB⟩ = -Vλ` on the core, with `ΔB = Σ_u D²B(u, u)` over the frame. -/
theorem inner_fieldAccel_laplacian (l : ℝ) :
    inner ℝ (fieldAccel B (η l))
        (fderiv ℝ (fderiv ℝ B) (η l) (deriv η l) (deriv η l) +
          fderiv ℝ (fderiv ℝ B) (η l) (Frenet.normal η l) (Frenet.normal η l) +
          fderiv ℝ (fderiv ℝ B) (η l) (Frenet.binormal η l) (Frenet.binormal η l)) =
      -Moments.Vlambda B (η l) := by
  have hE := H.equilibrium
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  have hx := hη.mem l
  have hxU := H.subset hx
  have hBz : ContDiffAt ℝ ∞ B (η l) := contDiffAt_of_on hE hE.field_smooth hxU
  have hsym := hBz.isSymmSndFDerivAt (by simp)
  have ht := hu l
  have hn := Frenet3.norm_normal hk l
  have htn := Frenet3.inner_tangent_normal hs hu hk l
  have hvel : B (η l) = deriv η l := (hη.velocity l).symm
  have hT := fderiv_field_tangent H hη l
  have hβ : fieldAccel B (η l) = Frenet.curvature η l • Frenet.normal η l := by
    show fderiv ℝ B (η l) (B (η l)) = _
    rw [hvel, hT]
  -- `d(div B)(N) = 0`
  have hdiv := traceCLM_fderiv_divergence_free hE hxU (Frenet.normal η l)
  rw [traceCLM_frame ht hn htn, ← Frenet3.binormal_eq] at hdiv
  -- `⟨D²B(T, T), N⟩ = ⟨D²B(N, T), T⟩` from the symmetry of `Dβ`
  have hβs := inner_fderiv_fieldAccel_symm hE hxU (deriv η l) (Frenet.normal η l)
  rw [fderiv_fieldAccel_apply hE hxU, fderiv_fieldAccel_apply hE hxU, hvel] at hβs
  have h1 : inner ℝ (fderiv ℝ B (η l) (fderiv ℝ B (η l) (deriv η l))) (Frenet.normal η l) =
      Frenet.curvature η l *
        inner ℝ (fderiv ℝ B (η l) (Frenet.normal η l)) (Frenet.normal η l) := by
    rw [hT, map_smul, real_inner_smul_left]
  have h2 : inner ℝ (fderiv ℝ B (η l) (fderiv ℝ B (η l) (Frenet.normal η l))) (deriv η l) =
      Frenet.curvature η l *
        inner ℝ (fderiv ℝ B (η l) (Frenet.normal η l)) (Frenet.normal η l) := by
    have h := H.inner_field_fderiv hx (fderiv ℝ B (η l) (Frenet.normal η l))
    rw [fieldCurvature_eq_normal H hη, real_inner_smul_left, hvel, real_inner_comm] at h
    rw [h, real_inner_comm]
  rw [inner_add_left, inner_add_left, h1, h2] at hβs
  -- `Vλ`
  rw [Vlambda_param H hη l, hβ, real_inner_smul_left, inner_add_right, inner_add_right]
  have e1 := hsym (Frenet.normal η l) (deriv η l)
  have e2 := hsym (Frenet.normal η l) (Frenet.binormal η l)
  rw [e1, e2] at hdiv
  rw [e1] at hβs
  have c1 := real_inner_comm (fderiv ℝ (fderiv ℝ B) (η l) (deriv η l) (deriv η l))
    (Frenet.normal η l)
  have c2 := real_inner_comm (fderiv ℝ (fderiv ℝ B) (η l) (Frenet.normal η l)
    (Frenet.normal η l)) (Frenet.normal η l)
  have c3 := real_inner_comm (fderiv ℝ (fderiv ℝ B) (η l) (Frenet.binormal η l)
    (Frenet.binormal η l)) (Frenet.normal η l)
  linear_combination Frenet.curvature η l * c1 + Frenet.curvature η l * c2 +
    Frenet.curvature η l * c3 + Frenet.curvature η l * hβs + Frenet.curvature η l * hdiv

/-- The frame sum of `D²ζ(x)(u, u) = 0` for `ζ = ⟨D_B B, B⟩`:
`d(tr (DB)²)(B) + d(Σ_u |DB u|²)(B) = 6k²x + Vλ` at `x = η l`. -/
theorem fderiv_trace_param (l : ℝ) :
    fderiv ℝ (traceSq B) (η l) (B (η l)) +
        fderiv ℝ (frobFrame B (deriv η l) (Frenet.normal η l)) (η l) (B (η l)) =
      6 * Frenet.curvature η l ^ 2 * xf η l + Moments.Vlambda B (η l) := by
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  have hx := hη.mem l
  have h := laplacian_accel_field H.equilibrium (H.subset hx) (hu l) (Frenet3.norm_normal hk l)
    (Frenet3.inner_tangent_normal hs hu hk l)
  rw [H.fderiv_fderiv_accel_field hx] at h
  simp only [zero_apply] at h
  rw [← Frenet3.binormal_eq, (frame_sums_param H hη hlam l).2.2,
    inner_fieldAccel_laplacian H hη l] at h
  linarith

end Core

end QS.ZeroMoment
