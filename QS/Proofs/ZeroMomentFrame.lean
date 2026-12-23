module

public import QS.Proofs.ZeroMomentCore
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import QS.Proofs.AxialStrengthAxis
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.ZeroMomentFields
import QS.Proofs.ZeroMomentFrenet
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The transverse derivative of `B` on the core in the Frenet frame. For a one-turn magnetic
parametrization `η` of the unit-strength core, with `k, N, L, τ` its Frenet data, `x = k'/k`
and `λ₀` the core value of `λ`:
`⟨DB N, N⟩ = -x`, `⟨DB N, L⟩ = λ₀ - τ`, `⟨DB L, N⟩ = -τ`, `⟨DB L, L⟩ = x`.

* The `NN` and `LN` entries: symmetry of the Hessian of `F = |B|²` at a core point in the
  directions `B` and `N` (resp. `L`). Along `η`, `dF(N) = 2k` and `dF(L) = 0` since
  `∇F = 2 D_T T` on `Γ` (`AxialStrength`); across, `d(BF) = 0` on `Γ` by the cubic estimate of
  `PrimitiveRanks`.
* The `LL` entry from `div B = 0` (`trace_frame`), the `NL` entry from `curl B · B = λ₀`
  (`curl_frame`), both frame-invariant linear algebra.

On the core, `B = T` and `dF = 2 d log |B|` since `|B| = 1`. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff Topology
open Set Filter

/-! ### Linear algebra in an oriented orthonormal frame -/


/-- The completeness relations `Σₐ aᵢ aⱼ = δᵢⱼ` of an orthonormal frame `(T, N, T × N)`. -/
theorem frame_complete {T N : E3} (hT : ‖T‖ = 1) (hN : ‖N‖ = 1) (hTN : inner ℝ T N = 0)
    (i j : Fin 3) :
    T j * T i + N j * N i + cross T N j * cross T N i =
      (EuclideanSpace.single j (1 : ℝ) : E3) i := by
  have h := congrArg (fun v : E3 => v i) (eq_frame_sum hT hN hTN (EuclideanSpace.single j 1))
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_left,
    map_one, one_mul] at h
  linarith

/-- The trace of a linear map in an orthonormal frame `(T, N, T × N)`. -/
theorem trace_frame (D : E3 →L[ℝ] E3) {T N : E3} (hT : ‖T‖ = 1) (hN : ‖N‖ = 1)
    (hTN : inner ℝ T N = 0) :
    inner ℝ (D T) T + inner ℝ (D N) N + inner ℝ (D (cross T N)) (cross T N) =
      D (EuclideanSpace.single 0 1) 0 + D (EuclideanSpace.single 1 1) 1 +
        D (EuclideanSpace.single 2 1) 2 := by
  have k00 := frame_complete hT hN hTN 0 0
  have k01 := frame_complete hT hN hTN 0 1
  have k02 := frame_complete hT hN hTN 0 2
  have k10 := frame_complete hT hN hTN 1 0
  have k11 := frame_complete hT hN hTN 1 1
  have k12 := frame_complete hT hN hTN 1 2
  have k20 := frame_complete hT hN hTN 2 0
  have k21 := frame_complete hT hN hTN 2 1
  have k22 := frame_complete hT hN hTN 2 2
  simp at k00 k01 k02 k10 k11 k12 k20 k21 k22
  set L := cross T N
  have eT := E3.endo_apply_eq D T
  have eN := E3.endo_apply_eq D N
  have eL := E3.endo_apply_eq D L
  rw [inner_eq_sum3, inner_eq_sum3, inner_eq_sum3, eT 0, eT 1, eT 2, eN 0, eN 1, eN 2, eL 0,
    eL 1, eL 2]
  linear_combination
    D (EuclideanSpace.single 0 1) 0 * k00 + D (EuclideanSpace.single 1 1) 0 * k01 +
    D (EuclideanSpace.single 2 1) 0 * k02 + D (EuclideanSpace.single 0 1) 1 * k10 +
    D (EuclideanSpace.single 1 1) 1 * k11 + D (EuclideanSpace.single 2 1) 1 * k12 +
    D (EuclideanSpace.single 0 1) 2 * k20 + D (EuclideanSpace.single 1 1) 2 * k21 +
    D (EuclideanSpace.single 2 1) 2 * k22

/-- The axial component of the curl of a linear map in an oriented orthonormal frame. -/
theorem curl_frame (D : E3 →L[ℝ] E3) {T N : E3} (hN : ‖N‖ = 1) (hTN : inner ℝ T N = 0) :
    (D (EuclideanSpace.single 1 1) 2 - D (EuclideanSpace.single 2 1) 1) * T 0 +
        (D (EuclideanSpace.single 2 1) 0 - D (EuclideanSpace.single 0 1) 2) * T 1 +
        (D (EuclideanSpace.single 0 1) 1 - D (EuclideanSpace.single 1 1) 0) * T 2 =
      inner ℝ (D N) (cross T N) - inner ℝ (D (cross T N)) N := by
  have hT' : T = cross N (cross T N) := by
    rw [cross_cross_eq, real_inner_self_eq_norm_sq, hN, real_inner_comm, hTN]
    simp
  set L := cross T N
  have t0 := congrArg (fun v : E3 => v 0) hT'
  have t1 := congrArg (fun v : E3 => v 1) hT'
  have t2 := congrArg (fun v : E3 => v 2) hT'
  simp only [cross_coord0, cross_coord1, cross_coord2] at t0 t1 t2
  have eN := E3.endo_apply_eq D N
  have eL := E3.endo_apply_eq D L
  rw [inner_eq_sum3, inner_eq_sum3, eN 0, eN 1, eN 2, eL 0, eL 1, eL 2, t0, t1, t2]
  ring

/-! ### Zero derivatives from the cubic estimates of `PrimitiveRanks` -/

/-- A function bounded by `C‖y - x‖³` near `x` has zero derivative at `x`. -/
theorem hasFDerivAt_zero_of_cubic {f : E3 → ℝ} {x : E3} {W : Set E3} (hW : W ∈ 𝓝 x) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ y ∈ W, |f y| ≤ C * ‖y - x‖ ^ 3) :
    HasFDerivAt f (0 : E3 →L[ℝ] ℝ) x := by
  have hfx : f x = 0 := by
    have := hb x (mem_of_mem_nhds hW)
    simp only [sub_self, norm_zero] at this
    norm_num at this
    exact this
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hW' : {h : E3 | x + h ∈ W} ∈ 𝓝 (0 : E3) := by
    have hc : Continuous (fun h : E3 => x + h) := continuous_const.add continuous_id
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hW)
  have hδ : 0 < min 1 (ε / (C + 1)) := lt_min one_pos (div_pos hε (by linarith))
  filter_upwards [hW', Metric.ball_mem_nhds (0 : E3) hδ] with h hh hball
  rw [mem_ball_zero_iff] at hball
  have h1 := hb _ hh
  simp only [add_sub_cancel_left] at h1
  simp only [hfx, sub_zero, ContinuousLinearMap.zero_apply, Real.norm_eq_abs]
  set n := ‖h‖ with hn_def
  have hn : 0 ≤ n := norm_nonneg h
  have hn1 : n ≤ 1 := (lt_of_lt_of_le hball (min_le_left _ _)).le
  have hn2 : n ≤ ε / (C + 1) := (lt_of_lt_of_le hball (min_le_right _ _)).le
  have hCn : C * n ≤ ε := by
    have h2 : (C + 1) * n ≤ ε := by
      rw [le_div_iff₀ (by linarith)] at hn2
      linarith
    nlinarith
  have hn3 : n ^ 3 ≤ n ^ 2 := pow_le_pow_of_le_one hn hn1 (by norm_num)
  have h3 : C * n ^ 3 ≤ ε * n := by
    have : C * n ^ 3 ≤ C * n ^ 2 := mul_le_mul_of_nonneg_left hn3 hC
    have h4 : C * n ^ 2 = (C * n) * n := by ring
    have h5 : (C * n) * n ≤ ε * n := mul_le_mul_of_nonneg_right hCn hn
    linarith
  linarith

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {A₀ Ψ₀ σ : ℝ}

namespace Setting

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ)
include H

/-- `d(Bλ) = 0` and `d(BF) = 0` on the core. -/
theorem fderiv_transport_eq_zero {x : E3} (hx : x ∈ Γ) :
    fderiv ℝ (magneticDerivative B (parallelCurrentCoeff B)) x = 0 ∧
      fderiv ℝ (magneticDerivative B (strengthSq B)) x = 0 := by
  have hest := H.zeroRank.estimates
  dsimp only at hest
  obtain ⟨W, hWo, hΓW, -, C, hC, hb⟩ := hest
  have key : ∀ y ∈ W, |magneticDerivative B (parallelCurrentCoeff B) y| ≤ C * ‖y - x‖ ^ 3 ∧
      |magneticDerivative B (strengthSq B) y| ≤ C * ‖y - x‖ ^ 3 := by
    intro y hy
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
  exact ⟨(hasFDerivAt_zero_of_cubic (hWo.mem_nhds (hΓW hx)) hC.le
      (fun y hy => (key y hy).1)).fderiv,
    (hasFDerivAt_zero_of_cubic (hWo.mem_nhds (hΓW hx)) hC.le (fun y hy => (key y hy).2)).fderiv⟩

/-- `d(Bλ) = 0` on the core. -/
theorem fderiv_transport_current {x : E3} (hx : x ∈ Γ) :
    fderiv ℝ (magneticDerivative B (parallelCurrentCoeff B)) x = 0 :=
  (H.fderiv_transport_eq_zero hx).1

/-- `dF(v) = 2⟨D_T T, v⟩` on the unit-strength core. -/
theorem fderiv_strength {x : E3} (hx : x ∈ Γ) (v : E3) :
    fderiv ℝ (strengthSq B) x v = 2 * inner ℝ (fieldCurvature B x) v := by
  have h3 := fderiv_eq_inner_gradient (strengthSq B) x v
  rw [H.core.axial.gradient_eq x hx, real_inner_smul_left] at h3
  linarith

/-- `⟨B, DB·v⟩ = ⟨D_T T, v⟩` on the unit-strength core. -/
theorem inner_field_fderiv {x : E3} (hx : x ∈ Γ) (v : E3) :
    inner ℝ (B x) (fderiv ℝ B x v) = inner ℝ (fieldCurvature B x) v := by
  have hd := H.equilibrium.differentiableAt_field (H.subset hx)
  have h1 := Axial.fderiv_strengthSq_apply hd v
  have h3 := H.fderiv_strength hx v
  linarith

end Setting

section Frame

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
  (hη : IsAxisParam Γ B η P)
include H hη

theorem fieldCurvature_eq_normal (l : ℝ) :
    fieldCurvature B (η l) = Frenet.curvature η l • Frenet.normal η l := by
  rw [← hη.deriv_deriv H.equilibrium H.subset H.unit, Frenet3.deriv_deriv_eq (H.curvature_pos hη)]

theorem inner_tangent_fderiv (l : ℝ) (v : E3) :
    inner ℝ (deriv η l) (fderiv ℝ B (η l) v) =
      Frenet.curvature η l * inner ℝ (Frenet.normal η l) v := by
  rw [hη.velocity, H.inner_field_fderiv (hη.mem l), fieldCurvature_eq_normal H hη,
    real_inner_smul_left]

/-- `dF(v) = 2k⟨N, v⟩` along the core. -/
theorem fderiv_strength_param (l : ℝ) (v : E3) :
    fderiv ℝ (strengthSq B) (η l) v = 2 * (Frenet.curvature η l * inner ℝ (Frenet.normal η l) v) := by
  rw [H.fderiv_strength (hη.mem l), fieldCurvature_eq_normal H hη, real_inner_smul_left]

/-- Hessian symmetry of `F` at a core point in the directions `B` and a moving vector `X`:
`2k⟨N, DB·X⟩ = -(d/dl)(dF(X)) + dF(X')`. -/
theorem hessian_strength {X : ℝ → E3} {X' : E3} {l : ℝ} (hX : HasDerivAt X X' l)
    {g' : ℝ} (hg : HasDerivAt (fun t => fderiv ℝ (strengthSq B) (η t) (X t)) g' l) :
    fderiv ℝ (strengthSq B) (η l) (fderiv ℝ B (η l) (X l)) =
      -(g' - fderiv ℝ (strengthSq B) (η l) X') := by
  have hE := H.equilibrium
  have hx := hη.mem l
  have hU := hE.isOpen.mem_nhds (H.subset hx)
  have hF : ContDiffAt ℝ ∞ (strengthSq B) (η l) := hE.contDiffOn_strengthSq.contDiffAt hU
  have hdf : DifferentiableAt ℝ (fderiv ℝ (strengthSq B)) (η l) :=
    (hF.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hBd : DifferentiableAt ℝ B (η l) := hE.differentiableAt_field (H.subset hx)
  -- across: d(BF)(X) = 0
  have h0 := (H.fderiv_transport_eq_zero hx).2
  change fderiv ℝ (fun z => fderiv ℝ (strengthSq B) z (B z)) (η l) = 0 at h0
  rw [fderiv_clm_apply hdf hBd] at h0
  have hacross := congrArg (fun L : E3 →L[ℝ] ℝ => L (X l)) h0
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply] at hacross
  -- along: the derivative of `dF(η t)(X t)`
  have h1 := hdf.hasFDerivAt.comp_hasDerivAt l (hη.hasDerivAt l)
  have h2 := h1.clm_apply hX
  have halong := hg.unique h2
  try simp only [Function.comp_apply] at halong
  rw [hF.isSymmSndFDerivAt (by simp) (B (η l)) (X l)] at halong
  linarith

variable {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam)
include hlam

/-- The transverse derivative of `B` on the core in the Frenet frame. -/
theorem frame_core (l : ℝ) :
    inner ℝ (fderiv ℝ B (η l) (Frenet.normal η l)) (Frenet.normal η l) = -xf η l ∧
    inner ℝ (fderiv ℝ B (η l) (Frenet.normal η l)) (Frenet.binormal η l) =
      lam - Frenet.torsion η l ∧
    inner ℝ (fderiv ℝ B (η l) (Frenet.binormal η l)) (Frenet.normal η l) =
      -Frenet.torsion η l ∧
    inner ℝ (fderiv ℝ B (η l) (Frenet.binormal η l)) (Frenet.binormal η l) = xf η l := by
  have hE := H.equilibrium
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  have hx := hη.mem l
  set k := Frenet.curvature η with hk_def
  set N := Frenet.normal η with hN_def
  set L := Frenet.binormal η with hL_def
  set τ := Frenet.torsion η with hτ_def
  set D := fderiv ℝ B (η l) with hD_def
  have hNN : ∀ t, inner ℝ (N t) (N t) = 1 := fun t => by
    rw [real_inner_self_eq_norm_sq, Frenet3.norm_normal hk t, one_pow]
  have hNL : ∀ t, inner ℝ (N t) (L t) = 0 := Frenet3.inner_normal_binormal
  have hNT : ∀ t, inner ℝ (N t) (deriv η t) = 0 := fun t => by
    rw [real_inner_comm]
    exact Frenet3.inner_tangent_normal hs hu hk t
  have hkd : HasDerivAt k (deriv k l) l :=
    ((contDiff_curvature hs hk).differentiable (by simp) l).hasDerivAt
  -- the `NN` entry
  have hNNe : inner ℝ (D (N l)) (N l) = -xf η l := by
    have hg : HasDerivAt (fun t => fderiv ℝ (strengthSq B) (η t) (N t)) (2 * deriv k l) l := by
      have : (fun t => fderiv ℝ (strengthSq B) (η t) (N t)) = fun t => 2 * k t := funext fun t => by
        rw [fderiv_strength_param H hη, hNN, mul_one]
      rw [this]
      exact hkd.const_mul 2
    have h := hessian_strength H hη (Frenet3.hasDerivAt_normal hs hu hk l) hg
    rw [fderiv_strength_param H hη, fderiv_strength_param H hη, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, hNT, hNL, real_inner_comm] at h
    have h2 : k l * inner ℝ (D (N l)) (N l) = -deriv k l := by linarith
    have hx' : xf η l = deriv k l / k l := rfl
    rw [hx']
    field_simp [(hk l).ne']
    linarith
  -- the `LN` entry
  have hLNe : inner ℝ (D (L l)) (N l) = -τ l := by
    have hg : HasDerivAt (fun t => fderiv ℝ (strengthSq B) (η t) (L t)) 0 l := by
      have : (fun t => fderiv ℝ (strengthSq B) (η t) (L t)) = fun _ => 0 := funext fun t => by
        rw [fderiv_strength_param H hη, hNL, mul_zero, mul_zero]
      rw [this]
      exact hasDerivAt_const l 0
    have h := hessian_strength H hη (Frenet3.hasDerivAt_binormal hs hu hk l) hg
    rw [fderiv_strength_param H hη, fderiv_strength_param H hη, real_inner_smul_right, hNN,
      real_inner_comm] at h
    have hk0 := (hk l).ne'
    have : k l * (inner ℝ (D (L l)) (N l) + τ l) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hk0
    linarith
  -- the trace: `div B = 0`
  have hTT : inner ℝ (D (deriv η l)) (deriv η l) = 0 := by
    rw [real_inner_comm, inner_tangent_fderiv H hη, hNT, mul_zero]
  have htr := trace_frame D (hu l) (Frenet3.norm_normal hk l) (Frenet3.inner_tangent_normal hs hu hk l)
  have hdiv := hE.solenoidal _ (H.subset hx)
  rw [divergence_eq_sum3] at hdiv
  simp only [partialDeriv] at hdiv
  rw [← hD_def] at hdiv
  rw [← Frenet3.binormal_eq, hTT, hdiv] at htr
  -- the curl: `⟨curl B, B⟩ = λ₀`
  have hcurl := curl_frame D (Frenet3.norm_normal hk l) (Frenet3.inner_tangent_normal hs hu hk l)
  rw [← Frenet3.binormal_eq] at hcurl
  have hlam' := hlam _ hx
  unfold parallelCurrentCoeff at hlam'
  rw [H.unit _ hx, div_one, inner_eq_sum3, curl_apply_zero, curl_apply_one, curl_apply_two] at hlam'
  simp only [partialDeriv] at hlam'
  rw [← hD_def, ← hη.velocity l] at hlam'
  refine ⟨hNNe, ?_, hLNe, ?_⟩
  · linarith
  · linarith

end Frame

end QS.ZeroMoment
