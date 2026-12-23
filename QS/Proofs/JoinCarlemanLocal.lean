module

public import QS.Proofs.JoinCarlemanBase
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
/-! Integration and localization for `NonzeroPairingJoin`. A single compact cutoff multiplies the
total flux. On the support of its derivative the shifted exponential is ≤ 1 or the flux
vanishes. On the inner ball the fourth Taylor term gives an s-independent lower bound. -/

public section

noncomputable section

namespace QS.JoinCarleman

open Filter Topology
open scoped ContDiff

open MeasureTheory Metric

variable {V U : Field} {x o : E3} {φ r : Scalar}

private theorem integral_dir {f : Scalar} (h : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : E3) :
    Integrable (fun y => fderiv ℝ f y v) ∧ (∫ y, fderiv ℝ f y v) = 0 := by
  have hi : Integrable (fun y => fderiv ℝ f y v) :=
    ((h.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  refine ⟨hi, ?_⟩
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1 : ℝ)) (g := f) (v := v)
    (by simp) (by simpa using hi) (by simpa using h.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun y _ => h.differentiable (by simp) y)
  simpa using he

private theorem integral_div (h : ContDiff ℝ 1 V) (hc : HasCompactSupport V) :
    Integrable (divergence V) ∧ (∫ y, divergence V y) = 0 := by
  have hi (i : Fin 3) : Integrable (fun y => partialDeriv V y i i) ∧
      (∫ y, partialDeriv V y i i) = 0 := by
    have h' : ContDiff ℝ 1 (fun y => V y i) := contDiff_euclidean.1 h i
    have h'c := hc.comp_left (g := fun v : E3 => v i) (by simp)
    have a := integral_dir h' h'c (e i)
    simp only [partialDeriv, e, fderiv_component (h.differentiable (by simp) _)] at a ⊢
    exact a
  unfold divergence
  refine ⟨integrable_finsetSum _ fun i _ => (hi i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (hi i).1]
  exact Finset.sum_eq_zero fun i _ => (hi i).2

private def shift (χ : ContDiffBump o) (φ : Scalar) (y : E3) : ℝ := 2 * φ y + χ.rIn ^ 2

private def localFlux (χ : ContDiffBump o) (φ : Scalar) (s : ℝ) (V : Field) (y : E3) :=
  (χ y * Real.exp (shift χ φ y * s⁻¹)) • V y

private theorem localFlux_smooth (χ : ContDiffBump o) (s : ℝ)
    (hφ : ∀ y ∈ tsupport χ, ContDiffAt ℝ 1 φ y)
    (hV : ∀ y ∈ tsupport χ, ContDiffAt ℝ 1 V y) :
    ContDiff ℝ 1 (localFlux χ φ s V) ∧ HasCompactSupport (localFlux χ φ s V) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, ?_⟩
  · by_cases hy : y ∈ tsupport χ
    · have hf : ContDiffAt ℝ 1 (shift χ φ) y :=
        (contDiffAt_const.mul (hφ _ hy)).add contDiffAt_const
      exact (χ.contDiffAt.mul (hf.mul contDiffAt_const).exp).smul (hV _ hy)
    · have he : localFlux χ φ s V =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
        simp [localFlux, hz]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (χ.hasCompactSupport.mul_right (f' := fun y =>
      Real.exp (shift χ φ y * s⁻¹))).smul_right

private theorem localFlux_eq (χ : ContDiffBump o) {s : ℝ} (hs : 0 < s)
    (hφ : DifferentiableAt ℝ φ x) (hV : DifferentiableAt ℝ V x) :
    s * divergence (localFlux χ φ s V) x =
      χ x * Real.exp (shift χ φ x * s⁻¹) * wd φ s V x +
        s * (Real.exp (shift χ φ x * s⁻¹) * fderiv ℝ (χ : Scalar) x (V x)) := by
  have hχ := (χ.contDiff (n := 1)).differentiable (by simp) x
  have hF : HasFDerivAt (fun y => Real.exp (shift χ φ y * s⁻¹))
      (Real.exp (shift χ φ x * s⁻¹) • (s⁻¹ • ((2 : ℝ) • fderiv ℝ φ x))) x :=
    (((hφ.hasFDerivAt.const_mul (2 : ℝ)).add_const _).mul_const _).exp
  have hd : DifferentiableAt ℝ (fun y => χ y * Real.exp (shift χ φ y * s⁻¹)) x :=
    hχ.mul hF.differentiableAt
  unfold localFlux
  rw [divergence_smul hd hV, fderiv_fun_mul hχ hF.differentiableAt, hF.fderiv]
  simp only [wd, add_apply, smul_apply, smul_eq_mul]
  field_simp
  ring

private theorem exp_four {s t : ℝ} (hs : 0 < s) :
    max t 0 ^ 4 / 24 ≤ Real.exp (t * s⁻¹) * s ^ 4 := by
  rcases le_total t 0 with ht|ht
  · rw [max_eq_right ht, zero_pow (by decide : 4 ≠ 0), zero_div]
    positivity
  rw [max_eq_left ht]
  have h := Real.pow_div_factorial_le_exp (t * s⁻¹) (by positivity) 4
  norm_num [Nat.factorial] at h
  convert mul_le_mul_of_nonneg_right h (sq_nonneg (s ^ 2)) using 1 <;> field_simp

private theorem error_bound (χ : ContDiffBump o) {s M : ℝ} (hs : 0 < s) (hm : 0 ≤ M)
    (hv : ‖V x‖ ≤ M) (hz : r x < 0 → V x = 0)
    (hφ : 0 ≤ r x → φ x ≤ -‖x - o‖ ^ 2) :
    -(Real.exp (shift χ φ x * s⁻¹) * fderiv ℝ (χ : Scalar) x (V x)) ≤
    M * ‖fderiv ℝ (χ : Scalar) x‖ := by
  have hn : 0 ≤ M * ‖fderiv ℝ (χ : Scalar) x‖ := by positivity
  by_cases h : x ∈ ball o χ.rIn
  · have he : (χ : Scalar) =ᶠ[𝓝 x] fun _ => 1 := χ.eventuallyEq_one_of_mem_ball h
    simp [he.fderiv_eq]
  rcases lt_or_ge (r x) 0 with hr|hr
  · simpa [hz hr] using hn
  have he : Real.exp (shift χ φ x * s⁻¹) ≤ 1 := by
    apply Real.exp_le_one_iff.2
    apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
    rw [mem_ball_iff_norm, not_lt] at h
    unfold shift
    linarith [hφ hr, pow_le_pow_left₀ χ.rIn_pos.le h 2, sq_nonneg χ.rIn]
  rw [← mul_neg]
  refine (mul_le_mul_of_nonneg_left (neg_le_abs _) (Real.exp_pos _).le).trans ?_
  refine (mul_le_of_le_one_left (abs_nonneg _) he).trans ?_
  rw [← Real.norm_eq_abs, mul_comm M]
  exact ((fderiv ℝ (χ : Scalar) x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

private def test (χ : ContDiffBump o) (φ : Scalar) (U : Field) (x : E3) :=
  χ x * (max (shift χ φ x) 0 ^ 4 / 24) * ‖U x‖ ^ 2

private theorem test_continuous (χ : ContDiffBump o)
    (hφ : ∀ y ∈ tsupport χ, ContDiffAt ℝ 1 φ y)
    (hU : ∀ y ∈ tsupport χ, ContinuousAt U y) :
    Continuous (test χ φ U) ∧ HasCompactSupport (test χ φ U) := by
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_, ?_⟩
  · by_cases hx : x ∈ tsupport χ
    · have hs : ContinuousAt (shift χ φ) x :=
        (continuousAt_const.mul (hφ x hx).continuousAt).add continuousAt_const
      exact (χ.continuous.continuousAt.mul
        (((hs.max continuousAt_const).pow 4).div_const _)).mul ((hU x hx).norm.pow 2)
    · have he : test χ φ U =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
        simp [test, hy]
      exact continuousAt_const.congr he.symm
  · exact (χ.hasCompactSupport.mul_right (f' := fun x =>
      max (shift χ φ x) 0 ^ 4 / 24)).mul_right (f' := fun x => ‖U x‖ ^ 2)

private theorem integrate (χ : ContDiffBump o) {s M : ℝ} (hs : 0 < s) (hm : 0 ≤ M)
    (hφ : ∀ y ∈ tsupport χ, ContDiffAt ℝ 1 φ y)
    (hU : ∀ y ∈ tsupport χ, ContinuousAt U y)
    (hV : ∀ y ∈ tsupport χ, ContDiffAt ℝ 1 V y)
    (hv : ∀ y ∈ tsupport χ, ‖V y‖ ≤ M)
    (hz : ∀ y ∈ tsupport χ, r y < 0 → V y = 0)
    (hn : ∀ y ∈ tsupport χ, 0 ≤ r y → φ y ≤ -‖y - o‖ ^ 2)
    (hg : ∀ y ∈ tsupport χ, s ^ 4 * ‖U y‖ ^ 2 ≤ wd φ s V y) :
    (∫ y, test χ φ U y) ≤ s * M * ∫ y, ‖fderiv ℝ (χ : Scalar) y‖ := by
  obtain ⟨h₁, h₂⟩ := localFlux_smooth χ s hφ hV
  obtain ⟨hi, he⟩ := integral_div h₁ h₂
  obtain ⟨hc, ht⟩ := test_continuous χ hφ hU
  have hd : Integrable (fun y => ‖fderiv ℝ (χ : Scalar) y‖) :=
    ((χ.contDiff (n := 1)).continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport
      (χ.hasCompactSupport.fderiv ℝ).norm
  calc
    _ ≤ ∫ y, s * divergence (localFlux χ φ s V) y + s * M * ‖fderiv ℝ (χ : Scalar) y‖ := by
      apply integral_mono (hc.integrable_of_hasCompactSupport ht)
        ((hi.const_mul s).add (hd.const_mul (s * M)))
      intro y
      by_cases hy : y ∈ tsupport χ
      · have e := error_bound χ hs hm (hv y hy) (hz y hy) (hn y hy)
        have a := mul_le_mul_of_nonneg_left (exp_four (t := shift χ φ y) hs)
          (χ.nonneg' y)
        have b := mul_le_mul_of_nonneg_right a (sq_nonneg ‖U y‖)
        have c := mul_le_mul_of_nonneg_left (hg y hy)
          (mul_nonneg (χ.nonneg' y) (Real.exp_pos (shift χ φ y * s⁻¹)).le)
        change test χ φ U y ≤ s * divergence (localFlux χ φ s V) y + _
        rw [localFlux_eq χ hs ((hφ y hy).differentiableAt (by simp))
          ((hV y hy).differentiableAt (by simp))]
        unfold test
        linarith only [b, c, mul_le_mul_of_nonneg_left e hs.le]
      · have hχ := notMem_tsupport_iff_eventuallyEq.1 hy
        have h0 : localFlux χ φ s V =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [hχ] with z hz
          simp [localFlux, hz]
        simp [test, hχ.eq_of_nhds, h0.fderiv_eq, divergence, partialDeriv,
          hχ.fderiv_eq]
    _ = _ := by
      rw [integral_add (hi.const_mul s) (hd.const_mul (s * M)), integral_const_mul,
        integral_const_mul, he, mul_zero, zero_add]

/-- Conclude local vanishing from a total flux bound. The strict side is used
only for negative labels. The phase bound includes the zero level. -/
theorem localize {W : Set E3} (hW : IsOpen W) (ho : o ∈ W)
    (hU : ContDiffOn ℝ ∞ U W) (hφ : ContDiffOn ℝ ∞ φ W)
    (hφo : φ o = 0) (hn : ∀ᶠ x in 𝓝 o, 0 ≤ r x → φ x ≤ -‖x - o‖ ^ 2)
    (hg : Gain r φ o (fun s x => s ^ 4 * ‖U x‖ ^ 2)) :
    ∀ᶠ x in 𝓝 o, U x = 0 := by
  obtain ⟨V, hV, hg⟩ := hg
  let M := ‖V 0 o‖ + 1
  have hm : 0 ≤ M := by unfold M; positivity
  have hv : ∀ᶠ p : ℝ × E3 in 𝓝 (0, o), ‖V p.1 p.2‖ < M :=
    hV.cont.norm.eventually (gt_mem_nhds (by unfold M; dsimp; linarith))
  obtain ⟨S, hS, O, hO, hSO⟩ := mem_nhds_prod_iff.1 (hg.and hv)
  have ha := (eventually_mem_set.2 hO).and (((eventually_mem_set.2 (hW.mem_nhds ho)).and hn).and
    (hV.smooth.and hV.zero))
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.1 ha
  let χ : ContDiffBump o := ⟨R/2, R, half_pos hR, half_lt_self hR⟩
  have hb (y : E3) (hy : y ∈ tsupport χ) : y ∈ closedBall o R := by
    rwa [χ.tsupport_eq] at hy
  have hφ' (y : E3) (hy : y ∈ tsupport χ) : ContDiffAt ℝ 1 φ y :=
    (hφ.contDiffAt (hW.mem_nhds (hball (hb y hy)).2.1.1)).of_le (by simp)
  have hU' (y : E3) (hy : y ∈ tsupport χ) : ContinuousAt U y :=
    hU.continuousOn.continuousAt (hW.mem_nhds (hball (hb y hy)).2.1.1)
  have hi : (∫ y, test χ φ U y) ≤ 0 := by
    let I := ∫ y, ‖fderiv ℝ (χ : Scalar) y‖
    have ht : Tendsto (fun s : ℝ => s * M * I) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (h.mul_const M).mul_const I
    refine ge_of_tendsto ht ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hS, self_mem_nhdsWithin] with s hs hs'
    have he (y : E3) (hy : y ∈ tsupport χ) : (s, y) ∈ S ×ˢ O :=
      ⟨hs, (hball (hb y hy)).1⟩
    exact integrate (V := V s) (r := r) χ hs' hm hφ' hU'
      (fun y hy => (hball (hb y hy)).2.2.1 s)
      (fun y hy => (hSO (he y hy)).2.le)
      (fun y hy h => (hball (hb y hy)).2.2.2 h s)
      (fun y hy => (hball (hb y hy)).2.1.2)
      (fun y hy => (hSO (he y hy)).1 hs')
  obtain ⟨hc, hk⟩ := test_continuous χ hφ' hU'
  have hp : 0 ≤ test χ φ U := by
    intro y
    change 0 ≤ test χ φ U y
    have := χ.nonneg' y
    unfold test
    positivity
  have hs : ContinuousAt (shift χ φ) o :=
    (continuousAt_const.mul (hφ.continuousOn.continuousAt (hW.mem_nhds ho))).add continuousAt_const
  have hs0 : 0 < shift χ φ o := by
    simp only [shift, hφo, mul_zero, zero_add]
    exact pow_pos χ.rIn_pos _
  filter_upwards [χ.eventuallyEq_one, hs.eventually (lt_mem_nhds hs0)] with y hy hsy
  by_contra hne
  apply (not_lt_of_ge hi)
  apply hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hk hp (x := y)
  have hy' : χ y = 1 := hy
  have hpos : 0 < shift χ φ y := hsy
  unfold test
  rw [hy', max_eq_left hpos.le]
  positivity

end QS.JoinCarleman
