module

public import QS.Defs.CoreAction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
import QS.Proofs.SingularDefectProjection
import QS.Proofs.SingularDefectTransfer
import QS.Proofs.CoreActionSlice
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Nilpotent.Basic

/-! The class of the jet induction: functions `h` on the solid cylinder `ℝ × D`, `2π`-periodic and
of zero mean in `v`, with `Dh(u)(1, V z) + 𝒜(z) h(u) = ρ(u)` and `𝒜(0)` nilpotent. The class
is closed under `h ↦ Dh`, with `𝒜₁(z) φ = 𝒜(z) ∘ φ + φ ∘ Â(z)`, `Â(z) w = (0, DV(z) w₂)` and
`ρ₁(u) = Dρ(u) - (w ↦ D𝒜(z)(w₂) h(u))`. -/

@[expose] public section

namespace QS.SingularDefect

open Set Filter Topology MeasureTheory
open scoped ContDiff

variable (V : ℝ × ℝ → ℝ × ℝ)

/-- The class of the jet induction. -/
structure TransportData {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (h : ℝ × ℝ × ℝ → F) (A : ℝ × ℝ → F →L[ℝ] F) (ρ : ℝ × ℝ × ℝ → F) : Prop where
  smooth : ContDiffOn ℝ ∞ h solidCover
  coeff : ContDiffOn ℝ ∞ A orbitDisk
  source : ContDiffOn ℝ ∞ ρ solidCover
  nil : IsNilpotent (A (0, 0))
  per : ∀ v : ℝ, ∀ z ∈ orbitDisk, h (v + 2 * Real.pi, z) = h (v, z)
  mean : ∀ z ∈ orbitDisk, ∫ v in (0 : ℝ)..2 * Real.pi, h (v, z) = 0
  eq : ∀ u ∈ solidCover, fderiv ℝ h u ((1 : ℝ), V u.2) + A u.2 (h u) = ρ u

/-- `Â(z) w = (0, DV(z) w₂)`, the derivative of the field `(1, V)`. -/
noncomputable def liftField (z : ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp
    ((fderiv ℝ V z).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Composition on the left. -/
noncomputable def leftComp :
    (F →L[ℝ] F) →L[ℝ] (((ℝ × ℝ × ℝ) →L[ℝ] F) →L[ℝ] ((ℝ × ℝ × ℝ) →L[ℝ] F)) :=
  ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℝ) F F

/-- Composition on the right. -/
noncomputable def rightComp :
    ((ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) →L[ℝ] (((ℝ × ℝ × ℝ) →L[ℝ] F) →L[ℝ] ((ℝ × ℝ × ℝ) →L[ℝ] F)) :=
  (ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) F).flip

omit [CompleteSpace F] in
theorem leftComp_apply (T : F →L[ℝ] F) (φ : (ℝ × ℝ × ℝ) →L[ℝ] F) :
    leftComp T φ = T.comp φ := rfl

omit [CompleteSpace F] in
theorem rightComp_apply (B : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) (φ : (ℝ × ℝ × ℝ) →L[ℝ] F) :
    rightComp B φ = φ.comp B := rfl

/-- The lifted coefficient `𝒜₁(z) φ = 𝒜(z) ∘ φ + φ ∘ Â(z)`. -/
noncomputable def liftCoeff (A : ℝ × ℝ → F →L[ℝ] F) (z : ℝ × ℝ) :
    ((ℝ × ℝ × ℝ) →L[ℝ] F) →L[ℝ] ((ℝ × ℝ × ℝ) →L[ℝ] F) :=
  leftComp (A z) + rightComp (liftField V z)

/-- `L ↦ (x ↦ (w ↦ L w₂ x))`. -/
noncomputable def sndFlip :
    ((ℝ × ℝ) →L[ℝ] F →L[ℝ] F) →L[ℝ] (F →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] F) :=
  ((ContinuousLinearMap.flipₗᵢ ℝ (ℝ × ℝ × ℝ) F F).toContinuousLinearEquiv :
      ((ℝ × ℝ × ℝ) →L[ℝ] F →L[ℝ] F) →L[ℝ] (F →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] F)).comp
    ((ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ) (F →L[ℝ] F)).flip
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

omit [CompleteSpace F] in
theorem sndFlip_apply (L : (ℝ × ℝ) →L[ℝ] F →L[ℝ] F) (x : F) (w : ℝ × ℝ × ℝ) :
    sndFlip L x w = L w.2 x := rfl

/-- The lifted source `ρ₁(u) = Dρ(u) - (w ↦ D𝒜(z)(w₂) h(u))`. -/
noncomputable def liftSource (A : ℝ × ℝ → F →L[ℝ] F) (h ρ : ℝ × ℝ × ℝ → F)
    (u : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] F :=
  fderiv ℝ ρ u - sndFlip (fderiv ℝ A u.2) (h u)

/-! ### Periodicity -/

section Periodic

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedAddCommGroup G] [NormedSpace ℝ G] in
theorem shift_eventuallyEq {f : ℝ × ℝ × ℝ → G}
    (hf : ∀ v : ℝ, ∀ z ∈ orbitDisk, f (v + 2 * Real.pi, z) = f (v, z)) {u : ℝ × ℝ × ℝ}
    (hu : u ∈ solidCover) :
    (fun w => f (w + (2 * Real.pi, (0 : ℝ), (0 : ℝ)))) =ᶠ[𝓝 u] f := by
  filter_upwards [CoreAction.isOpen_solidCover.mem_nhds hu] with w hw
  have e : w + (2 * Real.pi, (0 : ℝ), (0 : ℝ)) = (w.1 + 2 * Real.pi, w.2) := by
    ext <;> simp
  rw [e]
  exact hf w.1 w.2 hw

theorem iteratedFDeriv_shift {f : ℝ × ℝ × ℝ → G}
    (hf : ∀ v : ℝ, ∀ z ∈ orbitDisk, f (v + 2 * Real.pi, z) = f (v, z)) (m : ℕ) (v : ℝ)
    {z : ℝ × ℝ} (hz : z ∈ orbitDisk) :
    iteratedFDeriv ℝ m f (v + 2 * Real.pi, z) = iteratedFDeriv ℝ m f (v, z) := by
  have h := ((shift_eventuallyEq hf (u := (v, z)) hz).iteratedFDeriv ℝ m).eq_of_nhds
  rw [iteratedFDeriv_comp_add_right] at h
  rw [← h]
  congr 1
  ext <;> simp

theorem fderiv_shift {f : ℝ × ℝ × ℝ → G}
    (hf : ∀ v : ℝ, ∀ z ∈ orbitDisk, f (v + 2 * Real.pi, z) = f (v, z)) (v : ℝ)
    {z : ℝ × ℝ} (hz : z ∈ orbitDisk) :
    fderiv ℝ f (v + 2 * Real.pi, z) = fderiv ℝ f (v, z) := by
  have h := (shift_eventuallyEq hf (u := (v, z)) hz).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at h
  rw [← h]
  congr 1
  ext <;> simp

/-- The derivatives of a periodic smooth function are bounded on `ℝ × (closed half disk)`. -/
theorem periodic_jet_bound {f : ℝ × ℝ × ℝ → G} (hs : ContDiffOn ℝ ∞ f solidCover)
    (hf : ∀ v : ℝ, ∀ z ∈ orbitDisk, f (v + 2 * Real.pi, z) = f (v, z)) (m : ℕ) :
    ∃ C : ℝ, ∀ v : ℝ, ∀ z : ℝ × ℝ, ‖z‖ ≤ 1 / 2 → ‖iteratedFDeriv ℝ m f (v, z)‖ ≤ C := by
  have hc : ContinuousOn (fun u => ‖iteratedFDeriv ℝ m f u‖) periodBlock := by
    have h1 := hs.continuousOn_iteratedFDerivWithin (m := m) (by simp)
      CoreAction.isOpen_solidCover.uniqueDiffOn
    have h2 := h1.congr (iteratedFDerivWithin_of_isOpen m CoreAction.isOpen_solidCover).symm
    exact (h2.mono periodBlock_subset).norm
  obtain ⟨C, hC⟩ := isCompact_periodBlock.exists_bound_of_continuousOn hc
  refine ⟨C, fun v z hz => ?_⟩
  obtain ⟨k, τ, hτ, hτk⟩ := CoreAction.exists_reduce 0 v
  have hzD := mem_orbitDisk_of_norm_le hz
  have hp : Function.Periodic (fun t => iteratedFDeriv ℝ m f (t, z)) (2 * Real.pi) :=
    fun t => iteratedFDeriv_shift hf m t hzD
  have hblock : ((τ, z) : ℝ × ℝ × ℝ) ∈ periodBlock :=
    mem_periodBlock ⟨hτ.1, by linarith [hτ.2]⟩ hz
  have h1 := hC _ hblock
  rw [Real.norm_eq_abs, abs_norm] at h1
  rw [hτk, show iteratedFDeriv ℝ m f (τ + k * (2 * Real.pi), z) =
    iteratedFDeriv ℝ m f (τ, z) from hp.int_mul k τ]
  exact h1

end Periodic

/-! ### Zero mean of the derivative -/

theorem continuous_slice {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ × ℝ × ℝ → G} (hs : ContinuousOn f solidCover) {z : ℝ × ℝ} (hz : z ∈ orbitDisk) :
    Continuous fun v : ℝ => f (v, z) :=
  continuousOn_univ.1 (hs.comp (by fun_prop) fun _ _ => hz)

/-- The derivative of a smooth periodic function of zero mean has zero mean. -/
theorem mean_fderiv {h : ℝ × ℝ × ℝ → F} (hs : ContDiffOn ℝ ∞ h solidCover)
    (hper : ∀ v : ℝ, ∀ z ∈ orbitDisk, h (v + 2 * Real.pi, z) = h (v, z))
    (hmean : ∀ z ∈ orbitDisk, ∫ v in (0 : ℝ)..2 * Real.pi, h (v, z) = 0)
    {z : ℝ × ℝ} (hz : z ∈ orbitDisk) :
    ∫ v in (0 : ℝ)..2 * Real.pi, fderiv ℝ h (v, z) = 0 := by
  have hU := CoreAction.isOpen_solidCover
  have hDs : ContinuousOn (fderiv ℝ h) solidCover := hs.continuousOn_fderiv_of_isOpen hU (by simp)
  have hhd : ∀ u ∈ solidCover, HasFDerivAt h (fderiv ℝ h u) u := fun u hu =>
    ((hs.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hint : ∀ z' ∈ orbitDisk, IntervalIntegrable (fun v => fderiv ℝ h (v, z')) volume 0
      (2 * Real.pi) := fun z' hz' => (continuous_slice hDs hz').intervalIntegrable _ _
  -- the longitude direction
  have h1 : ∫ v in (0 : ℝ)..2 * Real.pi, fderiv ℝ h (v, z) ((1 : ℝ), (0 : ℝ × ℝ)) = 0 := by
    have hd : ∀ v ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun t => h (t, z))
        (fderiv ℝ h (v, z) ((1 : ℝ), (0 : ℝ × ℝ))) v := by
      intro v _
      have hin : HasDerivAt (fun t : ℝ => ((t, z) : ℝ × ℝ × ℝ)) ((1 : ℝ), (0 : ℝ × ℝ)) v := by
        simpa using (hasFDerivAt_prodMk_left (𝕜 := ℝ) v z).hasDerivAt
      exact (hhd (v, z) hz).comp_hasDerivAt v hin
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_slice (hDs.clm_apply continuousOn_const) hz).intervalIntegrable _ _)]
    have := hper 0 z hz
    simp only [zero_add] at this
    rw [this, sub_self]
  have hDs' : ContinuousOn (fun u => (fderiv ℝ h u).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))
      solidCover := hDs.clm_comp continuousOn_const
  -- the disk directions
  have h2 : ∫ v in (0 : ℝ)..2 * Real.pi,
      (fderiv ℝ h (v, z)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) = 0 := by
    have hD : IsOpen orbitDisk := isOpen_orbitDisk
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hD z hz
    have hsub : Metric.closedBall z (ε / 2) ⊆ orbitDisk :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    have hK : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Metric.closedBall z (ε / 2)) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    have hKs : Icc (0 : ℝ) (2 * Real.pi) ×ˢ Metric.closedBall z (ε / 2) ⊆ solidCover :=
      fun u hu => hsub hu.2
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hDs'.mono hKs)
    have hderiv := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := volume) (a := 0) (b := 2 * Real.pi) (bound := fun _ => C)
      (F := fun z' v => h (v, z'))
      (F' := fun z' v => (fderiv ℝ h (v, z')).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))
      (Metric.ball_mem_nhds z (half_pos hε)) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
    · have hzero : (fun z' => ∫ v in (0 : ℝ)..2 * Real.pi, h (v, z')) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hD.mem_nhds hz] with z' hz' using hmean z' hz'
      exact hderiv.unique ((hasFDerivAt_const (0 : F) z).congr_of_eventuallyEq hzero)
    · filter_upwards [hD.mem_nhds hz] with z' hz'
      exact (continuous_slice hs.continuousOn hz').aestronglyMeasurable
    · exact (continuous_slice hs.continuousOn hz).intervalIntegrable _ _
    · exact (continuous_slice hDs' hz).aestronglyMeasurable
    · refine Eventually.of_forall fun t ht z' hz' => ?_
      rw [uIoc_of_le (by positivity)] at ht
      exact hC (t, z') ⟨Ioc_subset_Icc_self ht, Metric.ball_subset_closedBall hz'⟩
    · refine Eventually.of_forall fun t _ z' hz' => ?_
      have hz'' : z' ∈ orbitDisk := hball (Metric.ball_subset_ball (by linarith) hz')
      exact (hhd (t, z') hz'').comp z' (hasFDerivAt_prodMk_right t z')
  set L₀ := ∫ v in (0 : ℝ)..2 * Real.pi, fderiv ℝ h (v, z) with hL₀
  have hinr : L₀.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) = 0 := by
    have hc := ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ × ℝ) F).flip
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))).intervalIntegral_comp_comm (hint z hz)
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] at hc
    rw [hL₀, ← hc, h2]
  have hw : ∀ w : ℝ × ℝ × ℝ,
      w = w.1 • ((1 : ℝ), (0 : ℝ × ℝ)) + ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) w.2 := by
    intro w; ext <;> simp
  refine ContinuousLinearMap.ext fun w => ?_
  rw [hw w, map_add, map_smul, hL₀, ContinuousLinearMap.intervalIntegral_apply (hint z hz), h1,
    smul_zero, zero_add, ← hL₀, ← ContinuousLinearMap.comp_apply, hinr]
  simp

/-! ### The lifted equation, coefficient and source -/

theorem minSmoothness_two_le_infty : minSmoothness ℝ 2 ≤ ∞ := by
  simp [minSmoothness_of_isRCLikeNormedField]

omit [CompleteSpace F] in
/-- **The equation for the derivative**: differentiate the equation of `h` and use the symmetry
of the second derivative. -/
theorem eq_fderiv (hV : ContDiffOn ℝ ∞ V orbitDisk) {h ρ : ℝ × ℝ × ℝ → F}
    {A : ℝ × ℝ → F →L[ℝ] F} (hs : ContDiffOn ℝ ∞ h solidCover) (hA : ContDiffOn ℝ ∞ A orbitDisk)
    (heq : ∀ u ∈ solidCover, fderiv ℝ h u ((1 : ℝ), V u.2) + A u.2 (h u) = ρ u)
    {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) :
    fderiv ℝ (fderiv ℝ h) u ((1 : ℝ), V u.2) + liftCoeff V A u.2 (fderiv ℝ h u) =
      liftSource A h ρ u := by
  have hU := CoreAction.isOpen_solidCover
  have hD : IsOpen orbitDisk := isOpen_orbitDisk
  have hnhds := hU.mem_nhds hu
  have hz : u.2 ∈ orbitDisk := hu
  have hhc : ContDiffAt ℝ ∞ h u := hs.contDiffAt hnhds
  have hh : HasFDerivAt h (fderiv ℝ h u) u := (hhc.differentiableAt (by simp)).hasFDerivAt
  have hDh : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) u) u :=
    ((hhc.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hVd : HasFDerivAt V (fderiv ℝ V u.2) u.2 :=
    ((hV.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hAd : HasFDerivAt A (fderiv ℝ A u.2) u.2 :=
    ((hA.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hc : HasFDerivAt (fun w : ℝ × ℝ × ℝ => ((1 : ℝ), V w.2)) (liftField V u.2) u := by
    have := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) u).prodMk (hVd.comp u hasFDerivAt_snd)
    have e : liftField V u.2 = (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod
        ((fderiv ℝ V u.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) := by
      refine ContinuousLinearMap.ext fun w => ?_
      simp [liftField]
    rw [e]
    exact this
  have h3 := (hDh.clm_apply hc).add ((hAd.comp u hasFDerivAt_snd).clm_apply hh)
  have hev : ρ =ᶠ[𝓝 u] fun w => fderiv ℝ h w ((1 : ℝ), V w.2) + A w.2 (h w) := by
    filter_upwards [hnhds] with w hw using (heq w hw).symm
  have hρ := (h3.congr_of_eventuallyEq hev).fderiv
  have hsymm := hhc.isSymmSndFDerivAt minSmoothness_two_le_infty
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [liftSource, liftCoeff, hρ, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    leftComp_apply, rightComp_apply, sndFlip_apply, Function.comp_apply,
    ContinuousLinearMap.coe_snd']
  rw [hsymm]
  abel

theorem liftField_sq (hnil : ∀ w : ℝ × ℝ, fderiv ℝ V (0, 0) (fderiv ℝ V (0, 0) w) = 0)
    (w : ℝ × ℝ × ℝ) : liftField V (0, 0) (liftField V (0, 0) w) = 0 := by
  simp [liftField, hnil]

omit [CompleteSpace F] in
theorem liftCoeff_nilpotent (hnil : ∀ w : ℝ × ℝ, fderiv ℝ V (0, 0) (fderiv ℝ V (0, 0) w) = 0)
    {A : ℝ × ℝ → F →L[ℝ] F} (hA : IsNilpotent (A (0, 0))) :
    IsNilpotent (liftCoeff V A (0, 0)) := by
  set L := leftComp (A (0, 0)) with hLdef
  set R := rightComp (F := F) (liftField V (0, 0)) with hRdef
  obtain ⟨n, hn⟩ := hA
  have hpow : ∀ k : ℕ, ∀ φ, (L ^ k) φ = (A (0, 0) ^ k).comp φ := by
    intro k
    induction k with
    | zero => intro φ; rfl
    | succ k ih =>
      intro φ
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, pow_succ']
      rfl
  have hLn : ∀ φ, (L ^ n) φ = 0 := by
    intro φ; rw [hpow, hn]; exact ContinuousLinearMap.zero_comp _
  have hRL : ∀ j : ℕ, ∀ φ, R ((L ^ j) φ) = (L ^ j) (R φ) := by
    intro j
    induction j with
    | zero => intro φ; rfl
    | succ j ih =>
      intro φ
      rw [pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ← ih]
      rfl
  have hRR : ∀ φ, R (R φ) = 0 := by
    intro φ
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [hRdef, rightComp_apply, ContinuousLinearMap.comp_apply, liftField_sq V hnil,
      map_zero, ContinuousLinearMap.zero_apply]
  have hsum : ∀ φ, liftCoeff V A (0, 0) φ = L φ + R φ := fun φ => rfl
  have hexp : ∀ k : ℕ, ∀ φ, (liftCoeff V A (0, 0) ^ (k + 1)) φ =
      (L ^ (k + 1)) φ + ((k : ℝ) + 1) • (L ^ k) (R φ) := by
    intro k
    induction k with
    | zero => intro φ; simp [hsum]
    | succ k ih =>
      intro φ
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, hsum, map_add, map_add, map_smul,
        map_smul, hRL, hRL k (R φ), hRR, map_zero, smul_zero, add_zero]
      rw [show L ((L ^ (k + 1)) φ) = (L ^ (k + 1 + 1)) φ by
        rw [pow_succ' L (k + 1), ContinuousLinearMap.mul_apply],
        show L ((L ^ k) (R φ)) = (L ^ (k + 1)) (R φ) by
        rw [pow_succ' L k, ContinuousLinearMap.mul_apply]]
      push_cast
      module
  refine ⟨n + 1, ContinuousLinearMap.ext fun φ => ?_⟩
  rw [hexp n, pow_succ', ContinuousLinearMap.mul_apply, hLn, hLn, map_zero, smul_zero, add_zero]
  rfl

theorem liftField_contDiffOn (hV : ContDiffOn ℝ ∞ V orbitDisk) :
    ContDiffOn ℝ ∞ (liftField V) orbitDisk := by
  unfold liftField
  exact contDiffOn_const.clm_comp
    ((hV.fderiv_of_isOpen isOpen_orbitDisk (by simp)).clm_comp contDiffOn_const)

omit [CompleteSpace F] in
theorem liftCoeff_contDiffOn (hV : ContDiffOn ℝ ∞ V orbitDisk) {A : ℝ × ℝ → F →L[ℝ] F}
    (hA : ContDiffOn ℝ ∞ A orbitDisk) : ContDiffOn ℝ ∞ (liftCoeff V A) orbitDisk := by
  have h1 : ContDiffOn ℝ ∞ (fun z => leftComp (A z)) orbitDisk :=
    hA.continuousLinearMap_comp _
  have h2 : ContDiffOn ℝ ∞ (fun z => rightComp (F := F) (liftField V z)) orbitDisk :=
    (liftField_contDiffOn V hV).continuousLinearMap_comp _
  exact h1.add h2

omit [CompleteSpace F] in
theorem sndFlip_contDiffOn {A : ℝ × ℝ → F →L[ℝ] F} (hA : ContDiffOn ℝ ∞ A orbitDisk) :
    ContDiffOn ℝ ∞ (fun u : ℝ × ℝ × ℝ => sndFlip (fderiv ℝ A u.2)) solidCover := by
  have hA' : ContDiffOn ℝ ∞ (fderiv ℝ A) orbitDisk :=
    hA.fderiv_of_isOpen isOpen_orbitDisk (by simp)
  exact (hA'.comp (s := solidCover) contDiff_snd.contDiffOn fun u hu => hu).continuousLinearMap_comp _

omit [CompleteSpace F] in
theorem liftSource_contDiffOn {A : ℝ × ℝ → F →L[ℝ] F} {h ρ : ℝ × ℝ × ℝ → F}
    (hA : ContDiffOn ℝ ∞ A orbitDisk) (hh : ContDiffOn ℝ ∞ h solidCover)
    (hρ : ContDiffOn ℝ ∞ ρ solidCover) :
    ContDiffOn ℝ ∞ (liftSource A h ρ) solidCover := by
  unfold liftSource
  exact (hρ.fderiv_of_isOpen CoreAction.isOpen_solidCover (by simp)).sub
    ((sndFlip_contDiffOn hA).clm_apply hh)

/-- **The class is closed under differentiation.** -/
theorem TransportData.deriv (hV : ContDiffOn ℝ ∞ V orbitDisk)
    (hnil : ∀ w : ℝ × ℝ, fderiv ℝ V (0, 0) (fderiv ℝ V (0, 0) w) = 0)
    {h ρ : ℝ × ℝ × ℝ → F} {A : ℝ × ℝ → F →L[ℝ] F} (hd : TransportData V h A ρ) :
    TransportData V (fderiv ℝ h) (liftCoeff V A) (liftSource A h ρ) where
  smooth := hd.smooth.fderiv_of_isOpen CoreAction.isOpen_solidCover (by simp)
  coeff := liftCoeff_contDiffOn V hV hd.coeff
  source := liftSource_contDiffOn hd.coeff hd.smooth hd.source
  nil := liftCoeff_nilpotent V hnil hd.nil
  per := fun v _ hz => fderiv_shift hd.per v hz
  mean := fun _ hz => mean_fderiv hd.smooth hd.per hd.mean hz
  eq := fun _ hu => eq_fderiv V hV hd.smooth hd.coeff hd.eq hu

/-- The initial member: the pullback itself, with `𝒜 = 0` and `ρ = 0`. -/
theorem transportData_initial {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g solidCover)
    (hper : ∀ v : ℝ, ∀ z ∈ orbitDisk, g (v + 2 * Real.pi, z) = g (v, z))
    (hmean : ∀ z ∈ orbitDisk, ∫ v in (0 : ℝ)..2 * Real.pi, g (v, z) = 0)
    (htr : ∀ u ∈ solidCover, fderiv ℝ g u ((1 : ℝ), V u.2) = 0) :
    TransportData V g (fun _ => (0 : ℝ →L[ℝ] ℝ)) (fun _ => (0 : ℝ)) where
  smooth := hg
  coeff := contDiffOn_const
  source := contDiffOn_const
  nil := IsNilpotent.zero
  per := hper
  mean := hmean
  eq := fun u hu => by simpa using htr u hu

end QS.SingularDefect
