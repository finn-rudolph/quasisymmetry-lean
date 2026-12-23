module

public import QS.Statements.AngularDefect
import QS.Lib.Vector3
import QS.Proofs.AngularDefectFlow
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefectCurrent
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The angular defect and its smooth primitive.

The first part is `regularDefect_of_band` (`AngularDefectBand.lean`). On a filled solid the
identities extend from the punctured region by density (the axis is the range of a `C¹` curve, so
its complement is dense), and `h`, `r_h` vanish on the axis: each is constant along the axis by
`B`-transport, the axis is a union of orbits, and the orbit mean is zero. -/

public section

namespace QS

open scoped ContDiff

/-- The complement of a closed magnetic axis is dense. -/
theorem IsMagneticAxis.dense_compl {U Γ : Set E3} {B : E3 → E3} (h : IsMagneticAxis U Γ B) :
    Dense Γᶜ := by
  obtain ⟨-, γ, L, hγ, hrange, -⟩ := h
  rw [← hrange]
  apply Differentiable.dense_compl_range_of_finrank_lt_finrank
    (hγ.contDiff.differentiable (by simp))
  simp

/-- Two functions continuous on an open set that agree off a set with dense complement agree. -/
theorem eqOn_of_dense_compl {U Γ : Set E3} (hU : IsOpen U) (hΓ : Dense Γᶜ) {f g : E3 → ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (h : ∀ x ∈ U \ Γ, f x = g x) :
    ∀ x ∈ U, f x = g x := fun _ hx =>
  Set.EqOn.of_subset_closure (s := U ∩ Γᶜ) (fun y hy => h y ⟨hy.1, hy.2⟩) hf hg
    Set.inter_subset_left (hΓ.open_subset_closure_inter hU) hx

section Filling

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}

/-- The punctured filling is a regular band. -/
theorem IsAngularFilling.band (hF : IsAngularFilling U Γ B p s I) :
    IsRegularBand (U \ Γ) B p s I where
  equilibrium :=
    { isOpen := hF.label.isOpen
      field_smooth := hF.equilibrium.field_smooth.mono Set.sdiff_subset
      pressure_smooth := hF.equilibrium.pressure_smooth.mono Set.sdiff_subset
      nonzero := fun x hx => hF.equilibrium.nonzero x hx.1
      solenoidal := fun x hx => hF.equilibrium.solenoidal x hx.1
      balance := fun x hx => hF.equilibrium.balance x hx.1 }
  label := hF.label

theorem continuousOn_fderiv_apply {f : E3 → ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {G : E3 → E3} (hG : ContinuousOn G U) : ContinuousOn (fun x => fderiv ℝ f x (G x)) U :=
  (hf.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply hG

theorem continuousOn_fderiv_apply_vec {F : E3 → E3} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ F U)
    {G : E3 → E3} (hG : ContinuousOn G U) : ContinuousOn (fun x => fderiv ℝ F x (G x)) U :=
  (hf.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply hG

/-- The angular defect identities on the whole solid. -/
theorem angularIdentities_of_filling (hF : IsAngularFilling U Γ B p s I)
    (hX : IsExtendedAngularAction U Γ B s I Φ K Ψ A a) : HasAngularIdentities U B p Φ K Ψ := by
  have hband := (regularDefect_of_band hF.band hF.angular hX.regular).identities
  have hE := hF.equilibrium
  have hU := hE.isOpen
  have hΦ := hX.action
  have hΓ := hF.axis.dense_compl
  have hlam := hE.contDiffOn_parallelCurrentCoeff
  have hmean := hΦ.contDiffOn_actionMean hU hlam
  have hdef := contDiffOn_currentDefect hE hΦ
  have hpot := contDiffOn_defectPotential hE hΦ
  have hA := contDiffOn_angularPairing hE.field_smooth hΦ.generator_smooth
  have hBc := hE.field_smooth.continuousOn
  have hKc := hΦ.generator_smooth.continuousOn
  have hF2 := hE.contDiffOn_strengthSq
  have hΨ := hX.primitive.smooth
  have cw : ∀ {f : E3 → ℝ}, ContDiffOn ℝ ∞ f U → ∀ w : E3,
      ContinuousOn (fun x => fderiv ℝ f x w) U :=
    fun hf w => continuousOn_fderiv_apply hU hf continuousOn_const
  refine
    { mean_smooth := hmean
      mean_form_smooth := hΦ.contDiffOn_meanMagneticForm hU hE.field_smooth
      defect_smooth := hdef
      potential_smooth := hpot
      averaged := fun x hx w => ?_
      lie_eq := fun x hx w => ?_
      defect_transport := fun x hx => ?_
      defect_mean := fun x hx => defect_mean_of_action hE hΦ hx
      potential_deriv := fun x hx => potential_deriv_of_action hE hΦ hx
      potential_transport := fun x hx => ?_
      potential_mean := fun x hx => potential_mean_of_action hE hΦ hx
      fluctuation := fun x hx w => ?_ }
  · refine eqOn_of_dense_compl hU hΓ (g := fun _ => 0) ?_ continuousOn_const
      (fun y hy => hband.averaged y hy w) x hx
    exact ((cw hA w).add ((hA.continuousOn.div hF2.continuousOn
      fun y hy => (hE.strengthSq_pos hy).ne').mul (cw hE.pressure_smooth w))).add
      (hmean.continuousOn.mul (cw hΨ w))
  · refine eqOn_of_dense_compl hU hΓ ?_ ?_ (fun y hy => hband.lie_eq y hy w) x hx
    · exact (continuousOn_fderiv_apply_vec hU hE.field_smooth hKc).inner continuousOn_const
        |>.add (hBc.inner (continuousOn_fderiv_apply_vec hU hΦ.generator_smooth
          continuousOn_const))
    · exact hdef.continuousOn.neg.mul (cw hΨ w)
  · exact eqOn_of_dense_compl hU hΓ (g := fun _ => 0) (continuousOn_fderiv_apply hU hdef hBc)
      continuousOn_const (fun y hy => hband.defect_transport y hy) x hx
  · exact eqOn_of_dense_compl hU hΓ (g := fun _ => 0) (continuousOn_fderiv_apply hU hpot hBc)
      continuousOn_const (fun y hy => hband.potential_transport y hy) x hx
  · refine eqOn_of_dense_compl hU hΓ ?_ ?_ (fun y hy => hband.fluctuation y hy w) x hx
    · exact (hBc.inner continuousOn_const).sub
        (hΦ.contDiffOn_meanMagneticForm hU hE.field_smooth w).continuousOn
    · exact hpot.continuousOn.mul (cw hΨ w)

/-- The axis is a union of orbits of the extended action. -/
theorem IsExtendedAngularAction.mem_axis (hX : IsExtendedAngularAction U Γ B s I Φ K Ψ A a)
    (hΓU : Γ ⊆ U) {x : E3} (hx : x ∈ Γ) (v : ℝ) : Φ v x ∈ Γ := by
  by_contra hv
  have hmem : Φ v x ∈ U \ Γ := ⟨hX.action.mem (hΓU hx) v, hv⟩
  rw [← hX.regular.action.image_eq v] at hmem
  obtain ⟨y, hy, hyx⟩ := hmem
  have back : ∀ z ∈ U, Φ (-v) (Φ v z) = z := fun z hz => by
    rw [← hX.action.add z hz, neg_add_cancel, hX.action.zero z hz]
  have : y = x := by rw [← back y hy.1, hyx, back x (hΓU hx)]
  exact hy.2 (this ▸ hx)

/-- A smooth function transported by `B` with zero orbit mean vanishes on the axis. -/
theorem vanish_on_axis (hF : IsAngularFilling U Γ B p s I)
    (hX : IsExtendedAngularAction U Γ B s I Φ K Ψ A a) {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (htr : ∀ x ∈ U, fderiv ℝ f x (B x) = 0) (hmean : ∀ x ∈ U, actionMean Φ f x = 0) :
    ∀ x ∈ Γ, f x = 0 := by
  intro x hx
  have hU := hF.equilibrium.isOpen
  obtain ⟨hΓU, γ, L, hγ, hrange, hγ'⟩ := hF.axis
  have hγd : Differentiable ℝ γ := hγ.contDiff.differentiable (by simp)
  have hconst : ∀ t, f (γ t) = f (γ 0) := by
    have hd : Differentiable ℝ (fun t => f (γ t)) := fun t =>
      (differentiableAt_of_contDiffOn hf hU (hΓU (hrange ▸ Set.mem_range_self t))).comp t (hγd t)
    have h0 : ∀ t, deriv (fun t => f (γ t)) t = 0 := fun t => by
      have hm : γ t ∈ U := hΓU (hrange ▸ Set.mem_range_self t)
      rw [show (fun t => f (γ t)) = f ∘ γ from rfl,
        fderiv_comp_deriv t (differentiableAt_of_contDiffOn hf hU hm) (hγd t), hγ' t, htr _ hm]
    exact fun t => is_const_of_deriv_eq_zero hd h0 t 0
  have hon : ∀ y ∈ Γ, f y = f x := by
    intro y hy
    rw [← hrange] at hx hy
    obtain ⟨t, rfl⟩ := hy
    obtain ⟨t', rfl⟩ := hx
    rw [hconst t, hconst t']
  have horb : ∀ v, f (Φ v x) = f x := fun v => hon _ (hX.mem_axis hΓU hx v)
  rw [← IsFreeCircleAction.actionMean_of_orbit f horb]
  exact hmean x (hΓU hx)

end Filling

/-- Both the regular band and the filled solid satisfy the angular defect identities. -/
theorem AngularDefect.proof : AngularDefect := by
  refine ⟨fun V B p s I hB hL Φ K Ψ A a hR => regularDefect_of_band hB hL hR, ?_⟩
  intro U Γ B p s I hF Φ K Ψ A a hX
  have hId := angularIdentities_of_filling hF hX
  exact ⟨hId, fun x hx =>
    ⟨vanish_on_axis hF hX hId.defect_smooth hId.defect_transport hId.defect_mean x hx,
      vanish_on_axis hF hX hId.potential_smooth hId.potential_transport hId.potential_mean x hx⟩⟩

end QS
