module

public import QS.Defs.AngularAction
public import QS.Statements.JointBoozerAtlas
public import QS.Statements.RegularAngularAction
import QS.Proofs.RegularActionReverse
public import QS.Proofs.RegularActionLeaf
import QS.Proofs.RegularActionSign
import QS.Proofs.RegularActionSmooth
import QS.Proofs.RegularActionCalc
import QS.Lib.Vector3
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Assembly of `RegularAngularAction` (`statements/RegularAngularAction.md`) from
`JointBoozerAtlas`.

`exists_action` takes a regular band with angular leaves and the conclusion of
`JointBoozerAtlas`. It chooses a primitive representation on every leaf, compares it with the
smooth local families of the atlas through `actionVector_change`, glues the signs
(`exists_smooth_sign`), and checks every field of `IsRegularAngularAction` for the action of
`RegularActionLeaf`. The radial primitive is an integral of the speed profile
(`exists_antideriv`). -/

public section

namespace QS.RegularAction

open scoped ContDiff Topology
open JointBoozer

/-- A smooth function on an open interval has a smooth antiderivative there. -/
theorem exists_antideriv {I : Set ℝ} (hIo : IsOpen I) (hIc : I.OrdConnected) (hIne : I.Nonempty)
    {a : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a I) :
    ∃ ψ : ℝ → ℝ, ContDiffOn ℝ ∞ ψ I ∧ ∀ t ∈ I, HasDerivAt ψ (a t) t := by
  obtain ⟨t₀, ht₀⟩ := hIne
  have hd : ∀ t ∈ I, HasDerivAt (fun t => ∫ r in t₀..t, a r) (a t) t := by
    intro t ht
    exact intervalIntegral.integral_hasDerivAt_right
      (ha.continuousOn.mono (hIc.uIcc_subset ht₀ ht)).intervalIntegrable
      (ha.continuousOn.stronglyMeasurableAtFilter hIo t ht)
      (ha.continuousOn.continuousAt (hIo.mem_nhds ht))
  refine ⟨fun t => ∫ r in t₀..t, a r, ?_, hd⟩
  rw [contDiffOn_infty_iff_deriv_of_isOpen hIo]
  exact ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,
    ha.congr fun t ht => (hd t ht).deriv⟩

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}

/-- The two Boozer values of `(N, M)` in a primitive representation do not both vanish. -/
theorem val_ne_zero (hF : FrameHyp V B s) {t : ℝ} {X : ℝ × ℝ → E3} {M N : ℤ} {b : ℝ → ℝ}
    (hX : IsPrimitiveRepresentation (leaf V s t) B s X M N b) :
    bval B X ((N : ℝ), (M : ℝ)) ≠ 0 ∨ cval B s X ((N : ℝ), (M : ℝ)) ≠ 0 := by
  by_contra hcon
  simp only [not_or, not_not] at hcon
  apply pair_ne_zero hX.2.1
  apply hX.1.immersion 0
  rw [map_zero, chart_fderiv_val hF hX.1, hcon.1, hcon.2, frameField_zero]

/-- The Boozer values of two primitive representations of one leaf agree up to one sign. -/
theorem val_change (hF : FrameHyp V B s) {t : ℝ} (hcpt : IsCompact (leaf V s t))
    {X Y : ℝ × ℝ → E3} {M N M' N' : ℤ} {b b' : ℝ → ℝ}
    (hX : IsPrimitiveRepresentation (leaf V s t) B s X M N b)
    (hY : IsPrimitiveRepresentation (leaf V s t) B s Y M' N' b') :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      bval B Y ((N' : ℝ), (M' : ℝ)) = σ * bval B X ((N : ℝ), (M : ℝ)) ∧
      cval B s Y ((N' : ℝ), (M' : ℝ)) = σ * cval B s X ((N : ℝ), (M : ℝ)) := by
  obtain ⟨σ, hσ, hrel⟩ := actionVector_change hF hcpt hX hY
  obtain ⟨u, hu⟩ : Y 0 ∈ Set.range X := by rw [hX.1.range_eq]; exact chart_mem hY.1 0
  have e := hrel u 0 hu
  rw [chart_fderiv_val hF hY.1, chart_fderiv_val hF hX.1, frameField_smul, hu] at e
  have hy := (chart_mem hY.1 0).1
  exact ⟨σ, hσ, frameField_inj (hF.nonzero _ hy) (hF.tangent _ hy) (hF.regular _ hy) e⟩

/-- **First part of `RegularAngularAction`.** A regular band with angular leaves, together with the
conclusion of `JointBoozerAtlas`, carries a regular angular action. -/
theorem exists_action (hband : IsRegularBand V B p s I) (hang : HasAngularLeaves V B s I)
    (hatlas : HasJointAtlas V B s I) (hfix : HasFixedPhaseLine V B s I) :
    ∃ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ),
      IsRegularAngularAction V B s I Φ K Ψ A a := by
  have hF := frameHyp_of_band hband
  have hlab := hband.label
  have hang' : ∀ t ∈ I, ∃ (X : ℝ × ℝ → E3) (M N : ℤ) (b : ℝ → ℝ),
      IsPrimitiveRepresentation (leaf V s t) B s X M N b := hang
  choose! X M N b hrep using hang'
  have hbase : ∀ x ∈ V, ∃ u : ℝ × ℝ, X (s x) u = x := by
    intro x hx
    have hsI : s x ∈ I := by rw [← hlab.image_eq]; exact ⟨x, hx, rfl⟩
    have : x ∈ Set.range (X (s x)) := by rw [(hrep _ hsI).1.range_eq]; exact ⟨hx, rfl⟩
    exact this
  choose! U hU using hbase
  -- local smooth choices from the families of `JointBoozerAtlas`
  have hloc : ∀ t ∈ I, ∃ D : Set ℝ, IsOpen D ∧ t ∈ D ∧ ∃ A₁ a₁ : ℝ → ℝ,
      ContDiffOn ℝ ∞ A₁ D ∧ ContDiffOn ℝ ∞ a₁ D ∧ ∀ r ∈ D ∩ I, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        A₁ r = σ * bval B (X r) ((N r : ℝ), (M r : ℝ)) ∧
        a₁ r = σ * cval B s (X r) ((N r : ℝ), (M r : ℝ)) := by
    intro t ht
    obtain ⟨D, hD, htD, Y, hY⟩ := hatlas.local_family t ht
    obtain ⟨M', N', hph, -⟩ := hfix D hD Y hY
    have hDo := hD.2.1
    refine ⟨D, hDo, htD, fun r => bval B (Y r) ((N' : ℝ), (M' : ℝ)),
      fun r => cval B s (Y r) ((N' : ℝ), (M' : ℝ)), ?_, ?_, ?_⟩
    · intro r hr
      exact (((contDiffAt_rowB hF hDo hY hr (1, 0)).mul contDiffAt_const).add
        ((contDiffAt_rowB hF hDo hY hr (0, 1)).mul contDiffAt_const)).contDiffWithinAt
    · intro r hr
      exact (((contDiffAt_rowC hF hDo hY hr (1, 0)).mul contDiffAt_const).add
        ((contDiffAt_rowC hF hDo hY hr (0, 1)).mul contDiffAt_const)).contDiffWithinAt
    · rintro r ⟨hrD, hrI⟩
      obtain ⟨b', hb'⟩ := hph r hrD
      exact val_change hF (hlab.compact r hrI) (hrep r hrI) ⟨hY.chart r hrD, hb'⟩
  obtain ⟨ε, hε, hA, ha⟩ := exists_smooth_sign hlab.interval_open hlab.interval_connected
    hlab.interval_nonempty (fun t ht => val_ne_zero hF (hrep t ht)) hloc
  have h : Setting V B p s I X M N ε U :=
    ⟨hband, fun t ht => ⟨b t, hrep t ht⟩, hε, fun x hx => hU x hx, hA, ha⟩
  have hsm := h.act_smooth hatlas.local_family hfix
  obtain ⟨ψ, hψ, hψd⟩ := exists_antideriv hlab.interval_open hlab.interval_connected
    hlab.interval_nonempty h.speed_smooth'
  have hgradΨ : ∀ x ∈ V, gradient (fun y => ψ (s y)) x =
      profa B s X M N ε (s x) • gradient s x := fun x hx =>
    gradient_comp_label (hψd _ (h.mem_I hx))
      ((hF.contDiffAt_label hx).differentiableAt (by simp))
  refine ⟨act V s X M N ε U, gen B s X M N ε, fun x => ψ (s x), profA B X M N ε,
    profa B s X M N ε, ?_⟩
  exact
    { action :=
        { smooth := hsm
          generator_smooth := h.gen_contDiffOn
          nonzero := fun x hx => h.gen_ne_zero hx
          image_eq := h.act_image
          zero := fun x hx => h.act_zero hx
          add := fun x hx v w => h.act_add hx v w
          free := fun x hx v => h.act_free hx v
          velocity := fun x hx v => h.act_velocity hx v }
      orbit := fun t ht Y M' N' b' hY => h.orbit ht Y M' N' b' hY
      orientation := fun D hD Y hY M' N' hph => h.orientation D hD Y hY M' N' hph
      label_invariant := fun x hx v => (h.act_mem hx v).2
      strength_invariant := fun x hx v => h.strength_act hx v
      field_invariant := fun x hx v => h.field_act hsm hx v
      volume_invariant := fun x hx v => h.det_act hsm hx v
      tangent := fun x hx => by
        rw [fderiv_eq_inner_gradient]
        exact inner_gradient_frameField (hF.tangent x hx) _ _
      strength_deriv := fun x hx =>
        h.fderiv_gen_eq_zero hx
          (((hF.contDiffAt_field hx).norm_sq ℝ).differentiableAt (by simp))
          (h.strength_act hx)
      commute := fun x hx => h.lieBracket_eq_zero hsm hx
      solenoidal := fun x hx => h.divergence_eq_zero hx
      pairing_smooth := h.pairing_smooth'
      speed_smooth := h.speed_smooth'
      no_common_zero := fun t ht => h.prof_ne ht
      primitive :=
        { smooth := hψ.comp hF.label fun x hx => h.mem_I hx
          gradient_eq := fun x hx => by
            rw [hgradΨ x hx]
            exact (cross_frameField (hF.nonzero x hx) (hF.tangent x hx) _ _).symm }
      radial := ⟨ψ, hψ, hψd, fun x _ => rfl⟩
      pairing := fun x hx => inner_frameField (hF.nonzero x hx) _ _
      speed := hgradΨ
      decomposition := fun x hx => normSq_smul_frameField (hF.nonzero x hx) _ _ }

/-- **`RegularAngularAction`** from the conclusion of `JointBoozerAtlas`: the action and its
reversal. -/
theorem regularAngularAction_of_atlas (hatlas : JointBoozerAtlas) : RegularAngularAction := by
  intro V B p s I hband hang
  have hcharts : HasJointCharts V B s I := fun t ht => by
    obtain ⟨X, M, N, b, hX⟩ := hang t ht
    exact ⟨X, hX.1⟩
  obtain ⟨hJ, hfix⟩ := hatlas V B p s I hband hcharts
  obtain ⟨Φ, K, Ψ, A, a, h⟩ := exists_action hband hang hJ (hfix hang)
  exact ⟨Φ, K, Ψ, A, a, h, fun C => IsRegularAngularAction.reverse h C⟩

end QS.RegularAction
