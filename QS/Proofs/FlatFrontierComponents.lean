module

public import QS.Proofs.FlatFrontierDirections
import QS.Proofs.FlatFrontierShearSource
import QS.Proofs.FlatFrontierWeight
import QS.Proofs.FlatFrontierPitch
import QS.Proofs.FlatFrontierPhaseSource
import QS.Proofs.FlatFrontierActiveH
import QS.Proofs.FlatFrontierLocalBound
import QS.Proofs.FlatFrontierEstimatesRules
import Mathlib.Analysis.Convex.Basic
import QS.Proofs.JointBoozerActionVector

/-! Slope components, the exact source phase and estimates uniform in the slope. -/

public section

namespace QS

namespace FlatFrontierComponents

open Set Complex FlatCollar
open scoped ContDiff
open Filter Topology FrontierJets FlatFrontierLevel

/-- After shrinking the collar, `𝒪` is open; on each component there is one `r ∈ ℚ` with
`K_r F = K_r σ_a = K_r h_a = 0`; at levels outside `𝒪`, `h_a` vanishes with all derivatives on
the level (`σ_a` does by definition). The proof uses `TranslationDefect`, `JointBoozerAtlas`
and `IsodynamicJoinShear`. -/
theorem components (hJ2 : IsodynamicJoinShear) (d : FlatCollar) (hv : d.Valid)
    (hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) (k' : ℤ × ℤ) (_hk' : d.IsComplement k') :
    ∃ ε₀ ∈ Ioc 0 d.ε,
      IsOpen (d.active ∩ Ioo 0 ε₀) ∧
      (∀ J ⊆ d.active ∩ Ioo 0 ε₀, IsPreconnected J → ∃ r : ℚ,
        d.SlopeInvariant J k' r (strengthSq d.B) ∧ d.SlopeInvariant J k' r d.sigmaA ∧
          d.SlopeInvariant J k' r d.source) ∧
      (∀ c ∈ Ioc 0 ε₀, c ∉ d.active → ∀ x ∈ d.V, d.Ψ x = c →
        ∀ j : ℕ, iteratedFDeriv ℝ j d.source x = 0) := by
  obtain ⟨a,T,ht⟩ := exists_labelInverse hv
  have hc := (ht.smooth 0 (by simpa using ht.width)).continuousAt
  have he : ∀ᶠ c in 𝓝 (0 : ℝ), shears d (T c) := by
    have hh := shear_near hv hJ2 hjet
    rw [← ht.zero] at hh
    exact hc.tendsto.eventually hh
  obtain ⟨s,hs,hs'⟩ := Metric.eventually_nhds_iff.mp he
  let b := min (min a s / 2) d.ε
  have h0 := lt_min ht.width hs
  have hb : 0 < b := lt_min (half_pos h0) hv.width
  have hba : b < a := (min_le_left _ _).trans_lt ((half_lt_self h0).trans_le (min_le_left _ _))
  have hbs : b < s := (min_le_left _ _).trans_lt ((half_lt_self h0).trans_le (min_le_right _ _))
  have hdet (c) (hz : c ∈ Ioc 0 b) : shears d (T c) :=
    hs' (by rw [Real.dist_eq, sub_zero, abs_of_pos hz.1]; exact hz.2.trans_lt hbs)
  refine ⟨b, ⟨hb,min_le_right _ _⟩, active_open hv ht hba.le, ?_, ?_⟩
  · intro J hJ hconn
    obtain ⟨r, hr⟩ := connected_line hv ht hba.le k' hJ hconn
    refine ⟨r, ?_, ?_, ?_⟩
    · intro t hI u hu
      exact (line_of_flux hv ht hba.le hJ hr hI hu).1.self_of_nhds u
    · intro t hI u hu
      exact sigma_shift hv hI (line_of_flux hv ht hba.le hJ hr hI hu).1.self_of_nhds u
    · intro t hI u hu
      obtain ⟨hl, heq⟩ := line_of_flux hv ht hba.le hJ hr hI hu
      have hd := hdet _ ⟨(hJ hu).2.1,(hJ hu).2.2.le⟩
      rw [heq] at hd
      exact source_invariant hv hI hd hl u
  · intro c hc hn x hx hxc j
    have ha : |c| < a := by rw [abs_of_pos hc.1]; exact hc.2.trans_lt hba
    have hI := ht.mem c ha
    have hcX := hv.frontier.translation.family.chart _ hI
    have hmx : x ∈ Set.range (d.X (T c)) := by
      rw [hcX.range_eq]
      exact ⟨hx, (ht.level c ha x hx).mp hxc⟩
    obtain ⟨u,rfl⟩ := hmx
    refine source_flat hv hI (hdet c hc) ?_ u j
    intro v n
    by_contra hne
    have hm := JointBoozer.chart_mem hcX v
    exact hn ⟨hc.1,_,hm.1,(ht.level c ha _ hm.1).mpr hm.2,n,hne⟩

/-- On components of slope `r`, `Ĉ_r i n h_n = -(p'/b) σ_n + 𝔈²`,
uniformly in the component and in `r`. From the transport equation `B_* h = p' σ + 𝔔` and the
exact phase. -/
theorem phase_source (hC : FlatFrontierEstimates) (_hJ2 : IsodynamicJoinShear) (d : FlatCollar)
    (hv : d.Valid) (hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) (k' : ℤ × ℤ)
    (_hk' : d.IsComplement k') :
    ∀ ε₀ : ℝ, ∀ G : E3 → E3, d.IsLevelMap ε₀ G → ∀ θ γ : ℝ × ℝ → ℝ,
      d.IsAngleLift ε₀ G k' θ γ →
      d.ModeBoundOn 2 {p | ∃ J r, d.IsSlopeComponent ε₀ k' J r ∧
        p = (J, fun n y => (d.phaseCoeff θ γ r y : ℂ) * (Complex.I * n) * d.sourceMode G n y +
          ((d.pPrime G y / d.bRef y : ℝ) : ℂ) * d.sigmaMode G n y)} := by
  intro ε₀ G hG θ γ hθ
  obtain ⟨-, -, -, -, -, hs, -⟩ := hC d hv hjet
  exact FrontierMarked.phase_source hv hG hθ hs

/-- **Uniformity in the slope.** The normalized `Ĉ_r/b_r`, `Ĵ_r/b_r`, `ĝ_r/b_r²` are bounded
in every `C^j` on the collar uniformly in `r ∈ ℝ`; they are affine (quadratic for `ĝ`) in the
direction `(1, r)/b_r` with fixed smooth coefficients, hence continuous in it up to `r = ±∞`; on
the join and in its `ψ`-jets, `Ĉ_r = (|B_*|²/b) τ₀ (r - q_B)`. -/
theorem uniform (_hJ2 : IsodynamicJoinShear) (d : FlatCollar) (hv : d.Valid)
    (_hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) (k' : ℤ × ℤ) (hk' : d.IsComplement k')
    {ε₀ : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε₀ G) {θ γ : ℝ × ℝ → ℝ}
    (hθ : d.IsAngleLift ε₀ G k' θ γ) :
    (∀ j : ℕ, ∃ C : ℝ, ∀ r : ℝ, ∀ y : ℝ × ℝ, y.1 ∈ Icc 0 ε₀ → ∀ i ≤ j,
      ‖iteratedFDeriv ℝ i (fun y => d.phaseCoeff θ γ r y / slopeNorm r) y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ i (fun y => d.phaseJ θ γ r y / slopeNorm r) y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ i (fun y => d.phaseG θ γ r y / slopeNorm r ^ 2) y‖ ≤ C) ∧
    (∀ r : ℝ, ∀ y : ℝ × ℝ, y.1 ∈ Icc 0 ε₀ →
      d.phaseCoeff θ γ r y / slopeNorm r =
        r / slopeNorm r * d.chartT θ y - (d.chartT γ y + d.omega y) / slopeNorm r) ∧
    ∃ τ₀ q : ℝ → ℝ, d.IsShearProfile k' τ₀ q ∧ ∀ r m : ℝ, ∀ i : ℕ,
      iteratedDeriv i (fun z => d.phaseCoeff θ γ r (z, m)) 0 =
        iteratedDeriv i (fun z => ‖d.frame.star (d.base (z, m))‖ ^ 2 / d.bRef (z, m) *
          τ₀ (d.s (G (d.base (z, m)))) * (r - q (d.s (G (d.base (z, m)))))) 0 := by
  obtain ⟨ht,hg⟩ := FrontierStrip.angle_period hv hG hk' hθ
  refine ⟨?_,?_,FrontierMarked.pitchA d,FrontierMarked.pitchQ d k',
    FrontierMarked.profile hv hk',FrontierMarked.pitch_jet hv hG hk' hθ⟩
  · intro j
    obtain ⟨A,ha⟩ := FrontierStrip.phase_uniform_C hv hG.width hG.le_width ht hg j
    obtain ⟨B,hb⟩ := FrontierStrip.phase_uniform_J hv hG.width hG.le_width ht hg j
    obtain ⟨D,hd⟩ := FrontierStrip.phase_uniform_G hv hG.width hG.le_width ht hg j
    exact ⟨max A (max B D),fun r y hy i hi =>
      ⟨(ha r y hy i hi).trans (le_max_left _ _),
       (hb r y hy i hi).trans ((le_max_left _ _).trans (le_max_right _ _)),
       (hd r y hy i hi).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  · intro r y hy
    rw [phaseCoeff,FrontierStrip.T_linear d r ((hθ.smooth_θ y hy).differentiableAt (by simp))
      ((hθ.smooth_γ y hy).differentiableAt (by simp))]
    ring

/-- **Sources with slope weights.** For every `j`, `b_r^j σ` on the components of slope `r`
is in `𝔏`, with constants independent of `r` and of the component. -/
theorem weighted_sigma (hC : FlatFrontierEstimates) (_hJ2 : IsodynamicJoinShear)
    (d : FlatCollar) (hv : d.Valid) (hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n)
    (k' : ℤ × ℤ) (_hk' : d.IsComplement k') {ε₀ : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε₀ G)
    (j : ℕ) :
    d.BoundOn 1 {p | ∃ J r, d.IsSlopeComponent ε₀ k' J r ∧
      p = (J, fun y => ((slopeNorm r ^ j : ℝ) : ℂ) * d.sigma G y)} := by
  obtain ⟨-, -, -, -, hσ, -, hc, -⟩ := hC d hv hjet
  exact FrontierMarked.weighted_sigma hv hG hc k' hσ j

/-- **The coefficient `H` on components.** `H = ρ T|B_*|²/(2b²)` restricted to `𝒪` is in `𝔏`. -/
theorem H_on_active (hC : FlatFrontierEstimates) (hJ2 : IsodynamicJoinShear) (d : FlatCollar)
    (hv : d.Valid) (hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) {ε₀ : ℝ} :
    d.BoundOn 1 {(d.active ∩ Ioo 0 ε₀, fun y => (d.Hcoef (d.χ y) : ℂ))} := by
  obtain ⟨ε,G,hG⟩ := exists_levelMap hC d hv hjet
  obtain ⟨k,hk⟩ := exists_complement hv
  obtain ⟨θ,γ,hθ⟩ := exists_angleLift hv hG hk
  obtain ⟨a,ha,ho,hline,-⟩ := components hJ2 d hv hjet k hk
  obtain ⟨ht,hg⟩ := FrontierStrip.angle_period hv hG hk hθ
  have ht' := ht.T hv hG.width hG.le_width
  have hg' := hg.T hv hG.width hG.le_width
  let e := min a ε / 2
  have he : 0 < e := half_pos (lt_min ha.1 hG.width)
  have hea : e < a := (half_lt_self (lt_min ha.1 hG.width)).trans_le (min_le_left _ _)
  have heε : e < ε := (half_lt_self (lt_min ha.1 hG.width)).trans_le (min_le_right _ _)
  refine FrontierStrip.local_bound hv (weighted_sigma hC hJ2 d hv hjet k hk hG 1)
    (FrontierMarked.hError_bound hv hG) ⟨he,heε.le.trans hG.le_width⟩
    (c := FrontierMarked.hCoeff d G θ γ)
    (fun p y hy => FrontierMarked.hCoeff_smooth hv hG ht' hg' p y (strip_mono heε.le hy))
    (fun p y hy => FrontierMarked.hCoeff_step hv hG ht' hg' p y (strip_mono heε.le hy))
    (fun p y hy => FrontierMarked.hCoeff_period hv hG p y (strip_mono heε.le hy)) ?_
  intro y hy hy'
  have hx : y.1 ∈ (d.active ∩ Ioo 0 a) ∩ Ioo 0 ε :=
    ⟨⟨hy'.1,hy'.2.1,hy.1.2.trans_lt hea⟩,hy'.2.1,hy.1.2.trans_lt heε⟩
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ((ho.inter isOpen_Ioo).mem_nhds hx)
  let J := Metric.ball y.1 δ
  have hJ : IsPreconnected J := (convex_ball _ _).isPreconnected
  obtain ⟨r,hF,hσ,hs⟩ := hline J (hd.trans inter_subset_left) hJ
  have hr : d.IsSlopeComponent ε k J r :=
    ⟨fun _ hz => ⟨(hd hz).1.1,(hd hz).2⟩,Metric.isOpen_ball,hJ,hσ,hs⟩
  have hyJ : y.1 ∈ J := Metric.mem_ball_self hδ
  refine ⟨FrontierStrip.direction r,FrontierStrip.direction_mem _,_,⟨J,(r : ℝ),hr,rfl⟩,hyJ,?_⟩
  filter_upwards [continuousAt_fst.preimage_mem_nhds (hr.open'.mem_nhds hyJ)] with z hz
  exact FrontierMarked.h_formula hv hG hθ hr hF (ψ := z.1) hz z.2.1 z.2.2

end FlatFrontierComponents

end QS
