module

public import QS.Proofs.FlatFrontierGain
public import QS.Proofs.FlatFrontierSeqPair
public import QS.Proofs.FlatFrontierSlopeValue
import QS.Proofs.FlatFrontierComponents
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp

/-! To bound h, multiply the phase equation by μ⁻¹ on the selected components
and use the improved σ jet. This is bounded even at a vertical limit. -/

public section

namespace QS.FrontierSeq

open Set Filter Topology FlatCollar FrontierRows FlatFrontierComponents FrontierShell
  FrontierStrip FrontierPair Scale
open scoped ContDiff

variable {d : FlatCollar} {ε : ℝ} {G : E3 → E3}
  {k : ℤ × ℤ} {θ γ : Plane → ℝ} {q : Sample d}

theorem pressure_coeff (hv : d.Valid) (hG : d.IsLevelMap ε G) {x : ℝ}
    (hx : x ∈ Icc 0 ε) (m : ℝ) :
    ContDiffAt ℝ ∞ (fun z => ((d.pPrime G (z,m) / d.bRef (z,m) : ℝ) : ℂ)) x := by
  have hm : d.base (x,m) ∈ d.slab ε := ⟨(x,m,0),⟨hx,trivial⟩,rfl⟩
  have hr := hv.regular_slab hG.le_width hm
  have hp := hv.frontier.band.equilibrium.pressure_smooth.contDiffAt
    (hv.frontier.band.label.isOpen.mem_nhds (hG.maps _ hm))
  have hs : ContDiffAt ℝ ∞ (fun z => d.base (z,m)) x :=
    (hv.base_smooth (y := (x,m)) (FrontierMarked.in_box hv hG hx)).comp x
      (f := fun z => (z,m)) (contDiffAt_id.prodMk contDiffAt_const)
  have ht := hp.comp x ((hG.smoothAt hm).comp x hs)
  have hb := (hv.regular.smooth_b.contDiffAt (hv.regular.isOpen.mem_nhds hr)).comp x hs
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
    ((smooth_deriv ht).div hb (hv.regular.b_pos hr).ne')

theorem direction_C (hθ : d.IsAngleLift ε G k θ γ) (r : ℝ) {y : Plane}
    (hy : y.1 ∈ Icc 0 ε) :
    slopeC d θ γ (direction r) y = d.phaseCoeff θ γ r y / slopeNorm r := by
  rw [slopeC,slopeT,phaseCoeff,T_linear d r ((hθ.smooth_θ y hy).differentiableAt (by simp))
    ((hθ.smooth_γ y hy).differentiableAt (by simp)),direction]
  ring

theorem Active.source_test (v : Active q ε k) (hJ2 : IsodynamicJoinShear)
    (hC : FlatFrontierEstimates) (hv : d.Valid) (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n)
    (hG : d.IsLevelMap ε G) (hk : d.IsComplement k) (hθ : d.IsAngleLift ε G k θ γ)
    {p : Plane} (ht : Tendsto v.par atTop (𝓝 (0,p))) (hg : Gain d (d.sigmaMode G)) (m : ℝ) :
    ∃ b : ℝ, 1 < b ∧ q.scale.Jet q.x b (fun i z =>
      (slopeC d θ γ (v.par i).2 (z,m) : ℂ) * d.sourceMode G (q.n i) (z,m)) := by
  obtain ⟨b,hb,hb',hs⟩ := hg
  have hu := q.scale.limit (u_smooth.continuous.continuousAt.tendsto.comp ht)
  let a (z : ℝ) := ((d.pPrime G (z,m) / d.bRef (z,m) : ℝ) : ℂ)
  have ha : q.scale.Jet q.x 0 (fun _ => a) :=
    q.scale.ordinary (pressure_coeff hv hG ⟨le_rfl,hG.width.le⟩ m) q.central
      ((q.levels hG.width).mono fun _ hi => pressure_coeff hv hG hi m)
  let E (i : ℕ) : Modes := fun n y =>
    (d.phaseCoeff θ γ (v.r i) y : ℂ) * (Complex.I * n) * d.sourceMode G n y +
      ((d.pPrime G y / d.bRef y : ℝ) : ℂ) * d.sigmaMode G n y
  have he := q.component (by norm_num : (0:ℝ) < 2)
    (phase_source hC hJ2 d hv hj k hk ε G hG θ γ hθ)
    (p := fun i => (v.J i,E i)) (v.ok.mono fun _ hi => ⟨⟨_,_,hi.1,rfl⟩,hi.2⟩) (fun _ => m)
  refine ⟨b,hb,(((he.weaken hb').sub ((hs q (fun _ => m)).left ha)).left (hu.jet _)).congr ?_⟩
  filter_upwards [v.ok] with i hi
  filter_upwards [hi.1.open'.mem_nhds hi.2] with z hz
  simp only [a,E,add_sub_cancel_right,Function.comp_apply,Active.par,u_param _ (q.ne i)]
  rw [show (param (v.r i) (q.n i)).2 = direction (v.r i) from rfl,
    direction_C hθ _ (hi.1.mem_strip hz),Complex.ofReal_div,modeMu]
  have h1 := Complex.ofReal_ne_zero.mpr (slopeNorm_pos (v.r i)).ne'
  have h2 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr (q.ne i) : (q.n i : ℂ) ≠ 0)
  rw [← div_eq_inv_mul,div_eq_iff (mul_ne_zero h1 h2)]
  field_simp

end QS.FrontierSeq
