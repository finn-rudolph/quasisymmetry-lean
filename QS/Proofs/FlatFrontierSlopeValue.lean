module

public import QS.Proofs.FlatFrontierJoinShell
public import QS.Proofs.FlatFrontierPitchDerivative
public import QS.Proofs.FlatFrontierSeqElim
public import QS.Proofs.FlatFrontierFiniteJet
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Exact normalized phase at the join and the simple zero of its
coefficient, including the two vertical limits of the trial directions. -/

public section

namespace QS.FrontierShell

open Set Filter Topology FlatCollar FrontierRows FrontierStrip FrontierSeq FrontierMarked
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)

include hv

theorem slopeQ_smooth (m : ℝ) : ContDiffAt ℝ ∞ (fun z => slopeQ d (z,m)) 0 := by
  let y : Plane := (0,m)
  have hy : y.1 ∈ Icc 0 d.ε := ⟨le_rfl,hv.width.le⟩
  have he := (over_base hv (le_refl d.ε) hv.regular.smooth_ell).smooth _ hy
  have ha := (over_base hv (le_refl d.ε) hv.regular.smooth_eta).smooth _ hy
  have hs : ContDiffAt ℝ ∞ (slopeQ d) y :=
    (contDiffAt_const.add ha).div (contDiffAt_const.mul he)
      (mul_ne_zero (by norm_num) (hv.regular.ell_pos (regular hv m)).ne')
  exact hs.comp 0 (f := fun z => (z,m)) (contDiffAt_id.prodMk contDiffAt_const)

theorem slopeQ_pos (m : ℝ) : 0 < slopeQ d (0,m) := by
  have hl := hv.regular.ell_pos (regular hv m)
  have hr := hv.regular.rho_pos (regular hv m)
  have he : 0 ≤ d.frame.η (d.base (0,m)) := by
    rw [Meridian.η,Meridian.pitch,← mul_div_assoc,← sq]
    positivity
  exact div_pos (by linarith) (mul_pos (by norm_num) hl)

include hG hk hθ

theorem slopeC_smooth {p y : Plane} (hy : y.1 ∈ Icc 0 ε) :
    ContDiffAt ℝ ∞ (fun z : Plane × Plane => slopeC d θ γ z.1 z.2) (p,y) := by
  obtain ⟨ht,hg⟩ := angle_period hv hG hk hθ
  have ht' := ((ht.T hv hG.width hG.le_width).smooth y hy).comp (p,y) contDiffAt_snd
  have hg' := ((hg.T hv hG.width hG.le_width).smooth y hy).comp (p,y) contDiffAt_snd
  have hω := ((over_base hv hG.le_width hv.regular.smooth_omega).smooth y hy).comp (p,y)
    contDiffAt_snd
  exact ((contDiffAt_fst.fst.mul ht').sub (contDiffAt_fst.snd.mul hg')).sub
    (contDiffAt_fst.snd.mul hω)

theorem slopeG_smooth (p : Plane) (m : ℝ) :
    ContDiffAt ℝ ∞ (fun z => slopeG d θ γ p (z,m)) 0 := by
  obtain ⟨ht,hg⟩ := angle_period hv hG hk hθ
  have h0 : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl,hG.width.le⟩
  have ht' := (ht.T hv hG.width hG.le_width).smooth (0,m) h0
  have hg' := (hg.T hv hG.width hG.le_width).smooth (0,m) h0
  have hr := (over_base hv hG.le_width hv.regular.smooth_rho).smooth (0,m) h0
  have he := (over_base hv hG.le_width hv.regular.smooth_ell).smooth (0,m) h0
  have hs : ContDiffAt ℝ ∞ (slopeG d θ γ p) (0,m) :=
    (he.pow 2).mul (((((hr.pow 2).inv
      (pow_ne_zero _ (hv.regular.rho_pos (regular hv m)).ne')).mul contDiffAt_const)).add
        (((contDiffAt_const.mul ht').sub (contDiffAt_const.mul hg')).pow 2))
  exact hs.comp 0 (f := fun z => (z,m)) (contDiffAt_id.prodMk contDiffAt_const)

theorem slopeC_value (p : Plane) (m : ℝ) :
    slopeC d θ γ p (0,m) =
      ‖d.frame.star (d.base (0,m))‖ ^ 2 / d.bRef (0,m) *
        (pitchA d d.t₀ * (p.1 - p.2 * pitchQ d k d.t₀)) := by
  have h0 : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl,hG.width.le⟩
  have ht : d.s (G (d.base (0,m))) = d.t₀ := by
    rw [hG.join _ (by rw [hv.central]; exact on_join hv m)]
    exact (on_join hv m).2
  have h (r : ℝ) := pitch_jet hv hG hk hθ r m 0
  simp only [iteratedDeriv_zero,ht,phaseCoeff,T_linear d _
    ((hθ.smooth_θ (0,m) h0).differentiableAt (by simp))
    ((hθ.smooth_γ (0,m) h0).differentiableAt (by simp))] at h
  unfold slopeC slopeT
  linear_combination p.1 * h 1 + (p.2-p.1) * h 0

theorem slopeC_visible (hC : FlatFrontierEstimates) (hJ2 : IsodynamicJoinShear)
    (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) {p : Plane} (hp : Direction p) (m : ℝ) :
    Visible (fun z => (slopeC d θ γ p (z,m) : ℂ)) := by
  have h0 : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl,hG.width.le⟩
  have hs : ContDiffAt ℝ ∞ (fun z => slopeC d θ γ p (z,m)) 0 :=
    (slopeC_smooth hv hG hk hθ (p := p) (y := (0,m)) h0).comp 0
      (f := fun z => (p,z,m)) (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  refine Visible.of_simple (Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hs) ?_
  intro h
  have hb : d.bRef (0,m) ≠ 0 := (hv.regular.b_pos (regular hv m)).ne'
  have hn : d.frame.star (d.base (0,m)) ≠ 0 := by
    rw [← (central_frame hv hC hj m).2]
    exact hv.frontier.band.equilibrium.nonzero _ (on_join hv m).1
  rw [Complex.ofReal_eq_zero,slopeC_value hv hG hk hθ,
    mul_eq_zero,or_iff_right (div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)) hb),
    mul_eq_zero,or_iff_right (pitchA_ne hv hk hv.frontier.mem),sub_eq_zero] at h
  have hp2 : p.2 ≠ 0 := by
    intro he
    have H := hp.unit
    rw [h,he] at H
    norm_num at H
  have he : (fun z => slopeC d θ γ p (z,m)) =ᶠ[𝓝 0]
      fun z => p.2 * d.phaseCoeff θ γ (pitchQ d k d.t₀) (z,m) := by
    have hu : ContinuousAt (fun z : ℝ => (z,m)) 0 := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hu.tendsto.eventually
      (((hθ.smooth_θ (0,m) h0).of_le (show 1 ≤ ∞ by simp)).eventually (by simp)),
      hu.tendsto.eventually
      (((hθ.smooth_γ (0,m) h0).of_le (show 1 ≤ ∞ by simp)).eventually (by simp))] with z ht hg
    rw [slopeC,slopeT,h,phaseCoeff,T_linear d _ ht.differentiableAt_one hg.differentiableAt_one]
    ring
  rw [((hs.differentiableAt (by simp)).hasDerivAt.ofReal_comp).deriv,
    Complex.ofReal_ne_zero,he.deriv_eq,deriv_const_mul_field]
  exact mul_ne_zero hp2 (phase_simple hv hG hk hθ hJ2 hj m)

end QS.FrontierShell
