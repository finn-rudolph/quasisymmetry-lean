module

public import QS.Proofs.FlatFrontierSeqElim
public import QS.Proofs.FlatFrontierDephase
public import QS.Proofs.FlatFrontierPairDet
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Bringing the two scaled observations to one base and testing a large
source sequence. -/

public section

namespace QS.FrontierSeq

open Set Filter Topology FlatCollar FrontierRows FrontierStrip FrontierPair Scale
open scoped ContDiff

variable {d : FlatCollar} {G : E3 → E3} {ε ε₀ : ℝ} {k : ℤ × ℤ} {q : Sample d}
  {W : Model} {θ γ : Plane → ℝ} {m m₀ : ℝ} {p : Plane}

theorem norm_phase (n : ℤ) (z : ℝ) :
    ‖Complex.exp (Complex.I * (n : ℂ) * (z : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem same_amp (hv : d.Valid) (hG : d.IsLevelMap ε₀ G) (hk : d.IsComplement k)
    (hθ : d.IsAngleLift ε₀ G k θ γ) {J : Set ℝ} {r : ℝ} (hJ : d.IsSlopeComponent ε₀ k J r)
    {x : ℝ} (hx : x ∈ J) (n : ℤ) (m m₀ : ℝ) :
    ‖d.sigmaMode G n (x,m)‖ = ‖d.sigmaMode G n (x,m₀)‖ := by
  have he := FlatFrontierComponents.phase_mode hv hG hk hθ hv.sigma_smooth.continuousOn
    hJ.sigma n (ψ := x) ⟨hx,hJ.mem_strip hx⟩ m m₀
  unfold sigmaMode sigma
  rw [he,norm_mul]
  simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]

namespace Active

variable (v : Active q ε₀ k) (hG : d.IsLevelMap ε₀ G) (hθ : d.IsAngleLift ε₀ G k θ γ)
  (hn : q.scale.Ord 0 (fun i => (q.n i : ℂ))) (hr : q.scale.Ord 0 (fun i => (v.r i : ℂ)))

include hG hθ hn hr

theorem phase (m m₀ : ℝ) :
    q.scale.Jet q.x 0 (fun i => phaseUnit θ γ (v.r i) (q.n i) m m₀) := by
  have h (f : Plane → ℝ) (hf : ∀ y : Plane, y.1 ∈ Icc 0 ε₀ → ContDiffAt ℝ ∞ f y) (a : ℝ) :
      q.scale.Jet q.x 0 (fun _ z => (f (z,a) : ℂ)) := by
    have H (y) (hy : y ∈ Icc 0 ε₀) :
        ContDiffAt ℝ ∞ (fun z => (f (z,a) : ℂ)) y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y
        ((hf (y,a) hy).comp y (contDiffAt_id.prodMk contDiffAt_const))
    exact q.scale.ordinary (H 0 ⟨le_rfl,hG.width.le⟩) q.central
      ((q.levels hG.width).mono fun _ hy => H _ hy)
  have hh (a : ℝ) :
      q.scale.Jet q.x 0 (fun i z => (FlatCollar.phase θ γ (v.r i) (z,a) : ℂ)) := by
    simp only [FlatCollar.phase,Complex.ofReal_sub,Complex.ofReal_mul]
    exact ((h θ hθ.smooth_θ a).left (hr.jet _)).sub (h γ hθ.smooth_γ a)
  have hh' : q.scale.Jet q.x 0 (fun i z => (phaseDiff θ γ (v.r i) m m₀ z : ℂ)) := by
    simp only [phaseDiff,Complex.ofReal_sub]
    exact (hh m).sub (hh m₀)
  exact (hh'.left ((hn.const_mul Complex.I).jet _)).exp_unit
    (Eventually.of_forall fun _ => norm_phase _ _)

theorem obs (hv : d.Valid) (hk : d.IsComplement k)
    (hw : FrontierRows.Valid W d ε₀ ε G k θ γ)
    (he : (W.corner (0,0,m)).det ≠ 0) (m₀ : ℝ) :
    q.scale.Jet q.x 2 (fun i => eval (test W θ γ m m₀) (v.par i)
      (fun z => d.sigmaMode G (q.n i) (z,m₀))) := by
  refine ((v.elim hw he).left (v.phase hG hθ hn hr m m₀)).congr ?_
  filter_upwards [v.ok] with i hi
  filter_upwards [hi.1.open'.mem_nhds hi.2] with z hz
  exact (eval_eq (W := W) (m := m) (m₀ := m₀) hv hG hk hθ hi.1 (q.ne i) hz).symm

theorem pair_contra (hv : d.Valid) (hk : d.IsComplement k)
    (hw : FrontierRows.Valid W d ε₀ ε G k θ γ)
    (h0 : (W.corner (0,0,m₀)).det ≠ 0) (he : (W.corner (0,0,m)).det ≠ 0)
    (hp : Direction p) (hlim : Tendsto v.par atTop (𝓝 (0,p)))
    (hvis : Visible (fun z =>
      (mat (test W θ γ m₀ m₀) (test W θ γ m m₀) ((0,p),z)).det))
    (hσ : d.ModeBound 1 {d.sigmaMode G}) (hbig : q.Big (d.sigmaMode G)) : False := by
  have hpp : ((0:ℂ),p) ∈ boxP := ⟨by simp [disk],hp.mem⟩
  have hx : (0:ℝ) ∈ Icc 0 ε := ⟨le_rfl,hw.width.1.le⟩
  refine obstruction (s := q.scale) hlim q.central
    (test_smooth hw hθ hpp hx h0 m₀) (test_smooth hw hθ hpp hx he m₀) ?_ hvis
    (q.mode zero_lt_one hσ (fun _ => m₀)) hbig.recip ?_
    (v.obs hG hθ hn hr hv hk hw h0 m₀) (v.obs hG hθ hn hr hv hk hw he m₀)
  · filter_upwards [inverse (q := q) hw h0,inverse (q := q) hw he,
      q.levels hw.width.1] with i ha hb hc
    exact ⟨test_smooth hw hθ (v.mem i) hc ha m₀,test_smooth hw hθ (v.mem i) hc hb m₀⟩
  · filter_upwards [v.ok] with i hi
    have hn0 := norm_ne_zero_iff.mpr (hbig.1 i)
    rw [norm_mul,norm_inv,same_amp hv hG hk hθ hi.1 hi.2 _ m₀ (q.m i)]
    exact inv_mul_cancel₀ hn0

end Active

end QS.FrontierSeq
