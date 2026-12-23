module

public import QS.Proofs.FlatFrontierSigmaGain
public import QS.Proofs.FlatFrontierSourceTest
import QS.Proofs.FlatFrontierComponents
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A large second source would force all derivatives of a phase coefficient to vanish,
contradicting the nonzero derivative from `IsodynamicJoinShear`. -/

public section

namespace QS.FrontierSeq

open Set Filter Topology FlatCollar FrontierRows FlatFrontierComponents FrontierShell FrontierStrip
open scoped ContDiff

variable {W : Model} {d : FlatCollar} {ε₀ ε : ℝ} {G : E3 → E3}
  {k : ℤ × ℤ} {θ γ : Plane → ℝ} {q : Sample d}

theorem Active.source_contra (v : Active q ε₀ k) (hJ2 : IsodynamicJoinShear)
    (hC : FlatFrontierEstimates) (hv : d.Valid) (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n)
    (hG : d.IsLevelMap ε₀ G) (hk : d.IsComplement k) (hθ : d.IsAngleLift ε₀ G k θ γ)
    {p : Plane} (hp : Direction p) (ht : Tendsto v.par atTop (𝓝 (0,p)))
    (hg : Gain d (d.sigmaMode G)) (hh : d.ModeBound 1 {d.sourceMode G})
    (hbig : q.Big (d.sourceMode G)) : False := by
  obtain ⟨b,hb,he⟩ := v.source_test hJ2 hC hv hj hG hk hθ ht hg 0
  let f (z : Param × ℝ) := (slopeC d θ γ z.1.2 (z.2,0) : ℂ)
  have hs (r : Param) {x : ℝ} (hx : x ∈ Icc 0 ε₀) : ContDiffAt ℝ ∞ f (r,x) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _
      ((slopeC_smooth hv hG hk hθ (p := r.2) (y := (x,0)) hx).comp (r,x)
        (contDiffAt_fst.snd.prodMk (contDiffAt_snd.prodMk contDiffAt_const)))
  obtain ⟨j,hj'⟩ := (slopeC_visible hv hG hk hθ hC hJ2 hj hp 0).ne
  refine hj' (force_flat (f := f) ht q.central (hs _ ⟨le_rfl,hG.width.le⟩)
    ((q.levels hG.width).mono fun _ hi => hs _ hi) hb (q.mode zero_lt_one hh (fun _ => 0))
    hbig.recip ?_ he j)
  filter_upwards [v.ok] with i hi
  have H := phase_mode hv hG hk hθ hv.source_smooth.continuousOn hi.1.source (q.n i)
    (ψ := q.x i) ⟨hi.2,hi.1.mem_strip hi.2⟩ 0 (q.m i)
  have hn := norm_ne_zero_iff.mpr (hbig.1 i)
  rw [norm_mul,norm_inv]
  unfold sourceMode sourceG
  rw [H,norm_mul]
  simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  exact inv_mul_cancel₀ hn

theorem sources_gain (hJ1 : IsodynamicJoinGeometry) (hJ2 : IsodynamicJoinShear)
    (hC : FlatFrontierEstimates) (hv : d.Valid) (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n)
    (hG : d.IsLevelMap ε₀ G) (hk : d.IsComplement k) (hθ : d.IsAngleLift ε₀ G k θ γ)
    (hw : FrontierRows.Valid W d ε₀ ε G k θ γ)
    (hl : W.lead = principal d θ γ) (hpiv : Pivot W d) :
    Gain d (d.sigmaMode G) ∧ Gain d (d.sourceMode G) := by
  obtain ⟨hF,-,-,-,hσ,hs,hc,-⟩ := hC d hv hj
  have hg := gain hv (f := d.sigmaMode G) (read_modes hv hG hc hv.sigma_smooth hσ)
    (sigma_gain hJ1 hJ2 hC hv hj hG hk hθ hw hl hpiv)
  have hh : d.ModeBound 1 {d.sourceMode G} := read_modes hv hG hc hv.source_smooth hs
  refine ⟨hg,gain hv hh (improves_of_test hv hF (mode_zero hh _) ?_)⟩
  intro q _ hbig
  obtain ⟨v⟩ := Sample.selected hJ2 hv hj hG hk hc hv.source_smooth hs (Or.inr rfl) hbig
  obtain ⟨p,hp,φ,hφ,ht⟩ := v.limit
  exact (v.sub φ hφ).source_contra hJ2 hC hv hj hG hk hθ hp ht hg hh (hbig.sub φ hφ)

end QS.FrontierSeq
