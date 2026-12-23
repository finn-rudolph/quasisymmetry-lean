module

public import QS.Proofs.FlatFrontierTransport
public import QS.Proofs.FlatFrontierLineOpen
import QS.Proofs.FlatFrontierMagnetic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Apply the same shear argument to the magnetic coefficient and to
its finite angle difference. In particular no density theorem for irrational
surfaces is needed. -/

public section

namespace QS.FrontierJets

open Set Filter Topology JointBoozer FlatCollar
open scoped ContDiff

private theorem i_zero (t : ℝ) (n : ℕ) : iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) t = 0 := by
  induction n with
  | zero => rw [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ', show deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 by ext; simp]
    exact ih

variable {d : FlatCollar} (hv : d.Valid) {t : ℝ} (ht : t ∈ d.I)
include hv ht

theorem l_invariant (hs : shears d t) {k : ℤ × ℤ} {r : ℝ} (h : Line d k t r)
    (u : ℝ × ℝ) (a : ℝ) : d.l (d.X t (u+a • d.slopeDir k r)) = d.l (d.X t u) := by
  let w := a • d.slopeDir k r
  let f := d.l ∘ Function.uncurry d.X
  have hf : Torus t f := Torus.pull hv hv.smooth_l ht
  have hg := mag_torus hv ht
  have hprim (v) : ∀ᶠ z in 𝓝 (t,v), delta w f z = D (0,d.zDir) (delta w (magForm d)) z := by
    have hc : Tendsto (fun p : Coord => p+(0,w)) (𝓝 (t,v)) (𝓝 (t,v+w)) := by
      simpa using! (continuousAt_id.add (continuousAt_const (y := ((0,w) : Coord)))
        (x := (t,v))).tendsto
    filter_upwards [hg.smooth v, hc.eventually (hg.smooth (v+w)), magnetic_near hv ht v,
      hc.eventually (magnetic_near hv ht (v+w))] with z h1 h2 h3 h4
    rw [D_delta (w := w) h1 h2]
    exact congrArg₂ (· - ·) h4 h3
  have ho := hv.frontier.band.label.interval_open.mem_nhds ht
  have he (v : ℝ × ℝ) : (fun s => transport (A d) (B d) (delta w f) (s,v)) =ᶠ[𝓝 t]
      fun _ => (0:ℝ) := by
    filter_upwards [ho,h] with s hI hi
    have h1 := smooth_pull hv hv.smooth_l hI v
    have h2 : ContDiffAt ℝ ∞ f (((s,v) : Coord)+(0,w)) := by
      simpa using smooth_pull hv hv.smooth_l hI (v+w)
    change D (0,A d s,B d s) (delta w f) (s,v) = 0
    rw [D_delta (w := w) h1 h2]
    simp only [Prod.mk_add_mk, add_zero]
    change transport (A d) (B d) f (s,v+w) - transport (A d) (B d) f (s,v) = 0
    unfold f w
    rw [l_transport hv hI, l_transport hv hI, sigma_shift hv hI hi]
    simp only [forcing, hi v a, sub_self]
  have hz := shear_flat ((smooth_A hv).contDiffAt ho) ((smooth_B hv).contDiffAt ho) hs
    (hf.delta w) (hg.delta w) (d.N,d.M) hprim
    (fun v i => ((he v).iteratedDeriv_eq i).trans (i_zero t i)) 0 u
  change d.l (d.X (t+0) (u+w)) - d.l (d.X t u) = 0 at hz
  rw [add_zero] at hz
  exact sub_eq_zero.mp hz

theorem source_invariant (hs : shears d t) {k : ℤ × ℤ} {r : ℝ} (h : Line d k t r)
    (u : ℝ × ℝ) (a : ℝ) : d.source (d.X t (u+a • d.slopeDir k r)) = d.source (d.X t u) := by
  have hm := chart_mem (hv.frontier.translation.family.chart t ht)
  unfold source
  rw [(hm _).2, (hm u).2, l_invariant hv ht hs h]

theorem sigma_flat_marked (hz : ∀ u j, iteratedFDeriv ℝ j d.sigmaA (d.X t u) = 0)
    (u : ℝ × ℝ) (j : ℕ) : iteratedDeriv j (fun s => d.sigmaA (d.X s u)) t = 0 := by
  have hL := hv.frontier.band.label
  have hX := hv.frontier.translation.family
  have h := flat_comp hL.isOpen hv.sigma_smooth (contDiffAt_base hL.interval_open hX ht u)
    (chart_mem (hX.chart t ht) u).1 (hz u) j
  rw [iteratedDeriv_eq_iteratedFDeriv]
  exact DFunLike.congr_fun h _

theorem l_jet_zero (hs : shears d t) (hz : ∀ u j, iteratedFDeriv ℝ j d.sigmaA (d.X t u) = 0) :
    ∀ n u, jet (d.l ∘ Function.uncurry d.X) n (t,u) = 0 := by
  have ho := hv.frontier.band.label.interval_open.mem_nhds ht
  refine shear_flat ((smooth_A hv).contDiffAt ho) ((smooth_B hv).contDiffAt ho) hs
    (Torus.pull hv hv.smooth_l ht) (mag_torus hv ht) (d.N,d.M) (magnetic_near hv ht) ?_
  intro u i
  have he : (fun r => transport (A d) (B d) (d.l ∘ Function.uncurry d.X) (r,u)) =ᶠ[𝓝 t]
      (forcing d u * fun r => d.sigmaA (d.X r u)) :=
    eventually_of_mem ho fun _ hr => l_transport hv hr u
  have hσ : ContDiffAt ℝ ∞ (fun r => d.sigmaA (d.X r u)) t :=
    (smooth_pull hv hv.sigma_smooth ht u).comp (f := fun r => (r,u)) t (contDiffAt_id.prodMk contDiffAt_const)
  rw [he.iteratedDeriv_eq, first_product (smooth_forcing hv ht u) hσ
    (fun j _ => sigma_flat_marked hv ht hz u j), sigma_flat_marked hv ht hz u, mul_zero]

theorem source_flat (hs : shears d t) (hz : ∀ u j, iteratedFDeriv ℝ j d.sigmaA (d.X t u) = 0)
    (u : ℝ × ℝ) (n : ℕ) : iteratedFDeriv ℝ n d.source (d.X t u) = 0 := by
  refine flat_phys hv hv.source_smooth ht ?_ u n
  intro i v
  have ho := hv.frontier.band.label.interval_open.mem_nhds ht
  have h0 (j) : iteratedDeriv j (fun r => d.l (d.X r v)) t = 0 :=
    (jet_eq (smooth_pull_near hv hv.smooth_l ht v) j).symm.trans (l_jet_zero hv ht hs hz j v)
  have he : (fun r => d.source (d.X r v)) =ᶠ[𝓝 t]
      ((fun r => -(d.w r)⁻¹) * fun r => d.l (d.X r v)) := by
    filter_upwards [ho] with r hr
    simp only [source, (chart_mem (hv.frontier.translation.family.chart r hr) v).2, Pi.mul_apply,
      div_eq_inv_mul, neg_mul, mul_neg]
  have hw : ContDiffAt ℝ ∞ (fun r => -(d.w r)⁻¹) t :=
    ((hv.speed.contDiffAt ho).inv (hv.positive t ht).ne').neg
  have hl : ContDiffAt ℝ ∞ (fun r => d.l (d.X r v)) t :=
    (smooth_pull hv hv.smooth_l ht v).comp (f := fun r => (r,v)) t (contDiffAt_id.prodMk contDiffAt_const)
  rw [jet_eq (smooth_pull_near hv hv.source_smooth ht v)]
  change iteratedDeriv i (fun r => d.source (d.X r v)) t = 0
  rw [he.iteratedDeriv_eq, first_product hw hl (fun j _ => h0 j), h0, mul_zero]

end QS.FrontierJets
