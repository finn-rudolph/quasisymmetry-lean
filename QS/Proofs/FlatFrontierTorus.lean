module

public import QS.Proofs.FlatFrontierShearJet
public import QS.Proofs.FlatFrontierDirections
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Periodic lifts supply the uniform bound used by shear. The zero
mean is enforced by exhibiting a periodic primitive for the magnetic form. -/

@[expose] public section

namespace QS.FrontierJets

open Set Real FlatCollar Filter Topology
open scoped ContDiff

/-- Smooth near the full plane with the marked angle periods. -/
structure Torus (t : ℝ) (f : Field) : Prop where
  smooth : ∀ u, ∀ᶠ z in 𝓝 (t,u), ContDiffAt ℝ ∞ f z
  periodic : ∀ u k, ∀ᶠ r in 𝓝 t, f (r,u + (2 * π) • intVec k) = f (r,u)

variable {t : ℝ} {f g : Field}

namespace Torus

theorem periodic_jet (hf : Torus t f) (n : ℕ) (u k) :
    jet f n (t,u + (2 * π) • intVec k) = jet f n (t,u) := by
  rw [jet_eq (hf.smooth _), jet_eq (hf.smooth _)]
  exact Filter.EventuallyEq.iteratedDeriv_eq n (hf.periodic u k)

theorem bounded (hf : Torus t f) (n : ℕ) : ∃ C : ℝ, ∀ u, jet f n (t,u) ≤ C := by
  let K := Icc 0 (2*π) ×ˢ Icc 0 (2*π)
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hs : ContinuousOn (fun u => jet f n (t,u)) K := fun u _ =>
    ((smooth_jet (hf.smooth u).self_of_nhds n).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hs
  refine ⟨C, ?_⟩
  rintro ⟨x,y⟩
  have h1 : Function.Periodic (fun r => jet f n (t,r,y)) (2*π) := by
    intro r
    simpa [intVec] using hf.periodic_jet n (r,y) (1,0)
  obtain ⟨x',hx,ex⟩ := h1.exists_mem_Ico₀ two_pi_pos x
  have h2 : Function.Periodic (fun r => jet f n (t,x',r)) (2*π) := by
    intro r
    simpa [intVec] using hf.periodic_jet n (x',r) (0,1)
  obtain ⟨y',hy,ey⟩ := h2.exists_mem_Ico₀ two_pi_pos y
  rw [ex,ey]
  exact (le_abs_self _).trans (hC (x',y') ⟨⟨hx.1,hx.2.le⟩,hy.1,hy.2.le⟩)

theorem pull {d : FlatCollar} (hv : d.Valid) {h : E3 → ℝ} (hh : ContDiffOn ℝ ∞ h d.V)
    (ht : t ∈ d.I) : Torus t (h ∘ Function.uncurry d.X) := by
  refine ⟨smooth_pull_near hv hh ht, fun u k => ?_⟩
  filter_upwards [hv.frontier.band.label.interval_open.mem_nhds ht] with r hr
  exact congrArg h (FlatFrontierComponents.period_shift hv hr u k)

end Torus

noncomputable def delta (w : ℝ × ℝ) (f : Field) (p : Coord) :=
  f (p + (0,w)) - f p

theorem Torus.delta (hf : Torus t f) (w : ℝ × ℝ) : Torus t (delta w f) := by
  constructor
  · intro u
    have hc : Tendsto (fun p : Coord => p + (0,w)) (𝓝 (t,u)) (𝓝 (t,u+w)) := by
      simpa using! (continuousAt_id.add (continuousAt_const (y := ((0,w) : Coord)))
        (x := (t,u))).tendsto
    filter_upwards [hf.smooth u, hc.eventually (hf.smooth (u+w))] with z hz hz'
    exact (hz'.comp z (contDiffAt_id.add contDiffAt_const)).sub hz
  · intro u k
    filter_upwards [hf.periodic u k, hf.periodic (u+w) k] with r hr hr'
    change f (r+0,u+(2*π) • intVec k+w) - f (r,u+(2*π) • intVec k) =
      f (r+0,u+w) - f (r,u)
    rw [add_zero, add_right_comm u _ w, hr, hr']

theorem D_delta {p : Coord} {w : ℝ × ℝ} (hs : ContDiffAt ℝ ∞ f p)
    (hs' : ContDiffAt ℝ ∞ f (p + (0,w))) (v : Coord) :
    D v (delta w f) p = D v f (p + (0,w)) - D v f p := by
  have h := ((hs'.differentiableAt (by simp)).hasFDerivAt.comp p
    ((hasFDerivAt_id p).add_const ((0,w) : Coord))).sub
      (hs.differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun h.fderiv v

theorem shear_flat {a b : ℝ → ℝ} (ha : ContDiffAt ℝ ∞ a t) (hb : ContDiffAt ℝ ∞ b t)
    (hdet : a t * deriv b t - b t * deriv a t ≠ 0)
    (hf : Torus t f) (hg : Torus t g) (k : ℤ × ℤ)
    (hprim : ∀ u, ∀ᶠ z in 𝓝 (t,u), f z = D (0,intVec k) g z)
    (he : ∀ u i, iteratedDeriv i (fun r => transport a b f (r,u)) t = 0) :
    ∀ n u, jet f n (t,u) = 0 := by
  have hz := shear_jet ha hb hdet hf.smooth hf.bounded he
  intro n u
  have hp (v) : D (0,intVec k) (jet g n) (t,v) = jet f n (t,v) := by
    rw [← jet_D (hg.smooth v)]
    rw [jet_eq ((hg.smooth v).mono fun _ h => smooth_D h _), jet_eq (hf.smooth v)]
    apply Filter.EventuallyEq.iteratedDeriv_eq
    have hc : ContinuousAt (fun r => (r,v)) t := continuousAt_id.prodMk continuousAt_const
    exact hc.tendsto.eventually (hprim v) |>.mono fun _ hr => hr.symm
  apply zero_of_bounded (fun v => smooth_jet (hg.smooth v).self_of_nhds n) (hg.bounded n)
    (u := u) (v := intVec k)
  intro z
  rw [hp, affine_line (fun p => smooth_jet (hf.smooth p).self_of_nhds n)
    (fun s => hz n _ (intVec k)) z, mul_zero, add_zero]

end QS.FrontierJets
