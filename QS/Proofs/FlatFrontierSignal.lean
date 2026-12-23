module

public import QS.Proofs.FlatFrontierMarked
public import QS.Proofs.FlatFrontierPoincare
import QS.Proofs.AngularDefectFlow
import QS.Proofs.FlatFrontierDisplace
import QS.Proofs.FlatFrontierEstimatesMean
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.FlatFrontierEstimatesPhysical
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Read marked derivatives at the level map. Azimuthal derivatives
are exactly the marked Z derivatives, including at the ends of the strip. -/

@[expose] public section

namespace QS.FrontierMarked

open Set Filter Topology FlatCollar FrontierPeriodic
open scoped ContDiff

noncomputable def read (d : FlatCollar) (G : E3 → E3) (f : E3 → ℝ) : Signal :=
  fun y => (f (G (d.χ y)) : ℂ)

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3}
    (hG : d.IsLevelMap ε G) {f g : E3 → ℝ}
include hv hG

theorem read_bound (hC : d.ClosureRules) (hf : ContDiffOn ℝ ∞ f d.V)
    (hb : d.ScalarBound 1 f) : d.Bound 1 {read d G f} := by
  have he := hC.weaken _ (FlatFrontierLevel.displaced hv hC hG.near hf hb)
  have h := d.bound_add₁ he hb
  have hfun : (fun y => ((f (G (d.χ y)) - f (d.χ y) : ℝ) : ℂ)) +
      (fun y => (f (d.χ y) : ℂ)) = read d G f := by
    funext y
    simp [read]
  rwa [hfun] at h

theorem box_of_level {y : Domain} (hy : y.1 ∈ Icc 0 ε) : y ∈ d.box :=
  ⟨⟨(neg_nonpos.mpr hv.width.le).trans hy.1, hy.2.trans hG.le_width⟩, trivial⟩

theorem read_smooth {J : Set ℝ} (hJ : J ⊆ Icc 0 ε) (hf : ContDiffOn ℝ ∞ f d.V) :
    Smooth J (read d G f) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨U, hU, hsub, hs⟩ := hG.smooth
    have hm : d.χ y ∈ d.slab ε := ⟨y, ⟨hJ hy,trivial⟩,rfl⟩
    have hχ := (hv.chart _ (box_of_level hv hG (hJ hy))).1
    have hgg := hs.contDiffAt (hU.mem_nhds (hsub hm))
    have hff := hf.contDiffAt (hv.frontier.band.label.isOpen.mem_nhds (hG.maps _ hm))
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp y (hff.comp y (hgg.comp y hχ))
  · simp only [read, d.chart_add_two_pi hv (box_of_level hv hG (hJ hy))]

theorem read_deriv (hf : ContDiffOn ℝ ∞ f d.V) {y : Domain} (hy : y.1 ∈ Icc 0 ε) :
    dir FrontierPeriodic.e (read d G f) y = read d G (step d (z d) f) y := by
  let x := G (d.χ y)
  have hm : d.χ y ∈ d.slab ε := ⟨y,⟨hy,trivial⟩,rfl⟩
  have hx : x ∈ d.V := hG.maps _ hm
  have hΦ := hv.frontier.translation.action
  have he : (fun s : ℝ => read d G f (y+s • FrontierPeriodic.e)) = fun s => (f (d.Φ s x) : ℂ) := by
    funext s
    have he' : s • FrontierPeriodic.e = ((0,0,s) : Domain) := by simp [FrontierPeriodic.e]
    unfold read
    rw [he', ← d.chart_rotate hv (box_of_level hv hG hy).1 s, hG.equivariant _ hm]
  have h1 := along (read_smooth hv hG (J := Icc 0 ε) subset_rfl hf)
    (g := dir FrontierPeriodic.e (read d G f)) (fun _ _ => rfl) hy 0
  rw [zero_smul,add_zero,he] at h1
  have hd := (hf.contDiffAt (hv.frontier.band.label.isOpen.mem_nhds
    (hΦ.mem hx 0))).differentiableAt (by simp)
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hΦ.hasDerivAt_comp hx hd)
  rw [hΦ.zero _ hx] at h2
  have hz : d.Z x = axis d (z d) x := Translation.gen_eq hv.frontier.band hv.frontier.translation hx
  rw [hz] at h2
  exact h1.unique h2

theorem read_primitive (hg : ContDiffOn ℝ ∞ g d.V)
    (he : ∀ x ∈ d.V, step d (z d) g x = f x)
    {y : Domain} (hy : y.1 ∈ Icc 0 ε) : dir FrontierPeriodic.e (read d G g) y = read d G f y := by
  rw [read_deriv hv hG hg hy]
  exact congrArg Complex.ofReal (he _ (hG.maps _ ⟨y,⟨hy,trivial⟩,rfl⟩))

theorem read_slope (hf : ContDiffOn ℝ ∞ f d.V) {J : Set ℝ} {k : ℤ × ℤ} {r : ℝ}
    (hJ : d.IsSlopeComponent ε k J r) (hi : d.SlopeInvariant J k r f)
    {y : Domain} (hy : y.1 ∈ J) :
    read d G (step d k f) y = -r • dir FrontierPeriodic.e (read d G f) y := by
  have hy' := hJ.mem_strip hy
  have hm : d.χ y ∈ d.slab ε := ⟨y,⟨hy',trivial⟩,rfl⟩
  have hJ' : d.Ψ (G (d.χ y)) ∈ J := by
    rw [hG.level _ hm, (hv.chart _ (box_of_level hv hG hy')).2.2.2.1]
    exact hy
  rw [read_deriv hv hG hf hy']
  simp only [read, slope_eq hv hf hi (hG.maps _ hm) hJ', Complex.ofReal_mul, Complex.real_smul]

theorem read_slope_norm (hf : ContDiffOn ℝ ∞ f d.V)
    {J : Set ℝ} {k : ℤ × ℤ} {r : ℝ}
    (hJ : d.IsSlopeComponent ε k J r) (hi : d.SlopeInvariant J k r f)
    {y : Domain} (hy : y.1 ∈ J) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (read d G (step d k f)) y‖ =
      |r| * ‖iteratedFDeriv ℝ i (dir FrontierPeriodic.e (read d G f)) y‖ := by
  have he : read d G (step d k f) =ᶠ[𝓝 y] (-r) • dir FrontierPeriodic.e (read d G f) :=
    (coord_near hJ.open' hy).mono fun _ hz => read_slope hv hG hf hJ hi hz
  have hs := (read_smooth hv hG (J := J) (fun _ => hJ.mem_strip) hf).dir hJ.open' FrontierPeriodic.e
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds,
    iteratedFDeriv_const_smul_apply (contDiffAt_infty.mp (hs.smooth _ hy) i),
    norm_smul, Real.norm_eq_abs, abs_neg]

end QS.FrontierMarked
