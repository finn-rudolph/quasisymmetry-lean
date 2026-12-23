module

public import QS.Proofs.FlatFrontierActive
public import QS.Proofs.FamilyTranslationBasic
import QS.Proofs.FlatFrontierDisplace
import QS.Proofs.FlatFrontierEstimatesPhysical
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.JointBoozerActionVector
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Smooth vector fields representing the fixed marked translations.
They commute and preserve the linear slab estimates under differentiation. -/

@[expose] public section

namespace QS.FrontierMarked

open Set Filter Topology JointBoozer FlatCollar Translation FrontierJets RegularAction
open scoped ContDiff

noncomputable def axis (d : FlatCollar) (k : ℤ × ℤ) (x : E3) : E3 :=
  frameField d.B d.s (pairProf d.B d.X k.2 k.1 (d.s x)) (speedProf d.B d.s d.X k.2 k.1 (d.s x)) x

noncomputable def step (d : FlatCollar) (k : ℤ × ℤ) (f : E3 → ℝ) (x : E3) :=
  fderiv ℝ f x (axis d k x)

noncomputable def z (d : FlatCollar) := (d.N,d.M)

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem smooth_axis (k : ℤ × ℤ) : ContDiffOn ℝ ∞ (axis d k) d.V := by
  intro x hx
  have hb := hv.frontier.band
  have ha := hv.frontier.translation.family
  have hB := (frameHyp_of_band hb).contDiffAt_field hx
  have hs := (frameHyp_of_band hb).contDiffAt_label hx
  have hn := hb.equilibrium.nonzero x hx
  have ht := hb.label.interval_open.mem_nhds (mem_I hb hx)
  have hc := ((contDiffOn_pairProf hb ha (M := k.2) (N := k.1)).contDiffAt ht).comp x hs
  have hd := ((contDiffOn_speedProf hb ha (M := k.2) (N := k.1)).contDiffAt ht).comp x hs
  have hg := contDiffAt_gradient (n := ∞) hs
  exact (((hB.norm_sq ℝ).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).smul
    ((hc.smul hB).add (hd.smul (contDiffAt_cross hg hB)))).contDiffWithinAt

theorem smooth_step (k : ℤ × ℤ) {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f d.V) :
    ContDiffOn ℝ ∞ (step d k f) d.V :=
  (hf.fderiv_of_isOpen hv.frontier.band.label.isOpen (by simp : ∞ + 1 ≤ ∞)).clm_apply
    (smooth_axis hv k)

theorem step_bound (k : ℤ × ℤ) {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f d.V)
    (h : d.ScalarBound 1 f) : d.ScalarBound 1 (step d k f) := by
  let g (x) := (f x : ℂ)
  have hg : ContDiffOn ℝ ∞ g d.V := Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have hb := d.bound_physical_deriv hv hg (smooth_axis hv k) h
  refine d.bound_congr ?_ hb
  intro y hy
  have hx := hv.sub (hv.chart _ (d.mem_box_of_abs_lt hy)).2.2.1
  have hd := (hf.contDiffAt (hv.frontier.band.label.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have he : fderiv ℝ g (d.χ y) = Complex.ofRealCLM.comp (fderiv ℝ f (d.χ y)) :=
    (Complex.ofRealCLM.comp_hasFDerivAt hd.hasFDerivAt).fderiv
  rw [he]
  rfl

theorem step_chart {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f d.V) {t : ℝ} (ht : t ∈ d.I)
    (k : ℤ × ℤ) (u : ℝ × ℝ) :
    step d k f (d.X t u) = D (0,intVec k) (f ∘ Function.uncurry d.X) (t,u) := by
  have hc := hv.frontier.translation.family.chart t ht
  rw [D_pull hv hf ht, chart_fderiv_val (frameHyp_of_band hv.frontier.band) hc]
  unfold step axis
  rw [(chart_mem hc u).2]
  rfl

theorem step_comm {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f d.V)
    (k m : ℤ × ℤ) {x : E3} (hx : x ∈ d.V) :
    step d k (step d m f) x = step d m (step d k f) x := by
  obtain ⟨t,ht,u,rfl⟩ := exists_chart hv.frontier.band hv.frontier.translation.family hx
  have he (v w : ℤ × ℤ) :
      step d v (step d w f) (d.X t u) =
        D (0,intVec v) (D (0,intVec w) (f ∘ Function.uncurry d.X)) (t,u) := by
    have hg : (step d w f ∘ Function.uncurry d.X) =ᶠ[𝓝 (t,u)]
        D (0,intVec w) (f ∘ Function.uncurry d.X) := by
      filter_upwards [continuousAt_fst.preimage_mem_nhds
        (hv.frontier.band.label.interval_open.mem_nhds ht)] with y hy
      exact step_chart hv hf hy w y.2
    rw [step_chart hv (smooth_step hv w hf) ht]
    exact DFunLike.congr_fun hg.fderiv_eq _
  rw [he, he]
  exact D_comm (smooth_pull hv hf ht u) _ _

theorem step_invariant {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f d.V) {k : ℤ × ℤ} {r : ℝ}
    {J : Set ℝ} (hi : d.SlopeInvariant J k r f) (m : ℤ × ℤ) :
    d.SlopeInvariant J k r (step d m f) := by
  intro t ht u hu a
  let F := f ∘ Function.uncurry d.X
  have he : (fun b : ℝ => F (t,u + a • d.slopeDir k r + (b-0) • intVec m)) =
      fun b : ℝ => F (t,u + (b-0) • intVec m) := by
    funext b
    rw [add_right_comm u]
    exact hi t ht _ (by rw [FlatFrontierComponents.flux_const hv ht _ u]; exact hu) a
  have hl := line_deriv (smooth_pull hv hf ht (u+a • d.slopeDir k r)) (intVec m) 0
  rw [he] at hl
  rw [step_chart hv hf ht, step_chart hv hf ht]
  exact hl.unique (line_deriv (smooth_pull hv hf ht u) (intVec m) 0)

theorem slope_eq {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f d.V) {k : ℤ × ℤ} {r : ℝ}
    {J : Set ℝ} (hi : d.SlopeInvariant J k r f) {x : E3} (hx : x ∈ d.V) (hxJ : d.Ψ x ∈ J) :
    step d k f x = -r * step d (z d) f x := by
  obtain ⟨t,ht,u,rfl⟩ := exists_chart hv.frontier.band hv.frontier.translation.family hx
  have he := D_zero_of_constant (smooth_pull hv hf ht u)
    (v := d.slopeDir k r) (fun a => hi t ht u hxJ a)
  have hl : ((0,d.slopeDir k r) : Coord) =
      (0,intVec k) + r • ((0,intVec (z d)) : Coord) := by
    ext <;> simp [slopeDir, z, intVec, zDir]
  rw [hl, D, map_add, map_smul, smul_eq_mul] at he
  rw [step_chart hv hf ht, step_chart hv hf ht, neg_mul]
  exact eq_neg_of_add_eq_zero_left he

end QS.FrontierMarked
