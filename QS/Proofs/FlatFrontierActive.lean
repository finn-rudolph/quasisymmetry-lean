module

public import QS.Proofs.FlatFrontierDirections
public import QS.Proofs.FlatFrontierJets
import QS.Proofs.FiniteOrderCommonLine
import QS.Proofs.FamilyTranslationBasic
import QS.Proofs.JointBoozerActionVector
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

/-! Test activity with a difference of log-strength at two points of a
translation orbit. This avoids differentiating any orbit averages. -/

@[expose] public section

namespace QS.FrontierJets

open Set Filter Topology JointBoozer FlatCollar
open scoped ContDiff

theorem jet_congr {f g : Field} {p : Coord} (he : f =ᶠ[𝓝 p] g) (n : ℕ) :
    jet f n p = jet g n p := by
  induction n generalizing p with
  | zero => exact he.eq_of_nhds
  | succ n ih =>
    have h : jet f n =ᶠ[𝓝 p] jet g n :=
      he.eventually_nhds.mono fun _ hx => ih hx
    exact DFunLike.congr_fun h.fderiv_eq _

noncomputable def logField (d : FlatCollar) : E3 → ℝ := fun x => Real.log (strengthSq d.B x)

noncomputable def logJet (d : FlatCollar) (n : ℕ) (t : ℝ) (u : ℝ × ℝ) : ℝ :=
  iteratedDeriv n (fun r => logField d (d.X r u)) t

def Varies (d : FlatCollar) (t : ℝ) : Prop :=
  ∃ n u, ∃ a : ℝ, logJet d n t (u + a • d.zDir) ≠ logJet d n t u

def Invariant (d : FlatCollar) (t : ℝ) (v : ℝ × ℝ) : Prop :=
  ∀ u (a : ℝ), strengthSq d.B (d.X t (u + a • v)) = strengthSq d.B (d.X t u)

def Line (d : FlatCollar) (k : ℤ × ℤ) (t : ℝ) (r : ℝ) : Prop :=
  ∀ᶠ z in 𝓝 t, Invariant d z (d.slopeDir k r)

variable {d : FlatCollar} (hv : d.Valid) {t : ℝ}
include hv

theorem smooth_log : ContDiffOn ℝ ∞ (logField d) d.V := by
  have he := hv.frontier.band.equilibrium
  have hs : ContDiffOn ℝ ∞ (strengthSq d.B) d.V :=
    (contDiff_norm_sq ℝ).comp_contDiffOn he.field_smooth
  exact hs.log fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.mpr (he.nonzero x hx))

theorem smooth_log_at (u : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (fun t => logField d (d.X t u)) d.I := fun r hr =>
  ((smooth_pull hv (smooth_log hv) hr u).comp r
    (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt

theorem D_pull {g : E3 → ℝ} (hg : ContDiffOn ℝ ∞ g d.V) (ht : t ∈ d.I)
    (u v : ℝ × ℝ) : D (0,v) (g ∘ Function.uncurry d.X) (t,u) =
      fderiv ℝ g (d.X t u) (fderiv ℝ (d.X t) u v) := by
  have hX := hv.frontier.translation.family
  have hs := (family_contDiffAt hv.frontier.band.label.interval_open hX ht u).differentiableAt
    (by simp)
  have hg' := (hg.contDiffAt (hv.frontier.band.label.isOpen.mem_nhds
    (chart_mem (hX.chart t ht) u).1)).differentiableAt (by simp)
  unfold D
  rw [fderiv_comp (t,u) (f := Function.uncurry d.X) hg' hs, fderiv_slice hs]
  rfl

theorem D_log (ht : t ∈ d.I) (u : ℝ × ℝ) :
    D (0,d.zDir) (logField d ∘ Function.uncurry d.X) (t,u) = d.sigmaA (d.X t u) := by
  rw [D_pull hv (smooth_log hv) ht]
  unfold sigmaA translationSigma
  rw [(Translation.orbit_vec hv.frontier.translation ht u).1]
  rfl

theorem varies_of_sigma (ht : t ∈ d.I) {u : ℝ × ℝ} {j : ℕ}
    (hne : iteratedFDeriv ℝ j d.sigmaA (d.X t u) ≠ 0) : Varies d t := by
  by_contra hn
  unfold Varies at hn
  push Not at hn
  refine hne (flat_phys hv hv.sigma_smooth ht ?_ u j)
  intro n v
  have he : (d.sigmaA ∘ Function.uncurry d.X) =ᶠ[𝓝 (t,v)]
      D (0,d.zDir) (logField d ∘ Function.uncurry d.X) := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds
      (hv.frontier.band.label.interval_open.mem_nhds ht)] with y hy
    exact (D_log hv hy y.2).symm
  have hs := smooth_pull_near hv (smooth_log hv) ht
  rw [jet_congr he, jet_D (hs v)]
  apply D_zero_of_constant (smooth_jet (hs v).self_of_nhds n)
  intro a
  rw [jet_eq (hs _), jet_eq (hs _)]
  exact hn n v a

theorem varying_punctured (ht : t ∈ d.I) (ht' : Varies d t) :
    ∃ δ > 0, Ioo (t - δ) (t + δ) ⊆ d.I ∧
      ∀ z ∈ Ioo (t - δ) (t + δ), z ≠ t → ∃ u v,
        strengthSq d.B (d.X z u) ≠ strengthSq d.B (d.X z v) := by
  classical
  obtain ⟨n, u, a, hn⟩ := ht'
  let v := u + a • d.zDir
  have hne : ∃ j, logJet d j t v ≠ logJet d j t u := ⟨n, hn⟩
  have hmin : ∀ i < Nat.find hne, logJet d i t v = logJet d i t u :=
    fun i hi => not_not.mp (Nat.find_min hne hi)
  have hI := hv.frontier.band.label.interval_open
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hI t ht
  obtain ⟨ε, hε, hl⟩ := CommonLine.ne_near hI ht _ (smooth_log_at hv v)
    (smooth_log_at hv u) hmin (Nat.find_spec hne)
  have hlt : ∀ z ∈ Ioo (t - min ε r) (t + min ε r), |z - t| < min ε r :=
    fun z hz => abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  refine ⟨min ε r, lt_min hε hr, fun z hz => hball ?_, fun z hz hzt => ⟨v,u,?_⟩⟩
  · rw [Metric.mem_ball, Real.dist_eq]
    exact (lt_min_iff.mp (hlt z hz)).2
  · intro he
    exact hl z (abs_pos.mpr (sub_ne_zero.mpr hzt)) (lt_min_iff.mp (hlt z hz)).1
      (congrArg Real.log he)

/-- A line of symmetry on arbitrarily close surfaces fixes all transverse jets. -/
theorem invariant_jets (ht : t ∈ d.I) {v : ℝ × ℝ}
    (h : ∀ ε > 0, ∃ z, 0 < |z - t| ∧ |z - t| < ε ∧ Invariant d z v) (u : ℝ × ℝ) (a : ℝ)
    (n : ℕ) : logJet d n t (u + a • v) = logJet d n t u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine CommonLine.iteratedDeriv_eq_of_close hv.frontier.band.label.interval_open ht
      (smooth_log_at hv _) (smooth_log_at hv _) ih ?_
    intro ε hε
    obtain ⟨z, hz, hz', hI⟩ := h ε hε
    exact ⟨z, hz, hz', congrArg Real.log (hI u a)⟩

end QS.FrontierJets
