module

public import QS.Defs.FlatCollar
import QS.Proofs.JointBoozerActionVector
import QS.Proofs.FlatFrontierEstimatesChart
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Transverse jets commute with fixed angle translations and derivatives.
Vanishing of the transverse jets on a whole angle plane is equivalent to flatness
in the physical chart. -/

@[expose] public section

namespace QS.FrontierJets

open Set Filter Topology JointBoozer FlatCollar
open scoped ContDiff

abbrev Coord := ℝ × ℝ × ℝ
abbrev Field := Coord → ℝ

noncomputable def D (v : Coord) (f : Field) (p : Coord) : ℝ := fderiv ℝ f p v

noncomputable def jet (f : Field) : ℕ → Field
  | 0 => f
  | n+1 => D (1,0) (jet f n)

variable {f : Field} {p : Coord}

theorem smooth_D (h : ContDiffAt ℝ ∞ f p) (v : Coord) : ContDiffAt ℝ ∞ (D v f) p :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem smooth_jet (h : ContDiffAt ℝ ∞ f p) (n : ℕ) : ContDiffAt ℝ ∞ (jet f n) p := by
  induction n with
  | zero => exact h
  | succ n ih => exact smooth_D ih _

theorem D_comm (h : ContDiffAt ℝ ∞ f p) (v w : Coord) :
    D v (D w f) p = D w (D v f) p := by
  have hd := ((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have he (v w : Coord) : D v (D w f) p = fderiv ℝ (fderiv ℝ f) p v w := by
    let L := ContinuousLinearMap.apply ℝ ℝ w
    change fderiv ℝ (L ∘ fderiv ℝ f) p v = _
    rw [(L.comp_hasFDerivAt hd).fderiv]
    rfl
  rw [he, he]
  exact h.isSymmSndFDerivAt (by simp) _ _

theorem jet_D (h : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ f z) (n : ℕ) (v : Coord) :
    jet (D v f) n p = D v (jet f n) p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have he : jet (D v f) n =ᶠ[𝓝 p] D v (jet f n) :=
      h.eventually_nhds.mono fun _ hx => ih hx
    rw [jet, jet, D_comm (smooth_jet h.self_of_nhds n) v (1,0)]
    exact DFunLike.congr_fun he.fderiv_eq _

variable {t : ℝ} {u : ℝ × ℝ}

theorem line_deriv (h : ContDiffAt ℝ ∞ f (t,u)) (v : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun a : ℝ => f (t,u + (a-s) • v)) (D (0,v) f (t,u)) s := by
  have ha : HasDerivAt (fun a : ℝ => (t,u + (a-s) • v)) (0,v) s := by
    simpa using (hasDerivAt_const s t).prodMk
      ((((hasDerivAt_id s).sub_const s).smul_const v).const_add u)
  have he : ContDiffAt ℝ ∞ f (t,u + (s-s) • v) := by simpa
  simpa only [sub_self, zero_smul, add_zero, D, Function.comp_def] using!
    (he.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s ha

theorem jet_eq (h : ∀ᶠ z in 𝓝 (t,u), ContDiffAt ℝ ∞ f z) (n : ℕ) :
    jet f n (t,u) = iteratedDeriv n (fun r => f (r,u)) t := by
  induction n generalizing t with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    have he : (fun r => jet f n (r,u)) =ᶠ[𝓝 t] iteratedDeriv n (fun r => f (r,u)) := by
      have ht : ContinuousAt (fun r => (r,u)) t := continuousAt_id.prodMk continuousAt_const
      filter_upwards [ht.tendsto.eventually h.eventually_nhds] with r hr
      exact ih hr
    have hl : HasDerivAt (fun r => (r,u)) (1,0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const _ _)
    have hd := ((smooth_jet h.self_of_nhds n).differentiableAt (by simp)).hasFDerivAt
    rw [iteratedDeriv_succ, ← he.deriv_eq]
    exact (hd.comp_hasDerivAt t hl).deriv.symm

theorem D_zero_of_constant (h : ContDiffAt ℝ ∞ f (t,u))
    {v : ℝ × ℝ} (he : ∀ a : ℝ, f (t,u + a • v) = f (t,u)) : D (0,v) f (t,u) = 0 := by
  have hl := line_deriv h v 0
  simp only [sub_zero, he] at hl
  exact hl.unique (hasDerivAt_const _ _)

theorem D_zero_of_jet_zero (h : ContDiffAt ℝ ∞ f (t,u)) (hz : ∀ u, f (t,u) = 0)
    (ht : D (1,0) f (t,u) = 0) (v : Coord) : D v f (t,u) = 0 := by
  have ha := D_zero_of_constant h (v := v.2) (fun a => (hz _).trans (hz _).symm)
  change fderiv ℝ f (t,u) (0,v.2) = 0 at ha
  change fderiv ℝ f (t,u) (1,0) = 0 at ht
  change fderiv ℝ f (t,u) v = 0
  rw [show v = v.1 • ((1,0) : Coord) + (0,v.2) by ext <;> simp]
  rw [map_add, map_smul, ht, ha, smul_zero, add_zero]

theorem flat_of_jet_zero (h : ∀ u, ∀ᶠ z in 𝓝 (t,u), ContDiffAt ℝ ∞ f z)
    (hz : ∀ n u, jet f n (t,u) = 0) (u : ℝ × ℝ) (n : ℕ) :
    iteratedFDeriv ℝ n f (t,u) = 0 := by
  induction n generalizing f with
  | zero =>
    rw [← norm_eq_zero, norm_iteratedFDeriv_zero, norm_eq_zero]
    exact hz 0 u
  | succ n ih =>
    ext v
    let w := v (Fin.last n)
    have hD : ∀ i u, jet (D w f) i (t,u) = 0 := by
      intro i a
      rw [jet_D (h a)]
      exact D_zero_of_jet_zero (smooth_jet (h a).self_of_nhds i) (hz i) (hz (i+1) a) w
    have he := ih (fun a => (h a).mono fun _ hs => smooth_D hs w) hD
    change iteratedFDeriv ℝ n (ContinuousLinearMap.apply ℝ ℝ w ∘ fderiv ℝ f) (t,u) = 0 at he
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left _
      ((h u).self_of_nhds.fderiv_right (m := ∞) (by simp)) (by simp)] at he
    rw [iteratedFDeriv_succ_apply_right]
    exact DFunLike.congr_fun he (Fin.init v)

/-- Flatness is preserved by composition with a smooth inner map. -/
theorem flat_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : E → F} {g : F → G} {U : Set F} {x : E} (ho : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (hp : ContDiffAt ℝ ∞ φ x) (hx : φ x ∈ U)
    (hz : ∀ j, iteratedFDeriv ℝ j g (φ x) = 0) (n : ℕ) :
    iteratedFDeriv ℝ n (g ∘ φ) x = 0 := by
  let L : ℝ := 1 + ∑ i ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ i φ x‖
  have hL : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have he := norm_iteratedFDeriv_comp_le_at ho hg hp hx n (C := 0) (D := L)
    (fun j _ => by rw [hz, norm_zero]) (fun i hi hi' => by
      have hsum := Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i φ x‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi'))
      apply le_trans _ (le_self_pow₀ hL (by omega))
      exact hsum.trans (le_add_of_nonneg_left one_pos.le))
  rw [mul_zero, zero_mul] at he
  exact norm_le_zero_iff.mp he

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem smooth_pull {g : E3 → ℝ} (hg : ContDiffOn ℝ ∞ g d.V) (ht : t ∈ d.I)
    (u : ℝ × ℝ) : ContDiffAt ℝ ∞ (g ∘ Function.uncurry d.X) (t,u) := by
  have hX := hv.frontier.translation.family
  exact (hg.contDiffAt (hv.frontier.band.label.isOpen.mem_nhds
    (chart_mem (hX.chart t ht) u).1)).comp (t,u)
      (family_contDiffAt hv.frontier.band.label.interval_open hX ht u)

theorem smooth_pull_near {g : E3 → ℝ} (hg : ContDiffOn ℝ ∞ g d.V) (ht : t ∈ d.I)
    (u : ℝ × ℝ) : ∀ᶠ z in 𝓝 (t,u), ContDiffAt ℝ ∞ (g ∘ Function.uncurry d.X) z := by
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    (hv.frontier.band.label.interval_open.mem_nhds ht)] with z hz
  exact smooth_pull hv hg hz z.2

theorem flat_phys {g : E3 → ℝ} (hg : ContDiffOn ℝ ∞ g d.V) (ht : t ∈ d.I)
    (hz : ∀ n u, jet (g ∘ Function.uncurry d.X) n (t,u) = 0)
    (u : ℝ × ℝ) (n : ℕ) : iteratedFDeriv ℝ n g (d.X t u) = 0 := by
  have hL := hv.frontier.band.label
  have hX := hv.frontier.translation.family
  have hF := levelMap_of_family (frameHyp_of_band hv.frontier.band) hL.interval_open hX
  obtain ⟨U, hU, b, hb, h⟩ := hF.exists_local_inverse (q := (t,u)) ⟨ht, trivial⟩
  have hs : ContDiffOn ℝ ∞ (g ∘ Function.uncurry d.X) (d.I ×ˢ univ) :=
    fun z hz => (smooth_pull hv hg hz.1 z.2).contDiffWithinAt
  have he : g =ᶠ[𝓝 (d.X t u)] (g ∘ Function.uncurry d.X) ∘ b :=
    eventually_of_mem hU fun y hy => congrArg g (h y hy).1.symm
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  refine flat_comp (hL.interval_open.prod isOpen_univ) hs (h _ (mem_of_mem_nhds hU)).2.2
    (h _ (mem_of_mem_nhds hU)).2.1 ?_ n
  rw [hb]
  exact flat_of_jet_zero (smooth_pull_near hv hg ht) hz u

end QS.FrontierJets
