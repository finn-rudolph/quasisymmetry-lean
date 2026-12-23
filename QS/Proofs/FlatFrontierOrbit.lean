module

public import QS.Defs.FlatCollar
import QS.Proofs.FlatFrontierCollar
import QS.Proofs.FlatFrontierEstimatesMean
import QS.Proofs.PropagateFlow
import QS.Proofs.ZeroJoinTorus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! The angular comparison on a full turn. Both trajectories stay in a compact
subset of V, the union of the slab and its image under the action on a bounded time
interval. The comparison only needs the zeroth order estimate on the departure. -/

public section

namespace QS.FlatFrontierLevel

open Set Real FlatCollar
open scoped NNReal ContDiff

theorem compact_lipschitz {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {K : Set E} (hc : IsCompact K)
    (hs : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) : ∃ L, LipschitzOnWith L f K := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc fun x hx => ?_
  have h1 : ContDiffAt ℝ 1 f x := (hs x hx).of_le (by simp)
  obtain ⟨L, U, hu, hl⟩ := h1.exists_lipschitzOnWith
  exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hu, hl⟩

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem compact_slab {a : ℝ} (ha : 0 ≤ a) (hle : a ≤ d.ε) :
    IsCompact (d.slab a) := by
  have hc : FlatFrontierCollar.IsProductChart d :=
    ⟨hv.op, hv.sub, hv.stable, hv.off_axis, hv.width, hv.length, hv.chart,
      hv.fibers, hv.central, hv.meridian, hv.rotation, hv.flow⟩
  exact hc.isCompact_slab ha hle

theorem slab_sub {a : ℝ} (ha : a ≤ d.ε) : d.slab a ⊆ d.V := by
  rintro _ ⟨y, ⟨hy, -⟩, rfl⟩
  have hb : y ∈ d.box :=
    ⟨⟨(neg_nonpos.mpr hv.width.le).trans hy.1, hy.2.trans ha⟩, trivial⟩
  exact hv.sub (hv.chart _ hb).2.2.1

theorem rotate_in_slab {a : ℝ} (ha : a ≤ d.ε) {x : E3} (hx : x ∈ d.slab a)
    (φ : ℝ) : rotatePoint d.o d.e φ x ∈ d.slab a := by
  obtain ⟨p, hp, rfl⟩ := hx
  have hr : p.1 ∈ Icc (-d.ε) d.ε :=
    ⟨(neg_nonpos.mpr hv.width.le).trans hp.1.1, hp.1.2.trans ha⟩
  rw [d.chart_rotate hv hr φ]
  exact ⟨_, ⟨by simpa using hp.1, trivial⟩, rfl⟩

/-- A common Lipschitz constant for Z along all true and reference trajectories used. -/
theorem orbit_lipschitz : ∃ (K : Set E3) (L : ℝ≥0),
    LipschitzOnWith L d.Z K ∧ d.slab d.ε ⊆ K ∧
    ∀ x ∈ d.slab d.ε, ∀ φ ∈ Icc 0 (2 * π), d.Φ φ x ∈ K := by
  have act := hv.frontier.translation.action
  have hV := hv.frontier.band.label.isOpen
  have hc := compact_slab hv hv.width.le le_rfl
  let W := (Icc 0 (2 * π)) ×ˢ d.slab d.ε
  have hc' : IsCompact (Function.uncurry d.Φ '' W) :=
    (isCompact_Icc.prod hc).image_of_continuousOn (act.smooth.continuousOn.mono
      fun _ h => ⟨trivial, slab_sub hv le_rfl h.2⟩)
  let K := d.slab d.ε ∪ Function.uncurry d.Φ '' W
  have hsub : K ⊆ d.V := by
    rintro x (hx | ⟨⟨φ, y⟩, hy, rfl⟩)
    · exact slab_sub hv le_rfl hx
    · exact act.image_eq φ ▸ Set.mem_image_of_mem (d.Φ φ) (slab_sub hv le_rfl hy.2)
  obtain ⟨L, hL⟩ := compact_lipschitz (hc.union hc') (f := d.Z) fun x hx =>
    act.generator_smooth.contDiffAt (hV.mem_nhds (hsub hx))
  exact ⟨K, L, hL, subset_union_left, fun x hx φ hφ =>
    Or.inr ⟨(φ, x), ⟨hφ, hx⟩, rfl⟩⟩

omit hv in
private theorem linear_gronwall (K e : ℝ) :
    gronwallBound 0 K e (2 * π) = gronwallBound 0 K 1 (2 * π) * e := by
  rcases eq_or_ne K 0 with rfl | h
  · simp only [gronwallBound_K0]; ring
  · simp only [gronwallBound_of_K_ne_0 h]; ring

theorem orbit_close : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Ioc 0 d.ε,
    ∀ x ∈ d.slab τ, ∀ φ ∈ Icc 0 (2 * π),
      dist (d.Φ φ x) (rotatePoint d.o d.e φ x) ≤ C * d.F τ := by
  obtain ⟨K, L, hL, hsub, hK⟩ := orbit_lipschitz hv
  have act := hv.frontier.translation.action
  let C := gronwallBound 0 L 1 (2 * π)
  refine ⟨C, ?_, ?_⟩
  · have hm := gronwallBound_mono (δ := 0) (ε := 1) le_rfl zero_le_one L.2 two_pi_pos.le
    rwa [gronwallBound_x0] at hm
  intro τ hτ x hx φ hφ
  have hsub' : d.slab τ ⊆ d.slab d.ε := by
    rintro _ ⟨u, ⟨hu, -⟩, rfl⟩
    exact ⟨u, ⟨⟨hu.1, hu.2.trans hτ.2⟩, trivial⟩, rfl⟩
  have hxV := slab_sub hv hτ.2 hx
  have hf : 0 ≤ d.F τ :=
    (norm_nonneg _).trans ((hv.maximum τ hτ).2 ⟨x, hx, rfl⟩)
  let T (u : ℝ) := rotatePoint d.o d.e u x
  have hT (u : ℝ) : T u ∈ d.slab τ := rotate_in_slab hv hτ.2 hx u
  have hd (u : ℝ) : HasDerivAt T (rotationField d.o d.e (T u)) u :=
    hasDerivAt_rotatePoint hv.frontier.unit x u
  have H := dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ => d.Z)
    (s := fun _ => K) (K := L) (a := 0) (b := 2 * π)
    (f := fun u => d.Φ u x) (f' := fun u => d.Z (d.Φ u x)) (g := T)
    (g' := fun u => rotationField d.o d.e (T u)) (εf := 0) (εg := d.F τ) (δ := 0)
    (fun _ _ => hL) (fun u _ => (act.velocity x hxV u).continuousAt.continuousWithinAt)
    (fun u _ => (act.velocity x hxV u).hasDerivWithinAt) (fun _ _ => by simp)
    (fun u hu => hK x (hsub' hx) u (Ico_subset_Icc_self hu))
    (fun u _ => (hd u).continuousAt.continuousWithinAt)
    (fun u _ => (hd u).hasDerivWithinAt)
    (fun u _ => by
      rw [dist_comm, dist_eq_norm]
      exact (hv.maximum τ hτ).2 ⟨_, hT u, rfl⟩)
    (fun u _ => hsub (hsub' (hT u))) (by simp [act.zero x hxV, T, rotatePoint_zero]) φ hφ
  rw [zero_add, sub_zero] at H
  refine H.trans ((gronwallBound_mono le_rfl hf L.2 hφ.2).trans (le_of_eq ?_))
  exact linear_gronwall L (d.F τ)

end QS.FlatFrontierLevel
