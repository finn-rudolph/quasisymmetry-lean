module

public import QS.Lib.BrouwerDisk
public import QS.Lib.InvariantFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # A field that maps a disk into itself has a zero (step C6.4)

Let `D` be a topological closed disk, cut out locally from a set that
traps the field by an equation `g = 0` and an inequality `l ≤ 0`, where `g`
is constant and `l` does not increase along the field. If the field had no
zero on `D`, its flow would map `D` into itself for all short times
without fixed points: near a point where the field is not zero a linear
function increases strictly along the flow. This contradicts Brouwer's
theorem.
-/

namespace QS.SmoothFlow

open Set Filter Topology Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω D : Set E} {W : E → E}

private theorem short_motion {K : Set E} (hk : Traps W Ω K) (ho : IsOpen Ω) (hw : ContDiffOn ℝ ∞ W Ω)
    {x : E} (hxΩ : x ∈ Ω) (hne : W x ≠ 0)
    {g l : E → ℝ} (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧
      fderiv ℝ g y (W y) = 0 ∧ DifferentiableAt ℝ l y ∧ fderiv ℝ l y (W y) ≤ 0 ∧
      (y ∈ D ↔ y ∈ K ∧ g y = 0 ∧ l y ≤ 0)) :
    ∃ V ∈ 𝓝[D] x, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ V,
      ContinuousAt (timeMap W Ω t) y ∧ timeMap W Ω t y ∈ D ∧ timeMap W Ω t y ≠ y := by
  let L := innerSL ℝ (W x)
  have hpos : 0 < L (W x) := real_inner_self_pos.mpr hne
  have hp : ∀ᶠ y in 𝓝 x, 0 < L (W y) :=
    (L.continuous.continuousAt.comp (hw.continuousOn.continuousAt
      (ho.mem_nhds hxΩ))).eventually (lt_mem_nhds hpos)
  obtain ⟨O, hs, hO, hxO⟩ := _root_.mem_nhds_iff.mp
    ((ho.eventually_mem hxΩ).and (hp.and h))
  have hW (y) (hy : y ∈ Ω) : ContDiffAt ℝ 1 W y :=
    (hw.contDiffAt (ho.mem_nhds hy)).of_le (by simp)
  obtain ⟨ε, hε, r, hr, ψ, flow, _⟩ := exists_local_flow hO hxO (hW x hxΩ)
  refine ⟨ball x r ∩ D, inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin, ?_⟩
  have ht0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)]
    with t ht ht' y hy
  have ht : 0 < t := ht
  have htI : t ∈ Ioo (-ε) ε := ⟨ht0.1.trans ht, ht'⟩
  let γ (u : ℝ) := ψ (u, y)
  obtain ⟨h0, hγ⟩ := flow y hy.1
  have hsol : IsSolIcc W Ω t γ := by
    intro u hu
    obtain ⟨hm, hd⟩ := hγ u ⟨ht0.1.trans_le hu.1, hu.2.trans_lt htI.2⟩
    exact ⟨hd.hasDerivWithinAt, (hs hm).1⟩
  refine ⟨(contDiffAt_timeMap ho hw (T := fun _ => t) contDiffAt_const
    (Eventually.of_forall fun _ => ht.le) hsol h0).continuousAt, ?_⟩
  rw [timeMap_eq hW hsol ht.le h0]
  have e0 : γ 0 = y := h0
  have prop (u) (hu : u ∈ Ioo (-ε) ε) := (hs (hγ u hu).1).2
  have hg (u) (hu : u ∈ Ioo (-ε) ε) : HasDerivAt (g ∘ γ) 0 u := by
    obtain ⟨_, d, e, _⟩ := prop u hu
    simpa only [e] using d.hasFDerivAt.comp_hasDerivAt u (hγ u hu).2
  have hl (u) (hu : u ∈ Ioo (-ε) ε) :=
    (prop u hu).2.2.2.1.hasFDerivAt.comp_hasDerivAt u (hγ u hu).2
  have hL (u) (hu : u ∈ Ioo (-ε) ε) := L.hasFDerivAt.comp_hasDerivAt u (hγ u hu).2
  have eg := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu => (hg u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hg u hu).deriv) htI ht0
  have el : l (γ t) ≤ l (γ 0) := antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    (fun u hu => (hl u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hl u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => (hl u (interior_subset hu)).deriv.le.trans (prop u (interior_subset hu)).2.2.2.2.1)
    ht0 htI ht.le
  have eL : L (γ 0) < L (γ t) := strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun u hu => (hL u hu).continuousAt.continuousWithinAt)
    (fun u hu => (prop u (interior_subset hu)).1.trans_eq (hL u (interior_subset hu)).deriv.symm)
    ht0 htI ht
  have init := (prop 0 ht0).2.2.2.2.2.mp (show γ 0 ∈ D by rw [e0]; exact hy.2)
  have hm := hk init.1 hsol t (right_mem_Icc.mpr ht.le)
  exact ⟨(prop t htI).2.2.2.2.2.mpr ⟨hm, eg.trans init.2.1, el.trans init.2.2⟩, fun he =>
    eL.ne (congrArg L (e0.trans he.symm))⟩

/-- Step C6.4. A smooth field has a zero on a topological disk that is cut
out, inside a set trapping the field, by a conserved function and a
function that does not increase along the field. -/
public theorem exists_zero_on_disk {K : Set E} (hk' : Traps W Ω K)
    (ho : IsOpen Ω) (hw : ContDiffOn ℝ ∞ W Ω)
    (sub : D ⊆ Ω) (disk : closedBall (0 : ℂ) 1 ≃ₜ D)
    (loc : ∀ x ∈ D, ∃ g l : E → ℝ, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧
      fderiv ℝ g y (W y) = 0 ∧ DifferentiableAt ℝ l y ∧ fderiv ℝ l y (W y) ≤ 0 ∧
      (y ∈ D ↔ y ∈ K ∧ g y = 0 ∧ l y ≤ 0)) : ∃ x ∈ D, W x = 0 := by
  by_contra! hne
  have hk : IsCompact D := isCompact_iff_compactSpace.mpr (disk.compactSpace)
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ D, ContinuousAt (timeMap W Ω t) y ∧
      timeMap W Ω t y ∈ D ∧ timeMap W Ω t y ≠ y := by
    refine hk.induction_on (p := fun S => ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ S,
      ContinuousAt (timeMap W Ω t) y ∧ timeMap W Ω t y ∈ D ∧ timeMap W Ω t y ≠ y)
      (by simp) (fun _ _ sub h => h.mono fun _ h _ hy => h _ (sub hy)) ?_ ?_
    · intro A B ha hb
      filter_upwards [ha, hb] with t a b y hy
      exact hy.elim (a y) (b y)
    · intro x hx
      obtain ⟨g, l, h⟩ := loc x hx
      exact short_motion hk' ho hw (sub hx) (hne x hx) h
  obtain ⟨t, ht⟩ := h.exists
  obtain ⟨x, hx, he⟩ := BrouwerDisk.fixed_point_on disk
    (f := timeMap W Ω t) (fun y hy => (ht y hy).1.continuousWithinAt) (fun y hy => (ht y hy).2.1)
  exact (ht x hx).2.2 he

end QS.SmoothFlow
