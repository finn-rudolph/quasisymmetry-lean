module

public import QS.Proofs.FlatFrontierLevel
import QS.Proofs.JointBoozerActionVector
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-! Lift the marked angles of a smooth map into the regular band. The parameter strip is
closed. Lift on the plane after clamping the first parameter, then select representatives
close to that continuous lift to get genuine smoothness at the two boundary levels. -/

public section

namespace QS.FlatFrontierLifting

open Set Real Filter Topology
open scoped ContDiff

theorem sameAngle_iff {a b : ℝ} :
    SameAngle a b ↔ (a : AddCircle (2 * π)) = (b : AddCircle (2 * π)) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [SameAngle, zsmul_eq_mul, eq_comm]

/-- A locally smooth circle coordinate on a closed strip lifts smoothly there.
The given real representatives may jump. -/
theorem lift_angle {ε : ℝ} (hε : 0 ≤ ε) (f : ℝ × ℝ → ℝ)
    (hf : ∀ y : ℝ × ℝ, y.1 ∈ Icc 0 ε → ∃ g : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ g y ∧
      ∀ᶠ z in 𝓝 y, SameAngle (f z) (g z)) :
    ∃ F : ℝ × ℝ → ℝ, ∀ y : ℝ × ℝ, y.1 ∈ Icc 0 ε →
      ContDiffAt ℝ ∞ F y ∧ SameAngle (F y) (f y) := by
  let : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  let c (y : ℝ × ℝ) := (min ε (max 0 y.1), y.2)
  have hc : Continuous c := by unfold c; fun_prop
  have hc' (y : ℝ × ℝ) : (c y).1 ∈ Icc 0 ε :=
    ⟨le_min hε (le_max_left _ _), min_le_left _ _⟩
  let h (z : ℝ × ℝ) : AddCircle (2 * π) := f z
  have hh (y : ℝ × ℝ) (hy : y.1 ∈ Icc 0 ε) : ContinuousAt h y := by
    obtain ⟨g, hg, he⟩ := hf y hy
    refine ((AddCircle.continuous_mk' (2 * π)).continuousAt.comp hg.continuousAt).congr ?_
    exact he.mono fun z hz => (sameAngle_iff.mp hz).symm
  let q : C(ℝ × ℝ, AddCircle (2 * π)) := ⟨h ∘ c,
    continuous_iff_continuousAt.2 fun y => (hh _ (hc' y)).comp hc.continuousAt⟩
  obtain ⟨l, ⟨-, hl⟩, -⟩ := (AddCircle.isCoveringMap_coe (2 * π)).existsUnique_continuousMap_lifts
    q 0 (f (c 0)) rfl
  let F (z : ℝ × ℝ) : ℝ := AddCircle.equivIco (2 * π) (l z - π) (h z)
  have hF (z : ℝ × ℝ) : (F z : AddCircle (2 * π)) = h z := AddCircle.coe_equivIco
  refine ⟨F, fun y hy => ⟨?_, sameAngle_iff.mpr (hF y)⟩⟩
  obtain ⟨g, hg, he⟩ := hf y hy
  have hly : (l y : AddCircle (2 * π)) = h y := by
    have hc0 : c y = y := by simp [c, max_eq_right hy.1, min_eq_right hy.2]
    exact (congrFun hl y).trans (congrArg h hc0)
  let a := l y - g y
  have ha : (a : AddCircle (2 * π)) = 0 := by
    rw [show (a : AddCircle (2 * π)) = ↑(l y) - ↑(g y) from AddCircle.coe_sub _ _ _,
      hly, show h y = ↑(g y) from sameAngle_iff.mp he.self_of_nhds, sub_self]
  have hband : ∀ᶠ z in 𝓝 y, g z + a - l z ∈ Ioo (-π) π := by
    have hcont : ContinuousAt (fun z => g z + a - l z) y :=
      (hg.continuousAt.add continuousAt_const).sub l.continuous.continuousAt
    exact hcont.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by
      simp only [mem_Ioo, a]; constructor <;> linarith [pi_pos]))
  apply (hg.add (contDiffAt_const (c := a))).congr_of_eventuallyEq
  filter_upwards [hband, he] with z hz hz'
  have heq : h z = ((g z + a : ℝ) : AddCircle (2 * π)) := by
    rw [AddCircle.coe_add, ha, add_zero]
    exact sameAngle_iff.mp hz'
  have hmem : g z + a ∈ Ico (l z - π) (l z - π + 2 * π) :=
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  change F z = g z + a
  unfold F
  rw [heq, AddCircle.equivIco_coe_eq hmem]

section Band

open JointBoozer

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem lift_marking {ε : ℝ} (hε : 0 ≤ ε) {x : ℝ × ℝ → E3}
    (hx : ∀ y : ℝ × ℝ, y.1 ∈ Icc 0 ε → ContDiffAt ℝ ∞ x y ∧ x y ∈ d.V) :
    ∃ u : ℝ × ℝ → ℝ × ℝ, ∀ y : ℝ × ℝ, y.1 ∈ Icc 0 ε →
      ContDiffAt ℝ ∞ u y ∧ d.X (d.s (x y)) (u y) = x y := by
  have hI := hv.frontier.band.label
  have hfam := hv.frontier.translation.family
  have ht (z) (hz : z ∈ d.V) : d.s z ∈ d.I :=
    hI.image_eq ▸ Set.mem_image_of_mem d.s hz
  have hall : ∀ z, ∃ u, z ∈ d.V → d.X (d.s z) u = z := by
    intro z
    by_cases hz : z ∈ d.V
    · have hmem : z ∈ Set.range (d.X (d.s z)) := by
        rw [(hfam.chart _ (ht z hz)).range_eq]
        exact ⟨hz, rfl⟩
      exact ⟨hmem.choose, fun _ => hmem.choose_spec⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose v hv' using hall
  have hloc : ∀ y : ℝ × ℝ, y.1 ∈ Icc 0 ε →
      ∃ g : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ g y ∧ ∀ᶠ z in 𝓝 y,
        SameAngle (v (x z)).1 (g z).1 ∧ SameAngle (v (x z)).2 (g z).2 := by
    intro y hy
    obtain ⟨hs, hV⟩ := hx y hy
    have hL := levelMap_of_family (frameHyp_of_band hv.frontier.band) hI.interval_open hfam
    obtain ⟨U, hU, a, -, ha⟩ := hL.exists_local_inverse (q := (d.s (x y), v (x y)))
      ⟨ht _ hV, trivial⟩
    have he : Function.uncurry d.X (d.s (x y), v (x y)) = x y := hv' _ hV
    rw [he] at hU
    refine ⟨fun z => (a (x z)).2, ((ha _ (mem_of_mem_nhds hU)).2.2.comp y hs).snd, ?_⟩
    filter_upwards [hs.continuousAt.preimage_mem_nhds hU] with z hz
    obtain ⟨h₁, h₂, -⟩ := ha _ hz
    have h₃ : x z ∈ leaf d.V d.s (a (x z)).1 := by
      rw [← (hfam.chart _ h₂.1).range_eq]
      exact ⟨_, h₁⟩
    apply ((hfam.chart _ (ht _ h₃.1)).fibers _ _).mp
    rw [hv' _ h₃.1, h₃.2]
    exact h₁.symm
  obtain ⟨u₁, h₁⟩ := lift_angle hε (fun y => (v (x y)).1) fun y hy => by
    obtain ⟨g, hg, he⟩ := hloc y hy
    exact ⟨fun z => (g z).1, hg.fst, he.mono fun _ h => h.1⟩
  obtain ⟨u₂, h₂⟩ := lift_angle hε (fun y => (v (x y)).2) fun y hy => by
    obtain ⟨g, hg, he⟩ := hloc y hy
    exact ⟨fun z => (g z).2, hg.snd, he.mono fun _ h => h.2⟩
  refine ⟨fun z => (u₁ z, u₂ z), fun y hy =>
    ⟨(h₁ y hy).1.prodMk (h₂ y hy).1, ?_⟩⟩
  exact (((hfam.chart _ (ht _ (hx y hy).2)).fibers _ (v (x y))).2
    ⟨(h₁ y hy).2, (h₂ y hy).2⟩).trans (hv' _ (hx y hy).2)

end Band

end QS.FlatFrontierLifting
