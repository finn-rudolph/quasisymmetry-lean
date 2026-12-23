module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.Interval.Set.OrdConnected

/-! Real induction on an interval of labels for `PropagateRotation`
(`statements/PropagateRotation.md`). A property that holds near one point and
spreads to a neighbourhood of every point reached from one side holds on the
whole connected interval. -/

public section

namespace QS

open Filter Topology Set

/-- Upward real induction from `a` to `b`. The step at `t` sees the property on `(a, t)`. -/
theorem propagate_up {P : ℝ → Prop} {a b : ℝ} (hab : a ≤ b) (hnear : ∀ᶠ t in 𝓝 a, P t)
    (step : ∀ t ∈ Ioc a b, (∀ t' ∈ Ioo a t, P t') → ∀ᶠ t' in 𝓝 t, P t') : P b := by
  set S : Set ℝ := {x | ∀ y, a ≤ y → y < x → P y} with hSdef
  have hS : IsClosed S := by
    refine isClosed_of_closure_subset fun x hx y hay hyx => ?_
    obtain ⟨z, hz, hzS⟩ := mem_closure_iff.mp hx (Ioi y) isOpen_Ioi hyx
    exact hzS y hay hz
  have ha : a ∈ S := fun y hay hya => absurd (lt_of_le_of_lt hay hya) (lt_irrefl _)
  have hgt : ∀ x ∈ S ∩ Ico a b, S ∈ 𝓝[>] x := by
    rintro x ⟨hxS, hxa, hxb⟩
    have hP : ∀ᶠ t in 𝓝 x, P t := by
      rcases hxa.eq_or_lt with rfl | hlt
      · exact hnear
      · exact step x ⟨hlt, hxb.le⟩ fun t' ht' => hxS t' ht'.1.le ht'.2
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hP
    rw [mem_nhdsGT_iff_exists_Ioo_subset]
    refine ⟨x + ε, by simp [hε], fun z hz y hay hyz => ?_⟩
    rcases lt_or_ge y x with hyx | hxy
    · exact hxS y hay hyx
    · apply hball
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.2]
  have hsub := (hS.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin ha hgt
  have hbS : b ∈ S := hsub ⟨hab, le_rfl⟩
  rcases hab.eq_or_lt with rfl | hlt
  · exact hnear.self_of_nhds
  · exact (step b ⟨hlt, le_rfl⟩ fun t' ht' => hbS t' ht'.1.le ht'.2).self_of_nhds

/-- Downward real induction from `a` to `b`. The step at `t` sees the property on `(t, a)`. -/
theorem propagate_down {P : ℝ → Prop} {a b : ℝ} (hba : b ≤ a) (hnear : ∀ᶠ t in 𝓝 a, P t)
    (step : ∀ t ∈ Ico b a, (∀ t' ∈ Ioo t a, P t') → ∀ᶠ t' in 𝓝 t, P t') : P b := by
  have hneg : ∀ t : ℝ, Tendsto (fun x : ℝ => -x) (𝓝 t) (𝓝 (-t)) :=
    fun t => continuous_neg.tendsto t
  have h := propagate_up (P := fun t => P (-t)) (a := -a) (b := -b) (by linarith) ?_ ?_
  · simpa using h
  · have := (hneg (-a)).eventually (by simpa using hnear)
    exact this
  · intro t ht hP
    have hstep := step (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ fun t' ht' => by
      simpa using hP (-t') ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
    exact (hneg t).eventually hstep

/-- Real induction on a connected interval from a neighbourhood of one point `t₁`,
with one step from each side. -/
theorem propagate_interval {I : Set ℝ} (hI : I.OrdConnected) {P : ℝ → Prop} {t₁ : ℝ}
    (h₁ : t₁ ∈ I) (hnear : ∀ᶠ t in 𝓝 t₁, P t)
    (left : ∀ t ∈ I, t₁ < t → (∀ t' ∈ Ioo t₁ t, P t') → ∀ᶠ t' in 𝓝 t, P t')
    (right : ∀ t ∈ I, t < t₁ → (∀ t' ∈ Ioo t t₁, P t') → ∀ᶠ t' in 𝓝 t, P t') :
    ∀ t ∈ I, P t := by
  intro t ht
  rcases le_total t₁ t with h | h
  · exact propagate_up h hnear fun t' ht' hP =>
      left t' (hI.out h₁ ht ⟨ht'.1.le, ht'.2⟩) ht'.1 hP
  · exact propagate_down h hnear fun t' ht' hP =>
      right t' (hI.out ht h₁ ⟨ht'.1, ht'.2.le⟩) ht'.2 hP

end QS
