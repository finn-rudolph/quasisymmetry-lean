module

public import QS.Defs.Rotation
public import QS.Defs.RotationMatch
public import QS.Defs.Filling
public import QS.Defs.RegularBand
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Geometry of a circular core for `CircleRotation`.

* Two rotation fields that agree on a circle are equal (`rotationField_eq_of_eqOn_circle`).
* A field continuous at a core point that agrees with another one on the punctured sublevel
  tube agrees with it at that point (`eq_at_core_of_tube`): the circle has empty interior.
* The strict sublevel interval at a cutoff is a band interval and the strict sublevel tube is
  open. -/

namespace QS

open Filter Topology

private theorem cross_neg_right' (u v : E3) : cross u (-v) = -cross u v := by
  apply eq_of_coords <;> simp [cross_coord0, cross_coord1, cross_coord2] <;> ring

/-- The point opposite to a point of the circle lies on the circle. -/
public theorem IsAxisCircle.antipode_mem {Γ : Set E3} {o e : E3} {r : ℝ}
    (h : IsAxisCircle Γ o e r) {x : E3} (hx : x ∈ Γ) : o - (x - o) ∈ Γ := by
  obtain ⟨_, _, rfl⟩ := h
  obtain ⟨h1, h2⟩ := hx
  refine ⟨?_, ?_⟩
  · rw [sub_sub_cancel_left, inner_neg_left, h1, neg_zero]
  · rw [sub_sub_cancel_left, norm_neg, h2]

/-- The quarter turn of a point of the circle lies on the circle. -/
public theorem IsAxisCircle.quarter_mem {Γ : Set E3} {o e : E3} {r : ℝ}
    (h : IsAxisCircle Γ o e r) {x : E3} (hx : x ∈ Γ) : o + cross e (x - o) ∈ Γ := by
  obtain ⟨he, hr, rfl⟩ := h
  obtain ⟨h1, h2⟩ := hx
  refine ⟨?_, ?_⟩
  · rw [add_sub_cancel_left, inner_cross_self_left]
  · rw [add_sub_cancel_left]
    have hsq := norm_cross_sq_eq e (x - o)
    rw [he, h2, real_inner_comm (x - o) e, h1] at hsq
    have hsq' : ‖cross e (x - o)‖ ^ 2 = r ^ 2 := by rw [hsq]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp hsq'

/-- Off-plane displacements of a core point leave the circle. -/
public theorem IsAxisCircle.add_smul_not_mem {Γ : Set E3} {o e : E3} {r : ℝ}
    (h : IsAxisCircle Γ o e r) {x : E3} (hx : x ∈ Γ) {ε : ℝ} (hε : ε ≠ 0) :
    x + ε • e ∉ Γ := by
  obtain ⟨he, _, rfl⟩ := h
  rintro ⟨h1, _⟩
  have hx1 : inner ℝ (x - o) e = 0 := hx.1
  have : x + ε • e - o = (x - o) + ε • e := by abel
  rw [this, inner_add_left, hx1, real_inner_smul_left, real_inner_self_eq_norm_sq, he] at h1
  exact hε (by simpa using h1)

/-- Two rotation fields that agree on a circle are equal: the skew linear part of their
difference kills two independent chords, and the constant part then vanishes. -/
public theorem rotationField_eq_of_eqOn_circle {Γ : Set E3} {o n : E3} {r : ℝ}
    (circle : IsAxisCircle Γ o n r) {x₀ : E3} (hx₀ : x₀ ∈ Γ) {o' e' : E3}
    (h : Set.EqOn (rotationField o' e') (rotationField o n) Γ) :
    rotationField o' e' = rotationField o n := by
  set w := e' - n with hw
  set c := cross e' (o - o') with hc
  -- the difference at o + y is cross w y + c
  have key : ∀ y : E3, rotationField o' e' (o + y) - rotationField o n (o + y) =
      cross w y + c := by
    intro y
    simp only [rotationField, add_sub_cancel_left, hw, hc]
    have : o + y - o' = y + (o - o') := by abel
    rw [this, cross_add_right', cross_sub_left']
    abel
  have vanish : ∀ x ∈ Γ, cross w (x - o) = 0 ∧ c = 0 := by
    intro x hx
    have h1 := key (x - o)
    have h2 := key (-(x - o))
    rw [add_sub_cancel, sub_eq_zero.mpr (h hx)] at h1
    rw [← sub_eq_add_neg, sub_eq_zero.mpr (h (circle.antipode_mem hx)), cross_neg_right'] at h2
    have hsum : (2 : ℝ) • c = 0 := by
      rw [two_smul]
      calc c + c = (cross w (x - o) + c) + (-cross w (x - o) + c) := by abel
        _ = 0 := by rw [← h1, ← h2, add_zero]
    have hc0 : c = 0 := (smul_eq_zero.mp hsum).resolve_left two_ne_zero
    refine ⟨?_, hc0⟩
    rw [hc0, add_zero] at h1
    exact h1.symm
  obtain ⟨hy0, hc0⟩ := vanish x₀ hx₀
  have hy1 := (vanish _ (circle.quarter_mem hx₀)).1
  rw [add_sub_cancel_left] at hy1
  obtain ⟨hn, hr, hΓ⟩ := circle
  have hx₀' : x₀ ∈ {x | inner ℝ (x - o) n = 0 ∧ ‖x - o‖ = r} := hΓ ▸ hx₀
  obtain ⟨hperp, hnorm⟩ := hx₀'
  set y := x₀ - o with hy
  -- ⟨w, y⟩ = 0 from the second chord
  have hwy : inner ℝ w y = 0 := by
    have e1 := congrArg (fun v => inner ℝ v n) hy1
    simp only [cross_cross_eq, inner_sub_left, real_inner_smul_left, inner_zero_left,
      real_inner_self_eq_norm_sq, hn, hperp] at e1
    linarith
  -- then |y|² w = 0 from the first
  have hw0 : w = 0 := by
    have e2 := congrArg (fun v => cross y v) hy0
    simp only [cross_cross_eq, cross_zero_right] at e2
    rw [real_inner_comm w y, hwy, zero_smul, sub_zero, real_inner_self_eq_norm_sq, hnorm] at e2
    exact (smul_eq_zero.mp e2).resolve_left (pow_ne_zero 2 hr.ne')
  have he' : e' = n := sub_eq_zero.mp hw0
  funext x
  simp only [rotationField]
  have : x - o' = (x - o) + (o - o') := by abel
  rw [this, cross_add_right', ← hc, hc0, add_zero, he']

/-- The value on the circle fixes the normal among `±e`: the generator never vanishes there. -/
public theorem IsAxisCircle.normal_unique {Γ : Set E3} {o e : E3} {r : ℝ}
    (circle : IsAxisCircle Γ o e r) {x₀ : E3} (hx₀ : x₀ ∈ Γ) {n n' : E3}
    (hn : n = e ∨ n = -e) (hn' : n' = e ∨ n' = -e)
    (h : Set.EqOn (rotationField o n) (rotationField o n') Γ) : n = n' := by
  have hq := circle.quarter_mem hx₀
  obtain ⟨_, hr, hΓ⟩ := circle
  rw [hΓ] at hq
  have hy : ‖cross e (x₀ - o)‖ = r := by simpa only [add_sub_cancel_left] using hq.2
  have hne : cross e (x₀ - o) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hy
    exact hr.ne hy
  have key := h hx₀
  simp only [rotationField] at key
  have absurd2 : ∀ v : E3, v = -v → v = 0 := by
    intro v hv
    have h2 : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      calc v + v = -v + v := by rw [← hv]
        _ = 0 := neg_add_cancel v
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rcases hn with rfl | rfl <;> rcases hn' with rfl | rfl
  · rfl
  · rw [cross_neg_left'] at key
    exact absurd (absurd2 _ key) hne
  · rw [cross_neg_left'] at key
    exact absurd (absurd2 _ (neg_eq_iff_eq_neg.mp key)) hne
  · rfl

/-- A rotation field is continuous. -/
public theorem continuous_rotationField (o e : E3) : Continuous (rotationField o e) := by
  have h : ContDiffOn ℝ 0 (fun x : E3 => cross ((fun _ => e) x) ((fun x => x - o) x)) Set.univ :=
    contDiffOn_cross contDiffOn_const (contDiffOn_id.sub contDiffOn_const)
  exact continuousOn_univ.mp h.continuousOn

/-- Values on the core are limits of values on the punctured sublevel tube. -/
public theorem eq_at_core_of_tube {U Γ : Set E3} {s : E3 → ℝ} {t : ℝ} {o e : E3} {r : ℝ}
    (circle : IsAxisCircle Γ o e r) (hint : Γ ⊆ interior (inside U Γ s t))
    {f g : E3 → E3} {x : E3} (hx : x ∈ Γ) (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (heq : ∀ y ∈ U \ Γ, s y ≤ t → f y = g y) : f x = g x := by
  set φ : ℝ → E3 := fun ε => x + ε • e
  have hφ : Tendsto φ (𝓝 0) (𝓝 x) := by
    have : Continuous φ := continuous_const.add (continuous_id.smul continuous_const)
    simpa [φ] using this.tendsto 0
  have hφ' : Tendsto φ (𝓝[≠] 0) (𝓝 x) := hφ.mono_left nhdsWithin_le_nhds
  have lim : Tendsto (fun ε => f (φ ε) - g (φ ε)) (𝓝[≠] 0) (𝓝 (f x - g x)) :=
    (hf.tendsto.comp hφ').sub (hg.tendsto.comp hφ')
  have ev : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), f (φ ε) - g (φ ε) = 0 := by
    have hin : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), φ ε ∈ interior (inside U Γ s t) :=
      hφ' (isOpen_interior.mem_nhds (hint hx))
    filter_upwards [hin, self_mem_nhdsWithin] with ε hε hne
    have hmem := interior_subset hε
    rcases hmem with hΓ | ⟨hU, hs⟩
    · exact absurd hΓ (circle.add_smul_not_mem hx hne)
    · rw [heq _ hU hs, sub_self]
  have := tendsto_nhds_unique lim (tendsto_const_nhds.congr' (ev.mono fun _ h => h.symm))
  exact sub_eq_zero.mp this

/-- Below a cutoff in the open interval there is another label. -/
public theorem exists_lt_of_mem_open {I : Set ℝ} (hI : IsOpen I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ∃ t ∈ I, t < t₀ ∧ Set.Ioo t t₀ ⊆ I := by
  obtain ⟨l, u, ⟨hl, hu⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds ht₀)
  obtain ⟨t, hlt, htt⟩ := exists_between hl
  exact ⟨t, sub ⟨hlt, htt.trans hu⟩, htt,
    fun y hy => sub ⟨hlt.trans hy.1, hy.2.trans hu⟩⟩

/-- The strict lower part of an open interval at an interior cutoff is a band interval. -/
public theorem isBandInterval_Iio {I : Set ℝ} (hI : IsOpen I) (hc : Set.OrdConnected I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) : IsBandInterval I (I ∩ Set.Iio t₀) := by
  obtain ⟨t, ht, hlt, _⟩ := exists_lt_of_mem_open hI ht₀
  exact ⟨Set.inter_subset_left, hI.inter isOpen_Iio, hc.inter Set.ordConnected_Iio, t, ht, hlt⟩

/-- The core with all regular levels strictly below a cutoff in `I` is open. -/
public theorem IsAngularFilling.isOpen_tube {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ}
    {I : Set ℝ} (fill : IsAngularFilling U Γ B p s I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    IsOpen (Γ ∪ {x | x ∈ U \ Γ ∧ s x < t₀}) := by
  obtain ⟨t, ht, hlt, _⟩ := exists_lt_of_mem_open fill.label.interval_open ht₀
  have hO : IsOpen ((U \ Γ) ∩ s ⁻¹' Set.Iio t₀) :=
    fill.label.smooth.continuousOn.isOpen_inter_preimage fill.label.isOpen isOpen_Iio
  rw [isOpen_iff_forall_mem_open]
  rintro x (hx | ⟨hU, hs⟩)
  · refine ⟨interior (inside U Γ s t), ?_, isOpen_interior, (fill.enclosed t ht).2 hx⟩
    intro y hy
    rcases interior_subset hy with hΓ | ⟨hU', hs'⟩
    · exact Or.inl hΓ
    · exact Or.inr ⟨hU', hs'.trans_lt hlt⟩
  · refine ⟨(U \ Γ) ∩ s ⁻¹' Set.Iio t₀, ?_, hO, hU, hs⟩
    rintro y ⟨hy, hys⟩
    exact Or.inr ⟨hy, hys⟩

end QS
