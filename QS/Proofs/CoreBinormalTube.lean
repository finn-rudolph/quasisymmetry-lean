module

public import QS.Proofs.CoreBinormalTop
public import QS.Proofs.CoreBinormalUniform
import Mathlib.Topology.Order.Compact

/-! Uniform estimates on shrinking sublevels via all normalized limits. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

structure Tube (U Γ : Set E3) (s : E3 → ℝ) (I : Set ℝ) (X Y : E3 → E3) : Prop where
  ne : I.Nonempty
  compact : ∀ t ∈ I, IsCompact (inside U Γ s t)
  shrink : ∀ W, IsOpen W → Γ ⊆ W → ∃ t ∈ I, inside U Γ s t ⊆ W
  lower : HasSmallLowerJets U Γ s I X Y

namespace Tube

variable {U Γ : Set E3} {s : E3 → ℝ} {I : Set ℝ} {X Y : E3 → E3}
    {x : E3} {P : Scan x} {g : E3 → ℝ} (T : Tube U Γ s I X Y)

@[expose] def small : Filter ℝ where
  sets := {A | ∃ t₀ ∈ I, ∀ t ∈ I, t ≤ t₀ → t ∈ A}
  univ_sets := T.ne.imp fun _ ht => ⟨ht, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro a b ⟨t, ht, ha⟩ hab
    exact ⟨t, ht, fun u hu h => hab (ha u hu h)⟩
  inter_sets := by
    rintro a b ⟨t, ht, ha⟩ ⟨u, hu, hb⟩
    exact ⟨min t u, min_mem ht hu, fun v hv h =>
      ⟨ha v hv (h.trans (min_le_left _ _)), hb v hv (h.trans (min_le_right _ _))⟩⟩

theorem levels : ∀ᶠ t in T.small, t ∈ I :=
  T.ne.imp fun _ ht => ⟨ht, fun _ hu _ => hu⟩

theorem near {p : E3 → Prop} (hp : ∀ᶠ y in 𝓝ˢ Γ, p y) :
    ∀ᶠ t in T.small, ∀ y ∈ inside U Γ s t, p y := by
  obtain ⟨W, ho, hΓ, hw⟩ := eventually_nhdsSet_iff_exists.mp hp
  obtain ⟨t, ht, h⟩ := T.shrink W ho hΓ
  exact ⟨t, ht, fun _ _ hu y hy => hw y (h (inside_mono hu hy))⟩

@[expose] def scale (X Y : E3 → E3) (A : Set E3) (a : ℝ) : Prop :=
  0 < a ∧ ∀ z ∈ A, a * jetNorm 5 X Y z ≤ 1

@[expose] def samples : Filter (E3 × ℝ) where
  sets := {A | ∀ᶠ t in T.small, ∀ a, scale X Y (inside U Γ s t) a →
    ∀ y ∈ inside U Γ s t, (y, a) ∈ A}
  univ_sets := by simp
  sets_of_superset := by
    intro A D h hAD
    simp only [mem_ofPred_eq] at h ⊢
    exact h.mono fun t ht a ha y hy => hAD (ht a ha y hy)
  inter_sets := by
    intro A D h h'
    simp only [mem_ofPred_eq] at h h' ⊢
    exact (h.and h').mono fun t ht a ha y hy => ⟨ht.1 a ha y hy, ht.2 a ha y hy⟩

@[expose] def Test (P : Scan x) := (P.u : Filter (E3 × ℝ)) ≤ T.samples

variable {T}

theorem Test.evt (h : T.Test P) {p : E3 × ℝ → Prop}
    (hp : ∀ᶠ t in T.small, ∀ a, scale X Y (inside U Γ s t) a →
      ∀ y ∈ inside U Γ s t, p (y,a)) : ∀ᶠ z in (P.u : Filter (E3 × ℝ)), p z := h hp

theorem Test.norm (h : T.Test P) :
    ∀ᶠ z in (P.u : Filter (E3 × ℝ)), 0 < z.2 ∧ z.2 * jetNorm 5 X Y z.1 ≤ 1 :=
  h.evt (.of_forall fun _ _ ha y hy => ⟨ha.1, ha.2 y hy⟩)

theorem Test.lower_zero (h : T.Test P) : P.Reads (jetNorm 4 X Y) 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h0 : ∀ᶠ t in T.small, ∀ M : ℝ, (∀ z ∈ inside U Γ s t, jetNorm 5 X Y z ≤ M) →
      ∀ y ∈ inside U Γ s t, jetNorm 4 X Y y ≤ ε / 2 * M := T.lower _ (half_pos hε)
  apply h.evt
  filter_upwards [h0] with t ht a ha y hy
  have hv := ht a⁻¹ (fun z hz => by
    rw [← one_div, le_div_iff₀ ha.1, mul_comm]
    exact ha.2 _ hz) y hy
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ha.1.le (jetNorm_nonneg _))]
  calc a * _ ≤ a * (ε / 2 * a⁻¹) := mul_le_mul_of_nonneg_left hv ha.1.le
    _ = ε / 2 := by rw [mul_left_comm, mul_inv_cancel₀ ha.1.ne', mul_one]
    _ < ε := half_lt_self hε

variable (T)

theorem capture (u : Ultrafilter (E3 × ℝ)) (hu : (u : Filter (E3 × ℝ)) ≤ T.samples) :
    ∃ x ∈ Γ, Tendsto Prod.fst (u : Filter (E3 × ℝ)) (𝓝 x) := by
  have hm (t) (ht : t ∈ I) : inside U Γ s t ∈ Ultrafilter.map Prod.fst u :=
    hu (show ∀ᶠ v in T.small, ∀ a, scale X Y (inside U Γ s v) a →
        ∀ y ∈ inside U Γ s v, y ∈ inside U Γ s t from
      ⟨t, ht, fun _ _ hv _ _ _ hy => inside_mono hv hy⟩)
  obtain ⟨t, ht⟩ := T.ne
  obtain ⟨x, -, h⟩ := (T.compact t ht).ultrafilter_le_nhds' _ (hm t ht)
  refine ⟨x, ?_, by rwa [Ultrafilter.coe_map] at h⟩
  by_contra hn
  obtain ⟨v, hv, hh⟩ := T.shrink {x}ᶜ isClosed_singleton.isOpen_compl
    (fun z hz hzx => hn ((show z = x from hzx) ▸ hz))
  have hx := (T.compact v hv).isClosed.mem_of_tendsto (tendsto_id.mono_left h)
    (show ∀ᶠ y in (Ultrafilter.map Prod.fst u : Filter E3), y ∈ inside U Γ s v from hm v hv)
  exact hh hx rfl

@[expose] def Tiny (g : E3 → ℝ) := ∀ x ∈ Γ, ∀ P : Scan x, T.Test P → P.Reads g 0
@[expose] def Controlled (g : E3 → ℝ) := ∀ x ∈ Γ, ∀ P : Scan x, T.Test P → P.Bounded g

variable {T}

theorem Tiny.uniform (h : T.Tiny g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in T.small, ∀ a, scale X Y (inside U Γ s t) a →
      ∀ y ∈ inside U Γ s t, |a * g y| ≤ ε := by
  change ∀ᶠ z in T.samples, |z.2 * g z.1| ≤ ε
  apply eventually_ultra
  intro u hu
  obtain ⟨x, hx, hx'⟩ := T.capture u hu
  have hd := Metric.tendsto_nhds.mp (h x hx ⟨u, hx'⟩ hu) ε he
  simp only [Real.dist_eq, sub_zero] at hd
  exact hd.mono fun _ hy => hy.le

theorem tiny_of_uniform (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in T.small,
    ∀ a, scale X Y (inside U Γ s t) a → ∀ y ∈ inside U Γ s t, |a * g y| ≤ ε) :
    T.Tiny g := by
  intro x hx P hp
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  apply hp.evt
  filter_upwards [h _ (half_pos he)] with t ht a ha y hy
  rw [Real.dist_eq, sub_zero]
  exact (ht a ha y hy).trans_lt (half_lt_self he)

theorem Controlled.uniform (h : T.Controlled g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in T.small, ∀ a, scale X Y (inside U Γ s t) a →
      ∀ y ∈ inside U Γ s t, |a * g y| ≤ C := by
  by_contra hn
  have h' : ∀ C : ℝ, 0 < C → ∃ᶠ z in T.samples, C < |z.2 * g z.1| := by
    intro C hc
    exact fun he => hn ⟨C, hc, he.mono fun _ hz => le_of_not_gt hz⟩
  let F := fun z : E3 × ℝ => |z.2 * g z.1|
  have hn' : NeBot (T.samples ⊓ comap F atTop) := by
    rw [inf_neBot_iff]
    intro A hA D hD
    obtain ⟨E, hE, hsub⟩ := hD
    obtain ⟨C, hC⟩ := mem_atTop_sets.mp hE
    obtain ⟨z, hz, hz'⟩ := ((h' (|C| + 1) (by positivity)).and_eventually
      (eventually_mem_set.mpr hA)).exists
    exact ⟨z, hz', hsub (hC (F z) ((le_abs_self _).trans (by unfold F; linarith)))⟩
  obtain ⟨u, hu⟩ := exists_ultrafilter_iff.mpr hn'
  obtain ⟨hu1, hu2⟩ := le_inf_iff.mp hu
  obtain ⟨x, hx, hx'⟩ := T.capture u hu1
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_iff_comap.mpr hu2) _
    (Tendsto.abs (h x hx ⟨u, hx'⟩ hu1))

end Tube
end QS.CoreBinormal
