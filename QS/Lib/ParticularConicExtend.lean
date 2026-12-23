module

public import QS.Lib.ParticularConicPatch
import QS.Lib.ParticularConicOscillator
import Mathlib.Tactic.Linarith

/-! Gluing the signed local identities with a single choice of parameters.
No assumption on the zero set of k' is required. -/

@[expose] public section

namespace QS.ParticularConic

open Filter Topology
open scoped ContDiff

variable {d : PressureData} {J : Set ℝ} {a w : ℝ}

/-- One moving point with a patch in every moving subinterval. -/
def Patches (d : PressureData) (J : Set ℝ) (a w : ℝ) : Prop :=
  ∀ U ⊆ J, IsOpen U → IsPreconnected U → d.MovesOn U →
    ∃ s ∈ U, speed d.kSq w s ≠ 0 ∧ ∀ᶠ t in 𝓝 s, Fits d a w t

private theorem locally_flat {U : Set ℝ} (hm : ¬d.MovesOn U) (s : ℝ) (hs : s ∈ U) :
    ∀ t ∈ U, d.kSq t = d.kSq s := by
  intro t ht
  have e : d.k t = d.k s := by
    by_contra hn
    exact hm ⟨t, ht, s, hs, hn⟩
  rw [PressureData.kSq, PressureData.kSq, e]

private theorem varying {A : ℝ} (ha : 1 < A) (hA : ∀ t ∈ J, center d.kSq w t = A)
    (hr : ∀ t ∈ J, (d.kSq t - A) ^ 2 + speed d.kSq w t ^ 2 = A ^ 2 - 1)
    {U : Set ℝ} (hu : U ⊆ J) (hne : U.Nonempty) (ho : IsOpen U) : d.MovesOn U := by
  by_contra hm
  obtain ⟨s, hs⟩ := hne
  have e : d.kSq =ᶠ[𝓝 s] fun _ => d.kSq s :=
    eventually_of_mem (ho.mem_nhds hs) (locally_flat hm s hs)
  obtain ⟨hv, hk, _⟩ := flat_patch (w := w) e
  rw [hA s (hu hs)] at hk
  have h := hr s (hu hs)
  rw [← hk, hv, sub_self] at h
  nlinarith

theorem extend (h : d.RegularOn J) (hc : IsPreconnected J) (hm : d.MovesOn J)
    (ha : a = 1 ∨ a = 2) (hw : w ≠ 0) (hn : d.profiles.n = a * w)
    (hp : Patches d J a w) : ∃ A l₀ : ℝ, d.HasConicOn J a A w l₀ := by
  have hK : ContDiffOn ℝ ∞ d.kSq J := h.curvature.pow 2
  have hpos (t : ℝ) (ht : t ∈ J) : 0 < d.kSq t := pow_pos (h.positive t ht) _
  obtain ⟨A, hA⟩ := commonCenter hK h.isOpen hc hw (fun t ht => (hpos t ht).ne')
    (fun U hu hne ho hcu => by
      by_cases hv : d.MovesOn U
      · obtain ⟨s, hs, _, he⟩ := hp U hu ho hcu hv
        exact Or.inr ⟨s, hs, he.mono fun _ ht => ht.1⟩
      obtain ⟨t, ht⟩ := hne
      exact Or.inl ⟨_, locally_flat hv t ht⟩)
  obtain ⟨s, hs, hv, he⟩ := hp J Set.Subset.rfl h.isOpen hc hm
  obtain ⟨ha', hr, l₀, hl⟩ := oscillator hK h.isOpen hc hw hA hs (hpos s hs) hv he.self_of_nhds.1
  have both : ∀ U ⊆ J, U.Nonempty → IsOpen U → IsPreconnected U →
      ∃ t ∈ U, d.σ t = (deriv d.k t / d.k t) / w ∧
        d.τ t = d.profiles.I₂ + (1 - a) * A * w - w / d.kSq t := by
    intro U hu hne ho hcu
    obtain ⟨t, ht, _, hh⟩ := hp U hu ho hcu (varying ha' hA hr hu hne ho)
    have hid := hh.self_of_nhds.2
    rw [hA t (hu ht)] at hid
    exact ⟨t, ht, hid⟩
  have hkd := (h.curvature.deriv_of_isOpen h.isOpen (by rfl : ∞ + 1 ≤ ∞)).continuousOn
  have hσ : Set.EqOn d.σ (fun t => (deriv d.k t / d.k t) / w) J := by
    refine eq_of_subintervals h.isOpen h.tilt.continuousOn
      ((hkd.div h.curvature.continuousOn (fun t ht => (h.positive t ht).ne')).div_const w) ?_
    intro U hu hne ho hcu
    obtain ⟨t, ht, hh, _⟩ := both U hu hne ho hcu
    exact ⟨t, ht, hh⟩
  have hτ : Set.EqOn d.τ (fun t => d.profiles.I₂ + (1 - a) * A * w - w / d.kSq t) J := by
    refine eq_of_subintervals h.isOpen h.torsion.continuousOn
      (continuousOn_const.sub (continuousOn_const.div hK.continuousOn
        (fun t ht => (hpos t ht).ne'))) ?_
    intro U hu hne ho hcu
    obtain ⟨t, ht, _, hh⟩ := both U hu hne ho hcu
    exact ⟨t, ht, hh⟩
  exact ⟨A, l₀, ha, ha', hw, hn, fun t ht => ⟨hl t ht, hσ ht, hτ ht⟩⟩

end QS.ParticularConic
