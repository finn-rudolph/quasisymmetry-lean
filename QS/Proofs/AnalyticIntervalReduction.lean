module

public import QS.Statements.AnalyticIntervalRigidity
public import QS.Statements.AnalyticRigidity
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Instances.Real.Lemmas

/-! # From an interval of surfaces to accumulating surfaces

A point of a nonempty open interval of quasisymmetric labels is an
accumulation point of quasisymmetric labels. So the theorem for
accumulating surfaces contains the theorem for an interval.
-/

public section

namespace QS

open Filter Topology

/-- An interior label of an interval of quasisymmetric surfaces is an accumulation point. -/
theorem accPt_quasisymmetricLabels {U Γ : Set E3} {B : E3 → E3} {s : E3 → ℝ}
    {I : Set ℝ} {t₀ : ℝ} (hI : I ⊆ s '' (U \ Γ)) (h : I ∈ 𝓝 t₀)
    (hQ : ∀ t ∈ I, IsQuasisymmetricOn (leaf (U \ Γ) s t) B s) :
    AccPt t₀ (𝓟 (quasisymmetricLabels U Γ B s)) := by
  rw [accPt_iff_frequently_nhdsNE]
  have h' : ∀ᶠ t in 𝓝 t₀, t ∈ quasisymmetricLabels U Γ B s :=
    (eventually_mem_set.2 h).mono fun t ht => ⟨hI ht, hQ t ht⟩
  exact (h'.filter_mono nhdsWithin_le_nhds).frequently

/-- The interval theorem follows from the theorem for accumulating surfaces,
applied at any label of the given nonempty open interval. -/
theorem AnalyticIntervalRigidity_of (h : AnalyticRigidity) : AnalyticIntervalRigidity := by
  intro U Γ B p s I hN hB hs hI hQ
  obtain ⟨hsub, hopen, -, t₀, ht₀⟩ := hI
  exact h U Γ B p s hN hB hs ⟨t₀, hsub ht₀, accPt_quasisymmetricLabels hsub (hopen.mem_nhds ht₀) hQ⟩

end QS
