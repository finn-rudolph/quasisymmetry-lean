module

public import QS.Proofs.ZeroJoinHighUniform
public import QS.Proofs.ZeroJoinMeridianInputs
import Mathlib.Topology.MetricSpace.Thickening

/-! # High angular modes at a joining leaf

This proof uses the eight scaled variables of the high-frequency system.
It works directly along a hypothetical sequence of failures. Thus we
need neither the full angular polynomial nor a bound on its degree.

* `Uniform.power` chooses one cutoff and one positive relative power of
  the amplitude. Failure produces modes tending to infinity at points
  tending to the join. `Sample.tail` uses three angular derivatives to
  reduce to frequencies growing more slowly than every inverse power.
* `Sample.vanishing` realizes the rows in a differential quotient.
  A coefficient with a nonzero limiting mixed derivative cancels even
  at a zero of its limiting value (`Directions.nonflat`).
* `Rows.vanish` first uses the fast row to control the unscaled transport
  on the span of the state, then uses the slow observation on that span.
  Finite generation gives vanishing in the quotient.
* `JoinSetting.uniform` packages the slab and the four visibility proofs.
  `ZeroPairingJoin` and the two isodynamic branches supply these tests separately. -/

public section

namespace QS

open Set Metric

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {o e : E3} {t₀ : ℝ}

/-- All three joins feed the same high-mode estimate. -/
theorem JoinSetting.uniform (h : JoinSetting V B p s I Φ K Ψ A a o e t₀)
    {c r σ : ℝ} {α : ℝ → ℝ} {U : Set E3}
    (ha : (Meridian.reference o e Ψ α).Adapted U V Ψ s A)
    (H : Meridian.Inputs (Meridian.reference o e Ψ α) (leaf V s t₀)
      (cthickening r (leaf V s t₀)) U (joinSlab (leaf V s t₀) o e Ψ c r σ)
      (K - rotationField o e) B Ψ (currentDefect B Φ))
    (tests : ∀ x ∈ leaf V s t₀, Meridian.High.Tests (Meridian.reference o e Ψ α) x) :
    Meridian.High.Uniform (Meridian.reference o e Ψ α) (leaf V s t₀)
      (cthickening r (leaf V s t₀)) U (joinSlab (leaf V s t₀) o e Ψ c r σ)
      (K - rotationField o e) B Ψ (currentDefect B Φ) :=
  ⟨H, fun _ _ hx => rotatePoint_mem_joinSlab h.unit h.leaf_rotates hx,
    fun x hx => h.divergence_departure x (ha.subset hx), h.band.label.compact _ h.mem,
    (self_subset_cthickening (δ := r) _).trans H.slabs.inside, tests⟩

end QS
