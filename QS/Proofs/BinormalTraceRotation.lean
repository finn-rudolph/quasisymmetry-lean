module

public import QS.Statements.BinormalTraceRotation
import QS.Proofs.CoreVariationCore
import QS.Proofs.CoreTraceEquality
import QS.Proofs.CoreTraceLocal
import QS.Proofs.CoreTraceTransport
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Proof of `BinormalTraceRotation`.

1. `exists_setting_near_core`: an open `W ⊇ Γ` in `U` with `B·K > 0` and the local variation
   identities.
2. `CoreTrace.entry_ne_zero`: the binormal entry at one core point is nonzero at every core
   point.
3. `CoreTrace.local_vanishing`: at each core point `U = aK - R` vanishes nearby
   (trace estimate and strong unique continuation via a radial multiplier).
4. The union of these neighborhoods is an open `W₁ ⊇ Γ` with `U = 0`;
   `CoreTrace.matchesRotationNearCore_of_varU` turns this into `K = R` near `Γ`. -/

namespace QS

open Set

public theorem BinormalTraceRotation.proof : BinormalTraceRotation := by
  intro U Γ B p s I hF Φ K Ψ A a F₀ A₀ Ψ₀ hC o e r hcirc hmatch htest
  obtain ⟨x₀, hx₀, htest⟩ := htest
  obtain ⟨W, -, hΓW, -, -, hS⟩ := CoreVariation.exists_setting_near_core hF hC
  have hloc : ∀ x ∈ Γ, ∃ O : Set E3, IsOpen O ∧ x ∈ O ∧ O ⊆ W ∧
      ∀ y ∈ O, CoreVariation.varU B K o e y = 0 := fun x hx =>
    CoreTrace.local_vanishing hF hC hcirc hmatch hS hx (hΓW hx)
      (CoreTrace.entry_ne_zero hF hC hcirc hmatch hx₀ htest hx)
  choose! O hO hxO hOW hU0 using hloc
  have hW₁o : IsOpen (⋃ x ∈ Γ, O x) := isOpen_biUnion hO
  have hW₁W : (⋃ x ∈ Γ, O x) ⊆ W := iUnion₂_subset hOW
  refine CoreTrace.matchesRotationNearCore_of_varU hF hC hcirc
    (fun x hx => CoreTrace.eq_of_matches hmatch hx) (hS.mono hW₁o hW₁W)
    (fun x hx => mem_biUnion hx (hxO x hx)) ?_
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
  exact hU0 x hx y hyx

end QS
