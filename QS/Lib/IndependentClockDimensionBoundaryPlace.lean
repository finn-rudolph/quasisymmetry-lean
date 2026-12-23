module

public import QS.Lib.IndependentClockDimensionAdjoin

/-! A simultaneous specialization of two independent ground
coordinates and a moving ratio. The new valuation still sends
every old infinitesimal to zero. -/

public section

namespace QS.IndependentClock.Refine

open ActiveClock MomentField

variable {K : Type*} [Field K] [Algebra ℝ K] {B : IntermediateField ℝ K}
  {o : K → ℚ} {z k u t : K} {A R : Subring K}

omit [Algebra ℝ K] in
private theorem restrict {R S : Subring K} (h : R ≤ S)
    (hz : Transcendental S z) : Transcendental R z :=
  Transcendental.of_ringHom_of_comp_eq (Subring.inclusion h) (RingHom.id K) hz
    (fun _ _ he => Subtype.ext (congrArg (fun x : S => x.val) he)) rfl

theorem simultaneous (ho : IsOrder o) (hc : ∀ y ∈ B, y ≠ 0 → o y = 0)
    (ha : A ≤ R) (hr : R ≤ B.toSubfield.toSubring)
    (hz : Transcendental A z) (hz' : z ∈ R)
    (hk : Transcendental R k) (hk' : k ∈ B) (ht : t ∈ A)
    (hu : ¬Slice.Over B o u) (hb : OrdGe o u 0) :
    ∃ V : ValuationSubring K, A ≤ V.toSubring ∧ z-t ∈ V.nonunits ∧ k ∈ V.nonunits ∧
      u-1 ∈ V.nonunits ∧ (∀ a, Higher o a 0 → a ∈ V.nonunits) := by
  obtain ⟨S,f,h₁,w,hw,hf,hf',hs⟩ := extend A.subtype t hz
  have hl := into ha hz' hs
  obtain ⟨T,g,h₂,v,hv,hg,hg',hT⟩ := extend f 0 (restrict hl hk)
  have hl' : T ≤ B.toSubfield.toSubring := into (hl.trans hr) hk' hT
  obtain ⟨V,h₃,h₄,h₅,h₆⟩ := last ho hc hl' hu hb g
  refine ⟨V,h₁.trans (h₂.trans h₃),?_,hv ▸ h₄ v hg,h₅,h₆⟩
  have h : f (w-Subring.inclusion h₁ ⟨_,ht⟩) = 0 := by
    rw [map_sub,hf,hf'];exact sub_self _
  rw [← hw]
  exact h₄ (Subring.inclusion h₂ _) ((hg' _).trans h)

end QS.IndependentClock.Refine
