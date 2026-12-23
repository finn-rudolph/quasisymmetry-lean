module

public import QS.Statements.InnerFilling
public import QS.Proofs.InnerFillingSolid
import QS.Proofs.FillingBand
import Mathlib.Topology.Order.Basic
import Mathlib.Order.Interval.Set.OrdConnected

/-! The strict inner sublevel `U₁ = Γ ∪ {x ∈ U \ Γ | s x < t₁}` of a quasisymmetric filling is an
angular filling on `I₁ = J ∩ (-∞, t₁)`.

* Every field but the solid torus is a restriction: for `t < t₁` the level `S_t`, the solid
  `D_t = inside U₁ Γ s t` and the joint charts are unchanged (`leaf_inner`, `inside_inner`).
  `QS.FillingBand.proof` supplies `J = (0, c)`, the open regular region and the leafwise
  pressure.
* The flow diffeomorphism in `QS.InnerSolid.isOpenSolidTorus_inner`
  (`QS/Proofs/InnerFillingSolid.lean`) supplies the solid torus. -/

namespace QS.InnerFillingProof

open Set

variable {U Γ : Set E3} {s : E3 → ℝ} {t₁ t : ℝ}

/-- The regular part of the inner solid. -/
theorem diff_inner : (Γ ∪ {x ∈ U \ Γ | s x < t₁}) \ Γ = {x ∈ U \ Γ | s x < t₁} := by
  ext x
  simp only [mem_sdiff, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨h | h, hn⟩
    · exact absurd h hn
    · exact h
  · intro h
    exact ⟨Or.inr h, h.1.2⟩

theorem leaf_inner (ht : t < t₁) :
    leaf ((Γ ∪ {x ∈ U \ Γ | s x < t₁}) \ Γ) s t = leaf (U \ Γ) s t := by
  rw [diff_inner]
  ext x
  simp only [leaf, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h, -⟩, h'⟩
    exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨h, h' ▸ ht⟩, h'⟩

theorem inside_inner (ht : t < t₁) :
    inside (Γ ∪ {x ∈ U \ Γ | s x < t₁}) Γ s t = inside U Γ s t := by
  unfold inside
  rw [diff_inner]
  congr 1
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h, -⟩, h'⟩
    exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨h, lt_of_le_of_lt h' ht⟩, h'⟩

end QS.InnerFillingProof

open QS QS.InnerFillingProof Set in
public theorem QS.InnerFilling.proof : QS.InnerFilling := by
  intro U Γ B p s hF t₁ ht₁ hvar
  obtain ⟨hEq, -, -, ⟨c, -, hJ⟩, hBand, -⟩ := QS.FillingBand.proof U Γ B p s hF
  set V := U \ Γ with hV
  set V₁ : Set E3 := {x ∈ U \ Γ | s x < t₁} with hV₁
  have ht₁J : t₁ ∈ Ioo 0 c := hJ ▸ ht₁
  have hVo : IsOpen V := hBand.label.isOpen
  have hV₁o : IsOpen V₁ :=
    hF.label.smooth.continuousOn.isOpen_inter_preimage hVo isOpen_Iio
  have hI₁ : s '' V ∩ Iio t₁ = Ioo 0 t₁ := by
    rw [hJ]
    ext t
    simp only [mem_inter_iff, mem_Ioo, mem_Iio]
    constructor
    · rintro ⟨⟨h0, -⟩, h1⟩
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨⟨h0, h1.trans ht₁J.2⟩, h1⟩
  have hsubJ : ∀ t ∈ s '' V ∩ Iio t₁, t ∈ s '' V := fun t ht => ht.1
  have hlt : ∀ t ∈ s '' V ∩ Iio t₁, t < t₁ := fun t ht => ht.2
  have hU₁o : IsOpen (Γ ∪ V₁) := by
    have ha : t₁ / 2 ∈ s '' V := by
      rw [hJ]
      exact ⟨by linarith [ht₁J.1], by linarith [ht₁J.1, ht₁J.2]⟩
    have hsub : interior (inside U Γ s (t₁ / 2)) ⊆ Γ ∪ V₁ := by
      refine interior_subset.trans ?_
      rw [← inside_inner (U := U) (show t₁ / 2 < t₁ by linarith [ht₁J.1])]
      intro x hx
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (by simpa only [diff_inner] using hx.1)
    have he : Γ ∪ V₁ = interior (inside U Γ s (t₁ / 2)) ∪ V₁ := by
      apply Subset.antisymm
      · exact union_subset_union (hF.label.enclosed _ ha).2 subset_rfl
      · exact union_subset hsub subset_union_right
    rw [he]
    exact isOpen_interior.union hV₁o
  have hU₁U : Γ ∪ V₁ ⊆ U := union_subset hF.axis.1 fun x hx => hx.1.1
  refine
    { solid := QS.InnerSolid.isOpenSolidTorus_inner hF hJ hVo ht₁J
      equilibrium := ?_
      axis := ⟨subset_union_left, hF.axis.2⟩
      label := ?_
      enclosed := ?_
      shrinking := ?_
      angular := ?_ }
  · exact
      { isOpen := hU₁o
        field_smooth := hEq.field_smooth.mono hU₁U
        pressure_smooth := hEq.pressure_smooth.mono hU₁U
        nonzero := fun x hx => hEq.nonzero x (hU₁U hx)
        solenoidal := fun x hx => hEq.solenoidal x (hU₁U hx)
        balance := fun x hx => hEq.balance x (hU₁U hx) }
  · rw [diff_inner]
    refine
      { isOpen := hV₁o
        interval_open := by rw [hI₁]; exact isOpen_Ioo
        interval_connected := by rw [hI₁]; exact ordConnected_Ioo
        interval_nonempty := by rw [hI₁]; exact ⟨t₁ / 2, by linarith [ht₁J.1], by linarith [ht₁J.1]⟩
        image_eq := ?_
        smooth := hF.label.smooth.mono fun x hx => hx.1
        regular := fun x hx => hF.label.regular x hx.1
        tangent := fun x hx => hF.label.tangent x hx.1
        compact := ?_
        connected := ?_
        pressure := ?_ }
    · ext t
      simp only [mem_image, mem_inter_iff, mem_Iio, mem_ofPred_eq]
      constructor
      · rintro ⟨x, ⟨hx, hxt⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, hxt⟩
      · rintro ⟨⟨x, hx, rfl⟩, hxt⟩
        exact ⟨x, ⟨hx, hxt⟩, rfl⟩
    · intro t ht
      have e := leaf_inner (U := U) (Γ := Γ) (s := s) (hlt t ht)
      rw [diff_inner] at e
      rw [e]
      exact hF.label.compact t (hsubJ t ht)
    · intro t ht
      have e := leaf_inner (U := U) (Γ := Γ) (s := s) (hlt t ht)
      rw [diff_inner] at e
      rw [e]
      exact hF.label.connected t (hsubJ t ht)
    · intro t ht
      have e := leaf_inner (U := U) (Γ := Γ) (s := s) (hlt t ht)
      rw [diff_inner] at e
      rw [e]
      exact hBand.label.pressure t (hsubJ t ht)
  · intro t ht
    rw [inside_inner (hlt t ht)]
    exact hF.label.enclosed t (hsubJ t ht)
  · intro W hW hΓW
    obtain ⟨ε, hε, hεW⟩ := hF.label.shrinking W hW hΓW
    obtain ⟨x, hx, hxs⟩ := hF.label.small (min ε t₁) (lt_min hε ht₁J.1)
    refine ⟨s x, ⟨⟨x, hx, rfl⟩, lt_of_lt_of_le hxs (min_le_right _ _)⟩, ?_⟩
    rw [inside_inner (lt_of_lt_of_le hxs (min_le_right _ _))]
    rintro y (hy | ⟨hy, hys⟩)
    · exact hΓW hy
    · exact hεW y hy (lt_of_le_of_lt hys (lt_of_lt_of_le hxs (min_le_left _ _)))
  · intro t ht
    rw [leaf_inner (hlt t ht)]
    obtain ⟨X, M, N, b, hX, hMN, -, hb, hBX⟩ := hF.quasisymmetric t (hsubJ t ht)
    refine ⟨X, M, N, b, hX, hMN, hb, ?_, hBX⟩
    by_contra hcon
    push Not at hcon
    apply hvar t ht.1 ht.2
    intro x hx y hy
    obtain ⟨u, rfl⟩ : x ∈ range X := hX.range_eq ▸ hx
    obtain ⟨v, rfl⟩ : y ∈ range X := hX.range_eq ▸ hy
    rw [hBX u, hBX v]
    exact hcon _ _
