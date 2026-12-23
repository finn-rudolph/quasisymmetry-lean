module

public import QS.Lib.IndependentClockExclusionFibre

/-! Generators for the image of the coefficient field. The chart
works for either orientation, and for both dimension alternatives. -/

public section

namespace QS.ClockExclusion.Site

open ActiveClock ActiveClock.Torsion Pressure IndependentClock MomentField IntermediateField

variable {u : Site} [Algebra ℝ u.Res] {B : IntermediateField ℝ u.Res}

theorem adjoin_image {S : Set Ser} (hle : adjoin ℂ S ≤ u.F)
    (hc : ∀ z : ℂ, u.constant z ∈ B) (hs : ∀ x ∈ S, u.ρ x ∈ B)
    {a : Ser} (ha : a ∈ adjoin ℂ S) : u.ρ a ∈ B := by
  induction ha using IntermediateField.adjoin_induction with
  | mem x hx => exact hs _ hx
  | algebraMap z => rw [ActiveClock.algebraMap_C,u.ρ_c]; exact hc _
  | add a b ha hb ih jh =>
    rw [(u.good_base (hle ha)).sum (u.good_base (hle hb))]
    exact add_mem ih jh
  | mul a b ha hb ih jh =>
    rw [(u.good_base (hle ha)).prod (u.good_base (hle hb))]
    exact mul_mem ih jh
  | inv a ha ih => rw [u.ρ_inv (hle ha)]; exact inv_mem ih

theorem Fibre.span (f : Fibre u) (hc : ∀ z : ℂ, u.constant z ∈ B)
    (ht : f.t ∈ B) (hx : f.x ∈ B) (z : u.Res) : IsAlgebraic B z := by
  have hm : u.d.pairClockAt u.s ∈ u.F := u.overClock (pairClock_mem _ _)
  have hn : signedClock u.d u.s ∈ u.F := u.overClock (signed_mem _ _)
  have ht' : u.ρ (signedClock u.d u.s) ∈ B := by
    unfold t clock at ht
    split at ht
    · rw [u.ρ_inv hn] at ht
      simpa only [inv_inv] using inv_mem ht
    exact ht
  have h₀ : u.ρ (u.d.pairClockAt u.s) ∈ B := by
    unfold signedClock at ht'
    split at ht'
    · rw [u.ρ_inv hm] at ht'
      simpa only [inv_inv] using inv_mem ht'
    exact ht'
  have hi : ∀ a ∈ u.d.pairClockField u.s, u.ρ a ∈ B :=
    fun _ ha => adjoin_image (S := {u.d.pairClockAt u.s}) u.overClock hc
      (by rintro _ rfl; exact h₀) ha
  apply u.res_algebraic
  intro a
  have ha : (a:Ser) ∈ u.F := a.property
  change u.red (u.lift a (u.coeff_mem ha) (u.bounded ha)) ∈ B
  rw [← (u.good_base ha).value]
  generalize (a:Ser) = b at ha ⊢
  rcases u.shape with h|h
  · rw [h.1] at ha
    exact hi _ ha
  have he : over (u.d.pairClockField u.s) u.x = u.F := h.1.symm
  rw [← he] at ha
  refine adjoin_image he.le hc ?_ ha
  rintro b (rfl|hb)
  · have hv : u.Good (u.rate f.r) := u.good_base (C_mem _ _)
    have hv' : u.ρ (u.rate f.r) ∈ B := by rw [rate,u.ρ_c]; exact hc _
    have hh := mul_mem hx hv'
    rw [x,← f.x_good.prod hv,show u.X f.r*u.rate f.r = u.x from
      div_mul_cancel₀ _ (u.rate_ne _)] at hh
    exact hh
  exact hi _ hb

end QS.ClockExclusion.Site
