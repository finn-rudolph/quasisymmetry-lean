module

public import QS.Proofs.CoreBinormalMoving
public import QS.Defs.CoreAction
public import QS.Defs.RotationJets
import QS.Proofs.CoreVariationRows
import QS.Proofs.CoreVariationLaplace

/-! Uniform limiting form of the top derivatives. `Regime.formX` and `Regime.formY` are the
pointwise limiting tensor statements. Here the unit vectors may move with the base point. Each
has the prescribed limit on the core, and the rank-one tensor contracts to its own scalar
coefficient because both limiting vectors have unit norm. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}

theorem Tube.Tiny.estimate {T : Tube U Γ s I X Y} (h : T.Tiny f) {η : ℝ} (he : 0 < η) :
    ∀ᶠ t in T.small, ∀ M : ℝ, (∀ z ∈ inside U Γ s t, jetNorm 5 X Y z ≤ M) →
      ∀ y ∈ inside U Γ s t, |f y| ≤ η * M := by
  filter_upwards [h.uniform he] with t ht M hM y hy
  rcases ((jetNorm_nonneg _).trans (hM _ hy)).eq_or_lt with h0 | hm
  · rw [← h0, mul_zero]
    by_contra! hn
    let a := (η + 1) / |f y|
    have ha : 0 < a := by unfold a; positivity
    have hh := ht a ⟨ha, fun z hz =>
      (mul_nonpos_of_nonneg_of_nonpos ha.le ((hM z hz).trans h0.ge)).trans zero_le_one⟩ y hy
    rw [abs_mul, abs_of_pos ha, show a * |f y| = η + 1 from div_mul_cancel₀ _ hn.ne'] at hh
    linarith
  have h1 := ht M⁻¹ ⟨inv_pos.mpr hm, fun z hz =>
    (inv_mul_le_iff₀ hm).mpr (by rw [mul_one]; exact hM _ hz)⟩ y hy
  rw [abs_mul, abs_of_pos (inv_pos.mpr hm), inv_mul_le_iff₀ hm, mul_comm] at h1
  exact h1

theorem limiting_form (H : Regime U Γ s I W B K p Ψ o e r c) :
    HasLimitingForm U Γ s I (varU B K o e) (varV B o e) (binormalField B p)
      (normalField B p) := by
  intro η hη
  let L := binormalField B p
  let N := normalField B p
  let diff := fun (X : E3 → E3) (l : Fin 5 → Fin 3) (k : Fin 3) (y : E3) =>
    pds (List.ofFn l) (comp X k) y - topCoeff X L N y * L y k * ∏ j, N y (l j)
  have hX (l k) : H.tube.Tiny (diff (varU B K o e) l k) := fun x hx P ht =>
    (H.axes hx).discrepancy (H.plane hx) (H.formX hx ht) (H.jet hx ht).X
      (H.setting.varU_smooth o e) l k
  have hY (l k) : H.tube.Tiny (diff (varV B o e) l k) := fun x hx P ht =>
    (H.axes hx).discrepancy (H.plane hx) (H.formY hx ht) (H.jet hx ht).Y
      (H.setting.varV_smooth o e) l k
  have hall := eventually_all.mpr fun l => eventually_all.mpr fun k =>
    ((hX l k).estimate hη).and ((hY l k).estimate hη)
  obtain ⟨v, hv, hh⟩ := hall
  refine ⟨v, hv, ?_⟩
  intro t ht htv M hM y hy l k
  have hs := hh t ht htv l k
  exact ⟨hs.1 M hM y hy, hs.2 M hM y hy⟩

end QS.CoreBinormal
