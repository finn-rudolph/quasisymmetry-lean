module

public import QS.Lib.ParticularPlaceCurve
public import QS.Lib.ParticularPlaceOrder
public import QS.Lib.ParticularPlaceLimits
import QS.Lib.MomentFieldPowerPlace
import QS.Lib.MomentFieldPlace
import QS.Lib.MomentFieldValuationGeneral
import Mathlib.Tactic.Linarith

/-! Compactness and the residue field for the exact valuations of `ParticularPlaces`.
The ambient order is not assumed to be discrete. Discreteness enters
only after restriction to the finite family of algebraic generators. -/

public section

namespace QS.PressurePlace

open MomentField
open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k : F} {v : Valuation F ℤᵐ⁰}

theorem ne_coe {x : F} (hx : x ≠ 0) : (x : ℂ⸨X⸩) ≠ 0 := fun h => hx (Subtype.ext h)

theorem IsPlace.extend (hv : IsPlace v) :
    ∃ o : ℂ⸨X⸩ → ℚ, IsOrder o ∧ (∀ f : F, f ≠ 0 → o f = ord v f) ∧
      (∀ c ∈ IntermediateField.adjoin ℝ {ii}, c ≠ 0 → o c = 0) ∧
      ∃ f ∈ F, f ≠ 0 ∧ o f ≠ 0 := by
  obtain ⟨o, ho, he⟩ := exists_isOrder_extend_general F.val.toRingHom (ord_isOrder v)
  change ∀ f : F, f ≠ 0 → o f = ord v f at he
  refine ⟨o, ho, he, ?_, ?_⟩
  · intro c hc hc0
    obtain ⟨a, rfl⟩ := mem_C hc
    have ha : a ≠ 0 := by rintro rfl; exact hc0 (map_zero _)
    exact (he _ ((map_ne_zero (algebraMap ℂ F)).mpr ha)).trans (ord_zero (hv.const_eq ha))
  · obtain ⟨f, hf, h⟩ := (Valuation.isNontrivial_iff_exists_lt_one v).mp hv.1
    exact ⟨f, f.property, ne_coe hf, by rw [he f hf]; exact ((ord_pos hf).mpr h).ne'⟩

theorem transfer_bound {o : ℂ⸨X⸩ → ℚ} (he : ∀ f : F, f ≠ 0 → o f = ord v f)
    {f : F} {r : ℚ} : OrdGe o (f : ℂ⸨X⸩) r ↔ OrdGe (ord v) f r := by
  by_cases hf : f = 0
  · subst f; exact iff_of_true (OrdGe.zero _) (OrdGe.zero _)
  simp only [OrdGe, ne_coe hf, hf, false_or, he f hf]

namespace Curve

theorem residue (h : Curve F k) (hv : IsPlace v) {f : F} (hf : v f ≤ 1) :
    ∃ a : ℂ, HasLimit v f a := by
  obtain ⟨o, ho, he, hC, hnt⟩ := hv.extend
  have hi : ii ∈ realField F := F.algebraMap_mem _
  obtain ⟨t, ht, ht0, hpos, hd⟩ := exists_uniformizer complexConst.deriv
    complexConst.deriv_I hi h.fg h.alg ho hC hnt
  have hge : OrdGe o (f : ℂ⸨X⸩) 0 := (transfer_bound he).mpr (ordGe_zero.mpr hf)
  obtain ⟨c, hc, heq⟩ := exists_residue complexConst.I_sq hi h.alg ho hC ht ht0 hpos hd
    _ f.property hge
  obtain ⟨a, rfl⟩ := mem_C hc
  refine ⟨a, ?_⟩
  have h1 : OrdGe (ord v) (f - algebraMap ℂ F a) (o t) := (transfer_bound he).mp heq
  unfold HasLimit
  by_cases hz : f - algebraMap ℂ F a = 0
  · simp [hz]
  exact (ord_pos hz).mp (lt_of_lt_of_le hpos (h1.resolve_left hz))

theorem pole (h : Curve F k) {f : F} (hf : h.diff f ≠ 0) :
    ∃ v : Valuation F ℤᵐ⁰, IsPlace v ∧ 1 < v f := by
  let _ : CharZero ℂ⸨X⸩ := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  have hf0 : f ≠ 0 := by rintro rfl; exact hf h.diff_zero
  have htr : Transcendental (IntermediateField.adjoin ℝ {ii}) (f : ℂ⸨X⸩) :=
    fun ha => hf (Subtype.ext (complexConst.deriv_eq_zero_of_isAlgebraic ha))
  obtain ⟨o, ho, hc, hfo⟩ := exists_order_pole htr
  have hi : ii ∈ realField F := F.algebraMap_mem _
  obtain ⟨t, -, -, hpos, hd⟩ := exists_uniformizer complexConst.deriv
    complexConst.deriv_I hi h.fg h.alg ho hc ⟨f, f.property, ne_coe hf0, by rw [hfo]; norm_num⟩
  have hoF : IsOrder (fun x : F => o x) := {
    mul x y hx hy := ho.mul _ _ (ne_coe hx) (ne_coe hy)
    add x y hx hy hxy := ho.add _ _ (ne_coe hx) (ne_coe hy) (ne_coe hxy) }
  obtain ⟨w, hw⟩ := valuation_of_discrete hoF hpos
    (fun x hx => hd _ x.property (ne_coe hx))
  have hp : 1 < w f := by
    apply (ord_neg hf0).mp
    have he : o f = ord w f * o t := hw f hf0
    exact neg_of_mul_neg_left (by rw [← he, hfo]; norm_num) hpos.le
  refine ⟨w, ⟨Valuation.IsNontrivial_iff_exists_one_lt.mpr ⟨f, hp⟩, ⟨?_⟩⟩, hp⟩
  intro a ha
  have ha' : algebraMap ℂ F a ≠ 0 := (map_ne_zero _).mpr ha
  have hmem : algebraMap ℂ ℂ⸨X⸩ a ∈ IntermediateField.adjoin ℝ {ii} := by
    rw [← Complex.re_add_im a, map_add, map_mul, ← mapR, ← mapR]
    exact add_mem (IntermediateField.algebraMap_mem _ _) (mul_mem
      (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ rfl))
  have hzero : ord w (algebraMap ℂ F a) = 0 :=
    (mul_eq_zero.mp ((hw _ ha').symm.trans (hc _ hmem (ne_coe ha')))).resolve_right hpos.ne'
  exact le_antisymm (ordGe_zero.mp (OrdGe.of_eq hzero))
    (le_of_not_gt fun hlt => ne_of_gt ((ord_pos ha').mpr hlt) hzero)

/-- A function regular everywhere is constant. -/
theorem constant (h : Curve F k) {f : F} (hf : ∀ w : Valuation F ℤᵐ⁰, IsPlace w → w f ≤ 1) :
    ∃ c : ℂ, f = algebraMap ℂ F c := by
  apply h.eq_const
  by_contra hc
  obtain ⟨w, hw, hp⟩ := h.pole hc
  exact hp.not_ge (hf w hw)

/-- A nonconstant function takes every complex value. -/
theorem takes (h : Curve F k) {f : F} (hf : h.diff f ≠ 0) (a : ℂ) :
    ∃ w : Valuation F ℤᵐ⁰, IsPlace w ∧ HasLimit w f a := by
  have hne : h.diff (f - algebraMap ℂ F a)⁻¹ ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := h.eq_const h0
    have he : f = algebraMap ℂ F (c⁻¹ + a) := by
      rw [map_add, map_inv₀, ← hc, inv_inv, sub_add_cancel]
    exact hf (by rw [he, h.diff_const])
  obtain ⟨w, hw, hp⟩ := h.pole hne
  rw [map_inv₀] at hp
  exact ⟨w, hw, (one_lt_inv₀ (inv_pos.mp (zero_lt_one.trans hp))).mp hp⟩

end Curve

end QS.PressurePlace
