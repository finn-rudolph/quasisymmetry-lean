module

public import QS.Lib.ParticularConicCurve
import QS.Lib.ParticularConicLog
import QS.Lib.ParticularConicDiscrete
import QS.Lib.MomentFieldPlace

/-! A nonconstant germ has a pole among the places quantified in `ParticularPlaces`.
At the pole we retain a comparison of logarithmic derivatives. -/

public section

namespace QS.ParticularConic

open MomentField PressurePlace
open scoped WithZero LaurentSeries

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k : F}

theorem Curve.pole (h : Curve k) {f : F} (hf : D (F.val f) ≠ 0) :
    ∃ v : Valuation F ℤᵐ⁰, IsPlace v ∧ 1 < v f ∧
      (1 < v k → ∀ a b : F, D (F.val f) = F.val a * F.val f →
        D (F.val k) = F.val b * F.val k → v b ≤ 1 →
        ∃ q : ℚ, 0 < q ∧ v (a - (q : F) * b) < 1) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  obtain ⟨L, hm, hi, hfg, halg⟩ := h.generated
  have mem (y : F) : F.val y ∈ L := (hm _).mpr y.property
  have hf0 : F.val f ≠ 0 := fun e => hf (by rw [e, constants.deriv.zero])
  have hk0 : F.val k ≠ 0 := fun e => h.moving (by rw [e, constants.deriv.zero])
  obtain ⟨ord, ho, hc, hfo⟩ := exists_order_pole
    (k := IntermediateField.adjoin ℝ ({ii} : Set ℂ⸨X⸩)) (z := F.val f)
    (fun ht => hf (constants.deriv_eq_zero_of_isAlgebraic ht))
  have hnt : ∃ y ∈ L, y ≠ 0 ∧ ord y ≠ 0 :=
    ⟨_, mem f, hf0, by rw [hfo]; norm_num⟩
  obtain ⟨τ, _, _, ht, hd⟩ :=
    exists_uniformizer constants.deriv constants.deriv_I hi hfg halg ho hc hnt
  obtain ⟨v, hv⟩ := discreteValuation F.val.toRingHom ho ht
    (fun y hy => hd _ (mem y) ((map_ne_zero _).mpr hy))
  have hv' : ∀ y : F, y ≠ 0 →
      (v y < 1 ↔ 0 < ord (F.val y)) ∧ (1 < v y ↔ ord (F.val y) < 0) := hv
  have hvf : 1 < v f := (hv' _ ((map_ne_zero F.val).mp hf0)).2.mpr (by rw [hfo]; norm_num)
  refine ⟨v, ⟨⟨f, (zero_lt_one.trans hvf).ne', hvf.ne'⟩, ⟨?_⟩⟩, hvf, ?_⟩
  · intro c c0
    have hc' := hc _ (complexIn (IntermediateField.subset_adjoin _ _ (Set.mem_singleton ii)) c)
      ((map_ne_zero _).mpr c0)
    have hs := hv' (algebraMap ℂ F c) ((map_ne_zero _).mpr c0)
    rw [AlgHom.commutes, hc'] at hs
    exact le_antisymm (le_of_not_gt (mt hs.2.mp (lt_irrefl _)))
      (le_of_not_gt (mt hs.1.mp (lt_irrefl _)))
  intro hvk a b ha hb hbv
  obtain ⟨u, θ, σ, hσ, hu, huo, hr⟩ :=
    exists_power_rule_data constants.deriv constants.I_sq constants.deriv_I hi hfg
      (mem k) h.moving halg ho hc hnt
  have hko := (hv' _ ((map_ne_zero F.val).mp hk0)).2.mp hvk
  have hbo : OrdGe ord (F.val b) 0 := by
    by_cases hz : b = 0
    · left
      rw [hz, map_zero]
    exact Or.inr (le_of_not_gt (mt (hv' b hz).2.mpr (not_lt_of_ge hbv)))
  obtain ⟨q, hq, he⟩ := logRatio ho hc hσ hu huo hr
    (mem f) hf0 (by rw [hfo]; norm_num) (mem k) hk0 hko ha hb hbo
  refine ⟨q, hq, ?_⟩
  by_cases hz : a - (q : F) * b = 0
  · rw [hz, map_zero]
    exact zero_lt_one
  apply (hv' _ hz).1.mpr
  have hz' := (map_ne_zero F.val).mpr hz
  rw [map_sub, map_mul, map_ratCast] at hz' ⊢
  exact hσ.trans_le (he.resolve_left hz')

end QS.ParticularConic
