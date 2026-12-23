module

public import QS.Lib.MomentFieldPowerPlace
import QS.Lib.MomentFieldLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! At a common pole, two logarithmic derivatives are proportional modulo the maximal
ideal if one is bounded. We use the power rule with no closure assumption on the
germ field under differentiation. -/

public section

namespace QS.ParticularConic

open MomentField

variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
  {D : K → K} {L : IntermediateField ℝ K} {ord : K → ℚ} {I u : K} {θ σ : ℚ}

omit [Algebra ℝ K] [CharZero K] in
private theorem logError (ho : IsOrder ord) {a f : K} (hf : f ≠ 0)
    (h : OrdGe ord (D f - (ord f : K) * u * f) (ord f - θ + σ))
    (ha : D f = a * f) : OrdGe ord (a - (ord f : K) * u) (-θ + σ) := by
  have g := ho.ge_div h hf
  rw [ha, ← sub_mul, mul_div_cancel_right₀ _ hf,
      show ord f - θ + σ - ord f = -θ + σ by ring] at g
  exact g

theorem logRatio (ho : IsOrder ord)
    (hc : ∀ c ∈ IntermediateField.adjoin ℝ ({I} : Set K), c ≠ 0 → ord c = 0)
    (hσ : 0 < σ) (hu : u ≠ 0) (huo : ord u = -θ)
    (hr : ∀ y ∈ L, y ≠ 0 →
      OrdGe ord (D y - (ord y : K) * u * y) (ord y - θ + σ))
    {f k a b : K} (hf : f ∈ L) (hf0 : f ≠ 0) (hfo : ord f < 0)
    (hk : k ∈ L) (hk0 : k ≠ 0) (hko : ord k < 0)
    (ha : D f = a * f) (hb : D k = b * k) (hbo : OrdGe ord b 0) :
    ∃ q : ℚ, 0 < q ∧ OrdGe ord (a - (q : K) * b) σ := by
  have he := logError ho hf0 (hr _ hf hf0) ha
  have he' := logError ho hk0 (hr _ hk hk0) hb
  obtain ⟨hz, hzo⟩ := IsPowerRule.ord_ratCast hc hko.ne
  have hlead : ord ((ord k : K) * u) = -θ := by
    rw [ho.mul _ _ hz hu, hzo, zero_add, huo]
  have hh := ho.add_exact (mul_ne_zero hz hu) hlead he' (by linarith)
  rw [add_sub_cancel] at hh
  have hθ : 0 ≤ -θ := by
    rw [← hh.2]
    exact hbo.resolve_left hh.1
  let q := ord f / ord k
  have hq : 0 < q := div_pos_of_neg_of_neg hfo hko
  have hmul : (q : K) * (ord k : K) = (ord f : K) := by
    exact_mod_cast (div_mul_cancel₀ (ord f) hko.ne)
  obtain ⟨_, hqo⟩ := IsPowerRule.ord_ratCast hc hq.ne'
  have h := ho.ge_mul (OrdGe.of_eq hqo) he'
  rw [zero_add, mul_sub, ← mul_assoc (q : K) (ord k : K) u, hmul] at h
  have g := ho.ge_sub he h
  rw [sub_sub_sub_cancel_right] at g
  exact ⟨q, hq, g.mono (by linarith)⟩

end QS.ParticularConic
