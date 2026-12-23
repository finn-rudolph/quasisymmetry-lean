module

public import QS.Lib.ActiveClockFieldLogEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Differential estimates at a curvature pole. In dimension three the
order of the coefficient derivative can be worse than that of D log k.
We separate the extra rate before making any leading-term comparison. -/

@[expose] public section

namespace QS.ClockExclusion

open ActiveClock ActiveClock.LogOrder MomentField MomentField.Puiseux IntermediateField

variable {K : Type*} [Field K] [Algebra ℝ K] {F : IntermediateField ℝ K}
  {D : K → K} {o : K → ℚ} {k x v f : K} {t m : ℚ}

/-- The derivative on the coefficient field has a fixed part and a
single extra coordinate with velocity v in the ambient field. -/
def Coefficients (F : IntermediateField ℝ K) (D : K → K) (v : K) : Prop :=
  ∃ d e : K → K, IsDerivOn F d ∧ IsDerivOn F e ∧ ∀ a ∈ F, D a = d a + v * e a

theorem fixed (h : IsDerivOn F D) : Coefficients F D 0 :=
  ⟨D, _, h, isDerivOn_zero F, fun _ _ => by simp⟩

theorem moving (h : IsDerivOn F D) (hd : IsDerivative D) (hx : Transcendental F x) :
    Coefficients (Extension F x) D (D x) := by
  obtain ⟨d,hd',hdF,hdx⟩ := exists_derivOn_adjoin_transcendental h hx (zero_mem _)
  obtain ⟨e,he,heF,hex⟩ := exists_derivOn_adjoin_transcendental (isDerivOn_zero F) hx (one_mem _)
  refine ⟨d,e,hd',he,?_⟩
  let g := fun y => D y - (d y + D x * e y)
  have hg : IsDerivInto (Extension F x) g := by
    constructor
    · intro a ha b hb
      unfold g
      rw [hd.add,hd'.add a ha b hb,he.add a ha b hb]
      ring
    · intro a ha b hb
      unfold g
      rw [hd.mul,hd'.mul a ha b hb,he.mul a ha b hb]
      ring
    · intro c
      unfold g
      rw [h.const,hd'.const,he.const,mul_zero,add_zero,sub_zero]
  intro a ha
  apply sub_eq_zero.mp
  apply hg.eq_zero_of_mem_adjoin (S := insert x (F : Set K)) le_rfl _ ha
  rintro y (rfl|hy)
  · unfold g
    rw [hdx,hex,mul_one,zero_add,sub_self]
  · unfold g
    rw [hdF _ hy,heF _ hy,mul_zero,add_zero,sub_self]

variable [CharZero K]

/-- The exact Euler coefficient, without straightening the clock or
adjoining a field of Puiseux series. The term multiplied by v need only
be controlled to order t. -/
theorem split (p : AtInfinity F k o) (hd : IsDerivative D)
    (hc : Coefficients F D v) (ha : IsAlgebraic (Extension F k) f)
    (ht : OrdGe o f t) :
    ∃ b c e, D f = b + v*c + D k / k * (e - (t : K)*f) ∧
      OrdGe o b t ∧ OrdGe o c t ∧ Higher o e t := by
  obtain ⟨d₀,d₁,h₀,h₁,h⟩ := hc
  obtain ⟨δ,hδ,hF,hk,hb⟩ := p.extend_bound h₁ ha F.zero_mem
  rw [zero_mul] at hk
  let G := Extension (Extension F k) f
  let L := fun y => D y - v * δ y
  have hL : IsDerivInto G L := by
    constructor
    · intro a ha b hb
      unfold L
      rw [hd.add,hδ.add a ha b hb]
      ring
    · intro a ha b hb
      unfold L
      rw [hd.mul,hδ.mul a ha b hb]
      ring
    · intro a
      unfold L
      rw [h _ (F.algebraMap_mem a),hF _ (F.algebraMap_mem a),h₀.const,
        add_sub_cancel_right]
  have hLF : IsDerivOn F L := by
    refine ⟨?_,fun a ha b hb => hL.add a (base_le (base_le ha)) b (base_le (base_le hb)),
      fun a ha b hb => hL.mul a (base_le (base_le ha)) b (base_le (base_le hb)),hL.const⟩
    intro a ha
    unfold L
    rw [h _ ha,hF _ ha,add_sub_cancel_right]
    exact h₀.mem a ha
  by_cases hn : f = 0
  · refine ⟨0,0,0,?_,.zero _,.zero _,.zero _ _⟩
    rw [hn,hd.zero,mul_zero,mul_zero,sub_zero,mul_zero,add_zero,add_zero]
  obtain ⟨b,e,he,hb',he'⟩ := p.split_derivative hLF ha hL hn
  change D f - v * δ f = b + (D k - v * δ k) / k * _ at he
  rw [hk,mul_zero,sub_zero] at he
  have hl := ht.resolve_left hn
  refine ⟨b,δ f,e + ((t:K) - (o f:K))*f,?_,hb'.mono hl,
    (hb f variable_mem hn).mono hl, (he'.mono hl).add p.order ?_⟩
  · rw [sub_eq_iff_eq_add.mp he]
    ring
  · rcases hl.eq_or_lt with hte|hlt
    · rw [hte,sub_self,zero_mul]
      exact Higher.zero _ _
    · have hr (r : ℚ) : OrdGe o (r : K) 0 := by
        rw [← map_ratCast (algebraMap ℝ K)]
        exact or_iff_not_imp_left.mpr fun h => (p.base _ (F.algebraMap_mem _) h).ge
      rw [mul_comm]
      simpa only [add_zero] using (Higher.of_ge (OrdGe.of_eq (a := f) rfl) hlt).mul_ge
        p.order (p.order.ge_sub (hr _) (hr _))

/-- Uniform order loss. In particular this includes equality of the
two losses and applies to every jet, not just the coordinates. -/
theorem loss (p : AtInfinity F k o) (hd : IsDerivative D)
    (hc : Coefficients F D v) (ha : IsAlgebraic (Extension F k) f)
    (ht : OrdGe o f t) (hm : m ≤ 0) (hv : OrdGe o v m) (hp : OrdGe o (D k / k) m) :
    OrdGe o (D f) (t+m) := by
  obtain ⟨b,c,e,he,hb,hc,he'⟩ := split p hd hc ha ht
  have hr : OrdGe o (t : K) 0 := by
    rw [← map_ratCast (algebraMap ℝ K)]
    exact or_iff_not_imp_left.mpr fun h => (p.base _ (F.algebraMap_mem _) h).ge
  rw [he,add_comm t]
  exact p.order.ge_add (p.order.ge_add (hb.mono (by linarith)) (p.order.ge_mul hv hc))
    (p.order.ge_mul hp (p.order.ge_sub he'.ge ((p.order.ge_mul hr ht).mono (by linarith))))

theorem principal (p : AtInfinity F k o) (hd : IsDerivative D)
    (hc : Coefficients F D v) (ha : IsAlgebraic (Extension F k) f)
    (ht : OrdGe o f t) (hm : m < 0) (hv : Higher o v m) (hp : OrdGe o (D k / k) m) :
    Higher o (D f + (t : K) * (D k / k) * f) (t+m) := by
  obtain ⟨b,c,e,he,hb,hc,he'⟩ := split p hd hc ha ht
  rw [show D f + (t : K) * (D k / k) * f = b + v*c + e * (D k / k) by rw [he]; ring]
  exact ((Higher.of_ge hb (by linarith)).add p.order
    ((hv.mul_ge p.order hc).mono (by linarith))).add p.order (he'.mul_ge p.order hp)

end QS.ClockExclusion
