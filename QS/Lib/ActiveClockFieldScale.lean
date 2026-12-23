module

public import QS.Lib.ActiveClockFieldPole
import QS.Lib.MomentFieldValuationPole
import Mathlib.Tactic.Linarith

/-! A transcendental polar rate gives one of two normalized poles. -/

@[expose] public section

namespace QS.ActiveClock.Polar

open Cert RowLift Packed MomentField

variable {K : Type*} [Field K] {x : ℕ → K} {δ : Derivation ℤ K K} {o : K → ℚ} {e : K}

structure Scale (x : ℕ → K) (δ : Derivation ℤ K K) (o : K → ℚ) (e : K) : Prop
    extends AtPole x δ o where
  ne : e ≠ 0
  pos : 0 < o e
  ga : OrdGe o (x 40) (-(o e))
  gw : OrdGe o (x 41) (-(o e))
  chart : e * x 40 = 1 ∨ (e * x 41 = 1 ∧ Higher o (x 40) (-(o e)))

theorem choose_scale (ho : IsOrder o) {a w : K}
    (h : (a ≠ 0 ∧ o a < 0) ∨ (w ≠ 0 ∧ o w < 0)) :
    ∃ e : K, e ≠ 0 ∧ 0 < o e ∧ OrdGe o a (-(o e)) ∧ OrdGe o w (-(o e)) ∧
      (e * a = 1 ∨ (e * w = 1 ∧ Higher o a (-(o e)))) := by
  by_cases hw : w ≠ 0 ∧ o w < 0 ∧ Higher o a (o w)
  · refine ⟨w⁻¹, inv_ne_zero hw.1, ?_⟩
    rw [ho.inv hw.1, neg_neg]
    exact ⟨neg_pos.mpr hw.2.1, hw.2.2.ge, .of_eq rfl, Or.inr ⟨inv_mul_cancel₀ hw.1, hw.2.2⟩⟩
  obtain ⟨ha, hlt⟩ : a ≠ 0 ∧ o a < 0 := by
    rcases h with h | ⟨hn, hlt⟩
    · exact h
    have h0 : ¬Higher o a (o w) := fun ht => hw ⟨hn, hlt, ht⟩
    exact ⟨(not_or.mp h0).1, (le_of_not_gt (not_or.mp h0).2).trans_lt hlt⟩
  refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
  rw [ho.inv ha, neg_neg]
  refine ⟨neg_pos.mpr hlt, .of_eq rfl, ?_, Or.inl (inv_mul_cancel₀ ha)⟩
  by_contra he
  obtain ⟨hn, hlt'⟩ := not_or.mp he
  exact hw ⟨hn, (lt_of_not_ge hlt').trans hlt, Or.inr (lt_of_not_ge hlt')⟩

theorem rate_pole {F : Type*} [Field F] [Algebra F K] {E : IntermediateField F K}
    (h : Orbit x δ) (hm : ∀ i ∈ fixedState, x i ∈ E)
    (ht : Transcendental E (x 40) ∨ Transcendental E (x 41)) :
    ∃ (o : K → ℚ) (e : K), Scale x δ o e := by
  obtain ⟨i, hi, hi'⟩ : ∃ i, (i = 40 ∨ i = 41) ∧ Transcendental E (x i) := by
    rcases ht with h | h
    · exact ⟨40, Or.inl rfl, h⟩
    · exact ⟨41, Or.inr rfl, h⟩
  obtain ⟨o, ho, hb, hp⟩ := exists_isOrder_pole hi'
  have hne : x i ≠ 0 := fun h => hi' (algebraic_of_mem (h.symm ▸ E.zero_mem))
  have hp' : (x 40 ≠ 0 ∧ o (x 40) < 0) ∨ (x 41 ≠ 0 ∧ o (x 41) < 0) := by
    rcases hi with rfl | rfl
    · exact Or.inl ⟨hne, by rw [hp]; norm_num⟩
    · exact Or.inr ⟨hne, by rw [hp]; norm_num⟩
  obtain ⟨e, he, hpos, ha, hw, hc⟩ := choose_scale ho hp'
  have hb' : ∀ a ∈ E, a ≠ 0 → o a = 0 := fun a h₀ hn =>
    hb ⟨a, h₀⟩ (fun h => hn (congrArg Subtype.val h))
  exact ⟨o, e, ⟨⟨h, ho, fun i hi => hb' _ (hm i hi), fun a => hb' _ (intCast_mem E a),
    hb' _ (E.add_mem (pow_mem (hm 5 (by decide)) _) (pow_mem (hm 12 (by decide)) _))
      h.norm_ne⟩, he, hpos, ha, hw, hc⟩⟩

namespace Scale

variable (p : Scale x δ o e)
include p

theorem gs [CharZero K] : Graded x o (-(o e)) ratesState :=
  p.first p.ga p.gw (p.H_bound (neg_neg_of_pos p.pos) p.ga p.gw)

theorem leading [CharZero K] :
    Higher o (4 * x 40 ^ 4 + x 42 ^ 2) (4 * -(o e)) :=
  p.top_eq (neg_neg_of_pos p.pos) p.gs

theorem p_nonzero (hw : e * x 41 = 1) : x 5 ≠ 0 := by
  intro hp
  have hh := p.h.dp
  rw [hp, map_zero, mul_zero, zero_sub, eq_comm, neg_eq_zero] at hh
  have hw' : x 41 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hw
    exact zero_ne_one hw
  have hy := (mul_eq_zero.mp hh).resolve_left hw'
  exact p.h.norm_ne (by rw [hp, hy]; norm_num)

end Scale

end QS.ActiveClock.Polar
