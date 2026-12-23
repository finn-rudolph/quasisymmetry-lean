module

public import QS.Lib.ActiveClockFieldTaylor
public import QS.Lib.ActiveClockFieldOrder
import QS.Lib.MomentFieldValuationPole
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orders on the ambient Taylor field

Test regularity by all rational-valued orders trivial on the constants.
This includes orders whose restriction to the curve is trivial. Conversely
every nonconstant element has a pole by extending its degree order. No
analytic continuation or choice of a smooth representative is involved.
-/

@[expose] public section

namespace QS.ClockCurve

open LaurentSeries TaylorField MomentField ActiveClock IntermediateField
open scoped ComplexConjugate

noncomputable section

abbrev Ser := ℂ⸨X⸩
abbrev c : ℂ →+* Ser := HahnSeries.C

theorem conj_c (a : ℂ) : laurentConj (c a) = c (conj a) := by
  ext i
  simp only [c, coeff_laurentMap, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem conj_real (a : ℝ) : laurentConj (c a) = c a := by
  rw [conj_c, Complex.conj_ofReal]

theorem conj_jet (f : ℝ → ℝ) (s : ℝ) :
    laurentConj (Pressure.taylorAt f s) = Pressure.taylorAt f s := by
  rw [taylor_real, laurentConj_realToLaurent]

structure Place where
  o : Ser → ℚ
  law : IsOrder o
  trivial : ∀ a : ℂ, a ≠ 0 → o (c a) = 0

namespace Place

variable (v : Place)

def bar : Place where
  o a := v.o (laurentConj a)
  law := by
    constructor
    · intro a b ha hb
      rw [map_mul]
      exact v.law.mul _ _ ((map_ne_zero _).mpr ha) ((map_ne_zero _).mpr hb)
    · intro a b ha hb hab
      rw [map_add]
      apply v.law.add _ _ ((map_ne_zero _).mpr ha) ((map_ne_zero _).mpr hb)
      rw [← map_add]
      exact (map_ne_zero _).mpr hab
  trivial a ha := by
    rw [conj_c]
    exact v.trivial _ ((map_ne_zero _).mpr ha)

def reg : Subring Ser where
  carrier := {a | OrdGe v.o a 0}
  one_mem' := OrdGe.of_eq v.law.one
  zero_mem' := OrdGe.zero _
  add_mem' := v.law.ge_add
  neg_mem' := v.law.ge_neg
  mul_mem' := fun ha hb => by simpa using v.law.ge_mul ha hb

def small (a : Ser) := Higher v.o a 0

variable {a b z : Ser}

theorem mem : a ∈ v.reg ↔ OrdGe v.o a 0 := Iff.rfl

theorem bar_mem : a ∈ v.bar.reg ↔ laurentConj a ∈ v.reg := by
  change (a = 0 ∨ 0 ≤ v.o (laurentConj a)) ↔ laurentConj a = 0 ∨ _
  rw [map_eq_zero]

theorem const (a : ℂ) : c a ∈ v.reg := by
  by_cases ha : a = 0
  · rw [ha, map_zero]
    exact v.reg.zero_mem
  exact OrdGe.of_eq (v.trivial a ha)

theorem inv_const (a : ℂ) : (c a)⁻¹ ∈ v.reg := by
  rw [← map_inv₀]
  exact v.const _

theorem inv_mem (h : v.o z ≤ 0) : z⁻¹ ∈ v.reg := by
  by_cases hz : z = 0
  · rw [hz, inv_zero]; exact v.reg.zero_mem
  exact Or.inr (by rw [v.law.inv hz]; exact neg_nonneg.mpr h)

theorem div_const (ha : a ∈ v.reg) (b : ℂ) : a / c b ∈ v.reg := by
  rw [div_eq_mul_inv]; exact v.reg.mul_mem ha (v.inv_const b)

theorem div_mem (ha : a ∈ v.reg) (hb : v.o b ≤ 0) : a / b ∈ v.reg := by
  rw [div_eq_mul_inv]; exact v.reg.mul_mem ha (v.inv_mem hb)

theorem small_inv (hz : v.o z < 0) : v.small z⁻¹ := by
  by_cases h : z = 0
  · exact Or.inl (by rw [h, inv_zero])
  exact Or.inr (by rw [v.law.inv h]; exact neg_pos.mpr hz)

variable {v}

theorem small.regular (h : v.small a) : a ∈ v.reg := Higher.ge h

theorem small.mul (ha : v.small a) (hb : b ∈ v.reg) : v.small (a * b) := by
  simpa only [small, zero_add] using Higher.mul_ge ha v.law hb

theorem small.add (ha : v.small a) (hb : v.small b) : v.small (a + b) :=
  Higher.add ha v.law hb

theorem small.sub (ha : v.small a) (hb : v.small b) : v.small (a - b) :=
  Higher.sub ha v.law hb

theorem small.const_zero {t : ℂ} (ha : v.small (c t)) : t = 0 := by
  by_contra hn
  exact (v.trivial _ hn).not_gt (ha.resolve_left ((map_ne_zero c).mpr hn))

theorem small.unit {t : ℂ} (h : v.small (a - c t)) (ht : t ≠ 0) :
    a ≠ 0 ∧ v.o a = 0 := by
  have e : c t + (a - c t) = a := by ring
  have h' : (a - c t) = 0 ∨ 0 < v.o (a - c t) := h
  rcases h' with h₀ | h₀
  · rw [sub_eq_zero.mp h₀]
    exact ⟨(map_ne_zero c).mpr ht, v.trivial t ht⟩
  simpa only [e] using v.law.add_exact ((map_ne_zero c).mpr ht) (v.trivial t ht)
    (OrdGe.of_eq (rfl : v.o (a - c t) = _)) h₀

end Place

theorem has_pole {a : Ser} (ha : Transcendental ℂ a) : ∃ v : Place, v.o a = -1 := by
  obtain ⟨o, ho, hb, he⟩ := exists_isOrder_pole ha
  exact ⟨⟨o, ho, fun t ht => by rw [← algebraMap_C]; exact hb t ht⟩, he⟩

theorem regular_const {a : Ser} (h : ∀ v : Place, a ∈ v.reg) :
    ∃ t : ℂ, a = c t := by
  have halg : IsAlgebraic ℂ a := by
    by_contra hn
    obtain ⟨v, hv⟩ := has_pole hn
    have hn' : a ≠ 0 := fun he => hn (he.symm ▸ isAlgebraic_zero)
    exact (h v : OrdGe v.o a 0).false_of_exact hn' hv (by decide)
  have hb := mem_algebraicClosure_iff.mpr halg
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ Ser), IntermediateField.mem_bot] at hb
  obtain ⟨t, ht⟩ := hb
  exact ⟨t, ht.symm.trans (algebraMap_C t)⟩

theorem regular_zero {a : Ser} {v : Place} (h : ∀ w : Place, a ∈ w.reg)
    (hv : v.small a) : a = 0 := by
  obtain ⟨t, rfl⟩ := regular_const h
  rw [hv.const_zero, map_zero]

/-- The signed direction of the winding is absorbed into the clock.
Infinity for this clock always has growing sine equal to −i times cosine. -/
structure Phase (z : Ser) : Prop where
  ne : z ≠ 0
  tr : Transcendental ℂ z
  star : laurentConj z = z⁻¹

variable {z : Ser}

theorem Phase.pole (h : Phase z) : ∃ v : Place, v.o z < 0 := by
  obtain ⟨v, hv⟩ := has_pole h.tr
  exact ⟨v, hv.trans_lt (by decide)⟩

theorem Phase.flip (h : Phase z) (v : Place) : v.bar.o z = -v.o z := by
  change v.o (laurentConj z) = _
  rw [h.star, v.law.inv h.ne]

def Ordinary (z a : Ser) : Prop := ∀ v : Place, v.o z = 0 → a ∈ v.reg

theorem Phase.constant {a : Ser} (h : Phase z) (ha : laurentConj a = a)
    (ho : Ordinary z a) (hi : ∀ v : Place, v.o z < 0 → a ∈ v.reg) :
    ∃ t : ℂ, a = c t ∧ conj t = t := by
  have hm (v : Place) : a ∈ v.reg := by
    rcases lt_trichotomy (v.o z) 0 with hv | hv | hv
    · exact hi v hv
    · exact ho v hv
    · have he := v.bar_mem.mp (hi v.bar (by rw [h.flip]; exact neg_neg_of_pos hv))
      rwa [ha] at he
  obtain ⟨t, ht⟩ := regular_const hm
  refine ⟨t, ht, c.injective ?_⟩
  rw [← conj_c, ← ht, ha]

end

end QS.ClockCurve
