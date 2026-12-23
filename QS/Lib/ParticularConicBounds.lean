module

public import QS.Statements.ParticularPlaces
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The pieces of the place table used for the two invariants. In particular, the
same real profile difference selects a rational number b at every infinity. -/

@[expose] public section

namespace QS.ParticularConic

open PressurePlace
open scoped WithZero LaurentSeries

noncomputable section

/-- This b is the proposed p/x, fixed by the profiles. -/
def ratio (r : PressureProfiles) : ℚ := if r.b 0 2 - r.b 2 0 = 0 then 1 / 2 else 0

theorem ratio_cases (r : PressureProfiles) : ratio r = 0 ∨ ratio r = 1 / 2 := by
  unfold ratio
  split <;> simp

def energy {E : Type*} [Field E] (k x n : E) : E :=
  k ^ 2 * (x ^ 2 + n ^ 2) + n ^ 2 / k ^ 2

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}

structure Bounds (k x p Y n : F) (b : ℚ) : Prop where
  unit : ∀ v : Valuation F ℤᵐ⁰, IsPlace v → v n = 1
  norm : ∀ v : Valuation F ℤᵐ⁰, IsPlace v → v (p ^ 2 + Y ^ 2) ≤ 1
  finite : ∀ v : Valuation F ℤᵐ⁰, IsPlace v → v k ≤ 1 → v (energy k x n) ≤ 1
  pole : ∀ v : Valuation F ℤᵐ⁰, IsPlace v → 1 < v k →
    v x = 1 ∧ v p ≤ 1 ∧ v Y ≤ 1 ∧ v (p - (b : F) * x) < 1

theorem valC (hv : IsPlace v) {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ F c) = 1 :=
  hv.2.eq_one c hc

theorem valRat (hv : IsPlace v) {c : ℚ} (hc : c ≠ 0) : v (c : F) = 1 := by
  have h := valC hv (Rat.cast_ne_zero (α := ℂ) |>.mpr hc)
  rwa [map_ratCast] at h

theorem valRat_le (hv : IsPlace v) (c : ℚ) : v (c : F) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  exact (valRat hv hc).le

theorem valMul {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a * b) ≤ 1 := by
  rw [v.map_mul]
  exact (mul_le_of_le_one_left zero_le ha).trans hb

theorem valSq {a : F} (ha : v a ≤ 1) : v (a ^ 2) ≤ 1 := by
  rw [sq]
  exact valMul ha ha

theorem valMul_lt {a b : F} (ha : v a ≤ 1) (hb : v b < 1) : v (a * b) < 1 := by
  rw [v.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ha) hb

private theorem energyAtZero {k x p Y : F} {n : ℂ}
    (hv : IsPlace v) (hn : n ≠ 0) (hk : k ≠ 0) (hvk : v k < 1)
    (h : ZeroBounds v n (k ^ 2) x p Y) :
    v (energy k x (algebraMap ℂ F n)) ≤ 1 := by
  obtain ⟨J, _, hJ, hlim, hx, _⟩ := h
  have hz : v (algebraMap ℂ F (J * n)) = 1 := valC hv
    (mul_ne_zero (by intro he; rw [he] at hJ; norm_num at hJ) hn)
  have hKx : v (k ^ 2 * x) = 1 := by
    rw [← hz]
    exact v.map_eq_of_sub_lt (by rw [hz]; exact hlim)
  have he : energy k x (algebraMap ℂ F n) =
      (x - algebraMap ℂ F (J * n) / k ^ 2) * (k ^ 2 * x + algebraMap ℂ F (J * n)) +
      k ^ 2 * (algebraMap ℂ F n) ^ 2 := by
    have hj : (algebraMap ℂ F (J * n)) ^ 2 = -(algebraMap ℂ F n) ^ 2 := by
      rw [← map_pow, mul_pow, hJ, neg_one_mul, map_neg, map_pow]
    unfold energy
    field_simp
    linear_combination hj
  rw [he]
  exact v.map_add_le (valMul hx (v.map_add_le hKx.le hz.le))
    (valMul (valSq hvk.le) (valSq (valC hv hn).le))

private theorem infinity {r : PressureProfiles} {x p Y : F} (hv : IsPlace v) (hn : r.n ≠ 0)
    (h : BoundedInfinity v r x (p - x) Y) :
    v x = 1 ∧ v p ≤ 1 ∧ v Y ≤ 1 ∧ v (p - (ratio r : F) * x) < 1 := by
  obtain ⟨hx, hL, hY, _, J, hJ, hj, he⟩ := h
  have hz : v (algebraMap ℂ F (J * r.n)) = 1 := valC hv
    (mul_ne_zero (by intro e; rw [e] at hJ; norm_num at hJ) (Complex.ofReal_ne_zero.mpr hn))
  have hp := v.map_add_le hL hx
  rw [sub_add_cancel] at hp
  refine ⟨(v.map_eq_of_sub_lt (x := algebraMap ℂ F (J * r.n))
    (by rw [hz]; exact hj)).trans hz, hp, hY, ?_⟩
  unfold HasLimit at hj
  rcases he with ⟨he, hl, _⟩ | ⟨he, hl⟩
  · have hb : ratio r = 0 := by unfold ratio; rw [he]; norm_num
    unfold HasLimit at hl
    rw [neg_mul, map_neg] at hl
    have h := v.map_add_lt hl hj
    rw [hb, Rat.cast_zero, zero_mul, sub_zero]
    convert h using 2
    ring
  · have hb : ratio r = 1 / 2 := ite_eq_left he
    unfold HasLimit at hl
    rw [neg_mul, map_div₀, map_neg, map_ofNat] at hl
    have h := v.map_add_lt hl (valMul_lt (valRat_le hv (1 / 2)) hj)
    rw [hb]
    push_cast at h ⊢
    convert h using 2
    ring

theorem boundsOfPlaces (h21 : ParticularPlaces) {d : PressureData} {U : Set ℝ}
    (hc : IsPreconnected U) (hr : d.RegularOn U) (hm : d.MovesOn U)
    (hp : d.ParticularThrough U 3) (h5 : Pressure.P5 d U) (ha : d.AnalyticOn U)
    {s : ℝ} (hs : s ∈ U) (halg : d.LowerAlgebraicAt s) (hk : d.coord s 0 ≠ 0) :
    Bounds (d.coord s 0) (d.germX s) (d.coord s 2) (d.coord s 3)
      (algebraMap ℂ (d.germField s) (d.profiles.n : ℂ)) (ratio d.profiles) := by
  have hn := Complex.ofReal_ne_zero.mpr hr.transverse
  have H := h21 d U hc hr hm hp h5 ha s hs halg
  refine ⟨fun _ hv => valC hv hn, ?_, ?_, fun v hv h =>
    infinity hv hr.transverse ((H v hv).2.2 h).2⟩
  · intro v hv
    rcases lt_trichotomy (v (d.coord s 0)) 1 with h | h | h
    · obtain ⟨_, _, _, _, _, _, hg, _⟩ := (H v hv).2.1 h
      exact hg
    · obtain ⟨_, hp', hy⟩ := (H v hv).1 h
      exact v.map_add_le (valSq hp') (valSq hy)
    · obtain ⟨_, hp', hy, _⟩ := infinity hv hr.transverse ((H v hv).2.2 h).2
      exact v.map_add_le (valSq hp') (valSq hy)
  · intro v hv h
    rcases h.eq_or_lt with h | h
    · have hn' := valC hv hn
      apply v.map_add_le (valMul (valSq h.le)
        (v.map_add_le (valSq ((H v hv).1 h).1) (valSq hn'.le)))
      rw [v.map_div, v.map_pow, v.map_pow, h, hn']
      simp
    exact energyAtZero hv hn hk h ((H v hv).2.1 h)

end

end QS.ParticularConic
