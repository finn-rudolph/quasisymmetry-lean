module

public import QS.Lib.ParticularAlgSpeed
public import QS.Lib.ParticularAlgBounded
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! On a prescribed norm curve with transcendental p, no affine
equation cuts out the component pair. In particular the tilt must
have a pole over generic k. -/

@[expose] public section

namespace QS.ParticularAlg

open Tilt LaurentSeries

noncomputable section

variable {k p T a b n x : Germ}

private theorem solve_linear {c z : Germ} (hc : c ∈ alg k) (hc₀ : c ≠ 0)
    (hz : c*z ∈ alg k) : z ∈ alg k := by
  simpa only [mul_div_cancel_left₀ _ hc₀] using div_mem hz hc

theorem conic_affine (hG : norm p T ∈ alg k) (hg : norm p T ≠ 0)
    (ha : a ∈ alg k) (hb : b ∈ alg k) (he : T = a*p + b) : p ∈ alg k := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hq : 1 + a^2 ∈ alg k := add_mem (one_mem _) (pow_mem ha 2)
  have h : norm p T = (1 + a^2)*p^2 + 2*a*b*p + b^2 := by
    rw [Tilt.norm, he]
    ring
  by_cases hn : 1 + a^2 = 0
  · rw [h, hn, zero_mul, zero_add] at hG hg
    have ha₀ : a ≠ 0 := by rintro rfl; simp at hn
    have hb₀ : b ≠ 0 := by rintro rfl; simp at hg
    apply solve_linear (mul_mem (mul_mem (ofNat_mem _ 2) ha) hb)
      (mul_ne_zero (mul_ne_zero two_ne_zero ha₀) hb₀)
    simpa using sub_mem hG (pow_mem hb 2)
  have he' : ((1+a^2)*p + a*b)^2 = (1+a^2)*norm p T - b^2 := by rw [h]; ring
  have hh : (1+a^2)*p + a*b ∈ alg k := by
    apply sq_mem
    rw [he']
    exact sub_mem (mul_mem hq hG) (pow_mem hb 2)
  apply solve_linear hq hn
  simpa using sub_mem hh (mul_mem ha hb)

theorem conic_tilt (hG : norm p T ∈ alg k) (hg : norm p T ≠ 0)
    (hk : k ≠ 0) (hn : n ≠ 0) (hm : n ∈ alg k) (hs : p-x ≠ 0)
    (hD : derivative ℂ k = k * (p-x))
    (hX : derivative ℂ x = x^2 + W k n T) (hx : x ∈ alg k) : p ∈ alg k := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hE : relative (p-x) k ∈ alg k := by
    rw [relative_apply, hD, mul_div_cancel_right₀ _ hs]
    exact self_mem _
  have hy := derivation_mem hE hx
  have hv := inv_mem (self_mem k)
  have hden := mul_mem (mul_mem (ofNat_mem (alg k) 2) (pow_mem hv 2)) hm
  refine conic_affine hG hg (div_mem hy hden)
    (div_mem (sub_mem (sub_mem (sub_mem (neg_mem (mul_mem hx hy)) (pow_mem hx 2))
      (mul_mem (neg_mem (pow_mem hv 4)) (pow_mem hm 2))) (pow_mem hm 2)) hden) ?_
  have h : (p-x) * relative (p-x) x = x^2 + W k n T := by
    rw [relative_apply, mul_div_cancel₀ _ hs, hX]
  rw [W] at h
  rw [div_mul_eq_mul_div, ← add_div]
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (inv_ne_zero hk))) hn)).mpr
  linear_combination -h

open Polynomial

/-- The fibre at a pole of the tilt, before choosing any
uniformizer or finite extension. -/
structure Pole (k x : Germ) (V : ValuationSubring Germ) : Prop where
  base_unit : ∀ a : Germ, a ∈ alg k → a ≠ 0 → V.valuation a = 1
  large : 1 < V.valuation x

theorem pole_of_trans (hx : x ∉ alg k) : ∃ V, Pole k x V := by
  have ht : Transcendental (base k) x⁻¹ := fun h =>
    hx (mem_algebraicClosure_iff.mpr (IsAlgebraic.inv_iff.mp h))
  have ht' : Transcendental (alg k) x⁻¹ :=
    (Algebra.IsAlgebraic.transcendental_iff (base k) (alg k)).mp ht
  obtain ⟨V, hV, hv⟩ := over_zero_field (alg k) ht'
  refine ⟨V, ?_, ?_⟩
  · intro a ha h₀
    have h₁ : V.valuation a ≤ 1 := hV ⟨a, ha⟩
    have h₂ : V.valuation a⁻¹ ≤ 1 := hV ⟨a⁻¹, inv_mem ha⟩
    apply le_antisymm h₁
    have h₃ := mul_le_of_le_one_right (show 0 ≤ V.valuation a from zero_le) h₂
    rwa [← map_mul, mul_inv_cancel₀ h₀, map_one] at h₃
  · have h₀ : x ≠ 0 := fun e => hx (e.symm ▸ zero_mem (alg k))
    by_contra! hh
    have h := lt_of_le_of_lt (mul_le_of_le_one_left zero_le hh) hv
    rw [← map_mul, mul_inv_cancel₀ h₀, map_one] at h
    exact lt_irrefl _ h

/-- The denominator of the speed equation before taking the limit. -/
def speedCoeff (k n T g U : Germ) := (4*U + 2*k^2)*T + 4*n*g*k⁻¹^2

theorem conic_coeff {U : Germ} (hk : k ≠ 0) (hn : n ≠ 0) (hm : n ∈ alg k)
    (hG : norm p T ∈ alg k) (hg : norm p T ≠ 0)
    (hU : U ∈ alg k) (hp : p ∉ alg k) : speedCoeff k n T (norm p T) U ≠ 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  intro he
  have ht : (4*U + 2*k^2)*T = -(4*n*norm p T*k⁻¹^2) := eq_neg_of_add_eq_zero_left he
  have ha : 4*U + 2*k^2 ≠ 0 := by
    intro hh
    rw [hh, zero_mul, eq_comm, neg_eq_zero] at ht
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hn) hg)
      (pow_ne_zero _ (inv_ne_zero hk)) ht
  have h : T ∈ alg k := by
    apply solve_linear (add_mem (mul_mem (ofNat_mem _ 4) hU)
      (mul_mem (ofNat_mem _ 2) (pow_mem (self_mem k) 2))) ha
    rw [ht]
    exact neg_mem (mul_mem (mul_mem (mul_mem (ofNat_mem _ 4) hm) hG)
      (pow_mem (inv_mem (self_mem k)) 2))
  apply hp
  apply sq_mem
  simpa only [Tilt.norm, add_sub_cancel_right] using sub_mem hG (pow_mem h 2)

end

end QS.ParticularAlg
