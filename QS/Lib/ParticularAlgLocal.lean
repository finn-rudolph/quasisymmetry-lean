module

public import QS.Lib.ParticularAlgMatching
public import QS.Lib.ParticularAlgCollapse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.EndPoint

open Speed Tilt LaurentSeries

noncomputable section

variable {k n x p T i b pp d f H : Germ} {V : ValuationSubring Germ}

/-- The local calculation with finite components uses only these generators. -/
def localRing (k x p T : Germ) : Subalgebra ℂ Germ :=
  Algebra.adjoin ℂ {a | a ∈ alg k ∨ a = x⁻¹ ∨ a = p ∨ a = T}

theorem baseIn {a : Germ} (ha : a ∈ alg k) : a ∈ localRing k x p T :=
  Algebra.subset_adjoin (Or.inl ha)

theorem cIn : x⁻¹ ∈ localRing k x p T := Algebra.subset_adjoin (Or.inr (Or.inl rfl))

theorem pIn : p ∈ localRing k x p T := Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl rfl)))

theorem tIn : T ∈ localRing k x p T := Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr rfl)))

variable (r : Forced k n x p T i b pp d f H) (v : Pole k x V)

include r v in
theorem finite_bound (hb : V.valuation p ≤ 1) :
    ∀ a ∈ localRing k x p T, V.valuation a ≤ 1 := by
  have ht : V.valuation T ≤ 1 := by
    have h := ((v.base r.hG).sub ((Near.refl hb).pow 2)).le
    rw [Tilt.norm, add_sub_cancel_left, map_pow] at h
    exact le_of_not_gt (fun he => (not_lt.mpr h) (one_lt_pow₀ he (by decide)))
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem u hu =>
    rcases hu with hu | rfl | rfl | rfl
    · exact (v.base hu).le
    · exact v.inverse.le
    · exact hb
    · exact ht
  | algebraMap z => exact (v.const z).le
  | add _ _ _ _ h₁ h₂ => exact V.valuation.map_add_le h₁ h₂
  | mul _ _ _ _ h₁ h₂ =>
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le h₂).trans h₁

include r

theorem Wmem : W k n T ∈ localRing k x p T := by
  have hn : n ∈ localRing k x p T := baseIn r.hm
  have hk : k⁻¹ ∈ localRing k x p T := baseIn (inv_mem (self_mem k))
  exact add_mem (add_mem (mul_mem (neg_mem (pow_mem hk 4)) (pow_mem hn 2))
    (mul_mem (mul_mem (mul_mem (ofNat_mem _ 2) (pow_mem hk 2)) hn) tIn)) (pow_mem hn 2)

theorem line_mem : slope k n p T i b H ∈ localRing k x p T ∧
    offset k n p T i b pp d f ∈ localRing k x p T := by
  have hn : n ∈ localRing k x p T := baseIn r.hm
  have hb : b ∈ localRing k x p T := baseIn (r.rb.fixed.mem _)
  have hi : i ∈ localRing k x p T := baseIn (r.ri.fixed.mem _)
  have hk : k ∈ localRing k x p T := baseIn (self_mem k)
  have hy : k⁻¹ ∈ localRing k x p T := baseIn (inv_mem (self_mem k))
  have hg : norm p T ∈ localRing k x p T := baseIn r.hG
  have hd : d ∈ localRing k x p T := baseIn (r.rd.fixed.mem _)
  constructor
  · exact add_mem (add_mem (mul_mem (mul_mem (ofNat_mem _ 4) (sub_mem (pow_mem hi 2)
      (baseIn (r.rH.fixed.mem k)))) pIn) (mul_mem (mul_mem (ofNat_mem _ 12) hb) tIn))
      (mul_mem (mul_mem (mul_mem (ofNat_mem _ 6) hn) (pow_mem hk 2)) hb)
  · exact add_mem (add_mem (mul_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem _ 12)) hn)
      hb) pIn) (pow_mem hy 2)) (mul_mem (mul_mem (mul_mem (ofNat_mem _ 4) hn)
      (sub_mem (mul_mem (sub_mem (pow_mem hi 2) (mul_mem (ofNat_mem _ 3) hg)) (pow_mem hy 2)) hd)) tIn))
      (baseIn r.part)

theorem base_rate {a : Germ} (ha : a ∈ alg k) :
    ∃ u ∈ alg k, derivative ℂ a = (p-x)*u := by
  have he : relative (p-x) k ∈ alg k := by
    rw [relative_apply, r.Dk, mul_div_cancel_right₀ _ r.hs]
    exact self_mem k
  exact ⟨_, derivation_mem he ha, by rw [relative_apply, mul_div_cancel₀ _ r.hs]⟩

theorem denominator : 4*n*norm p T*k⁻¹^2 ∈ alg k ∧ 4*n*norm p T*k⁻¹^2 ≠ 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  exact ⟨mul_mem (mul_mem (mul_mem (ofNat_mem _ 4) r.hm) r.hG) (pow_mem (inv_mem (self_mem k)) 2),
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) r.hn) r.hg)
      (pow_ne_zero 2 (inv_ne_zero r.hk.ne_zero))⟩

end

end QS.ParticularAlg.EndPoint
