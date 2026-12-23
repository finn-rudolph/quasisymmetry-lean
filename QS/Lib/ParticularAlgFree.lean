module

public import QS.Lib.ParticularAlgChartStable
public import QS.Lib.ParticularAlgDependence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries

noncomputable section

open EndPoint Joint Tilt Speed

variable {V : ValuationSubring Germ} {k p T j n x i b pp d f H : Germ}
  (r : Forced k n x p T i b pp d f H)


abbrev extended (k x : Germ) := IntermediateField.adjoin (alg k) {x}

structure Free (k x p : Germ) (V : ValuationSubring Germ) : Prop extends Pole k p V where
  unit : ∀ a ∈ extended k x, a ≠ 0 → V.valuation a = 1
  trans : x ∉ alg k

theorem free_exists (hx : x ∉ alg k) (hp : Transcendental (extended k x) p) :
    ∃ V, Free k x p V := by
  let F := extended k x
  have ht : Transcendental F p⁻¹ := fun h => hp (IsAlgebraic.inv_iff.mp h)
  obtain ⟨v,hv,hu⟩ := over_zero_field F ht
  have hm (a : Germ) (h : a ∈ F) (ha₀ : a ≠ 0) : v.valuation a = 1 := by
    have h₁ : v.valuation a ≤ 1 := hv ⟨a, h⟩
    have h₂ : v.valuation a⁻¹ ≤ 1 := hv ⟨a⁻¹, inv_mem h⟩
    apply le_antisymm h₁
    have h₃ := mul_le_of_le_one_right (show 0 ≤ v.valuation a from zero_le) h₂
    rwa [← map_mul, mul_inv_cancel₀ ha₀, map_one] at h₃
  have hvp : 1 < v.valuation p := by
    by_contra! hh
    have h := lt_of_le_of_lt (mul_le_of_le_one_left zero_le hh) hu
    rw [← map_mul, mul_inv_cancel₀ hp.ne_zero, map_one] at h
    exact lt_irrefl _ h
  exact ⟨v, ⟨fun a h => hm _ (F.algebraMap_mem (⟨a,h⟩ : alg k)), hvp⟩,hm,hx⟩

theorem Free.linear (v : Free k x p V) {a b : Germ} (ha : a ∈ alg k) (hb : b ∈ alg k)
    (h : Near V.valuation (a*x) b) : a = 0 := by
  have hx : x ∈ extended k x := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have he : a*x-b = 0 := by
    by_contra hn
    exact h.diff.ne (v.unit _ (sub_mem (mul_mem ((extended k x).algebraMap_mem
      (⟨a,ha⟩ : alg k)) hx) ((extended k x).algebraMap_mem (⟨b,hb⟩ : alg k))) hn)
  by_contra hn
  have hh := div_mem hb ha
  rw [← sub_eq_zero.mp he,mul_div_cancel_left₀ _ hn] at hh
  exact v.trans hh

def sectionRing (k x p T j : Germ) :=
  Algebra.adjoin ℂ {a | a ∈ alg k ∨ a = x ∨ a = p⁻¹ ∨ a = T*p⁻¹ ∨ a = (T*p⁻¹-j)⁻¹}

namespace Free

theorem baseIn {a : Germ} (h : a ∈ alg k) : a ∈ sectionRing k x p T j :=
  Algebra.subset_adjoin (.inl h)

theorem xIn : x ∈ sectionRing k x p T j := Algebra.subset_adjoin (.inr (.inl rfl))

theorem cIn : p⁻¹ ∈ sectionRing k x p T j := Algebra.subset_adjoin (.inr (.inr (.inl rfl)))

theorem tIn : T*p⁻¹ ∈ sectionRing k x p T j :=
  Algebra.subset_adjoin (.inr (.inr (.inr (.inl rfl))))

theorem iIn : (T*p⁻¹-j)⁻¹ ∈ sectionRing k x p T j :=
  Algebra.subset_adjoin (.inr (.inr (.inr (.inr rfl))))

variable (v : Free k x p V) (hj : Sign j) (ht : Near V.valuation (T*p⁻¹) (-j))

include v hj ht

theorem den : 1 ≤ V.valuation (T*p⁻¹-j) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hm := hj.fixed.mem k
  have hz := ht.sub (v.toPole.base hm)
  by_contra! hl
  have he := v.toPole.eq (sub_mem (neg_mem hm) hm) (zero_mem _) (hz.symm.trans (Near.zero hl))
  exact (mul_ne_zero two_ne_zero hj.ne) (by linear_combination -he)

theorem bound : ∀ a ∈ sectionRing k x p T j, V.valuation a ≤ 1 := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem u hu =>
    rcases hu with hu | hu | hu | hu | hu
    · exact (v.toPole.base hu).le
    · subst u
      exact (v.unit x (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
        (fun he => v.trans (he.symm ▸ zero_mem _))).le
    · subst u; exact v.toPole.inverse.le
    · subst u; exact ht.le
    · subst u; rw [map_inv₀]; exact inv_le_one_of_one_le₀ (den v hj ht)
  | algebraMap z => exact (v.toPole.const z).le
  | add _ _ _ _ h₁ h₂ => exact V.valuation.map_add_le h₁ h₂
  | mul _ _ _ _ h₁ h₂ =>
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le h₂).trans h₁

end Free

end

end QS.ParticularAlg.Signed
