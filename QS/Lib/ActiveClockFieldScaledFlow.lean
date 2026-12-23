module

public import QS.Lib.ActiveClockFieldLayerExpansion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Differential closure of the scaled polar state. -/

@[expose] public section

namespace QS.ActiveClock.Polar

open Cert Packed RowLift MomentField

variable {K : Type*} [Field K] {x : ℕ → K} {e : K} {R : Subring K}
  {δ : Derivation ℤ K K} {o : K → ℚ}

noncomputable def chainRing (ho : IsOrder o) (D : Derivation ℤ K K) (n : ℕ) : Subring K where
  carrier := {a | Chain D o n a}
  zero_mem' := (Control.zero D o).chain _
  one_mem' := (Control.of_const (OrdGe.of_eq ho.one) (Derivation.map_one_eq_zero D)).chain _
  add_mem' ha hb i hi := by rw [iter_add]; exact ho.ge_add (ha i hi) (hb i hi)
  mul_mem' ha hb := Chain.mul ha ho hb
  neg_mem' ha := by
    have hh := Control.neg (Control.of_const (OrdGe.of_eq ho.one) (Derivation.map_one_eq_zero D)) ho
    simpa only [neg_one_mul] using! (hh.chain n).mul ho ha

theorem control_many {S : Set K} (ho : IsOrder o) (D : Derivation ℤ K K)
    (hb : ∀ a ∈ S, OrdGe o a 0)
    (hd : ∀ R : Subring K, S ⊆ R → ∀ a ∈ S, D a ∈ R) :
    S ⊆ controlled ho D := by
  have hh (n : ℕ) : S ⊆ chainRing ho D n := by
    induction n with
    | zero =>
      intro a ha
      change Chain D o 0 a
      intro i hi
      obtain rfl : i = 0 := by omega
      exact hb a ha
    | succ n ih =>
      intro a ha
      exact Chain.next (hb _ ha) (hd _ ih _ ha)
  exact fun a ha n => (show Chain D o n a from hh n ha) n le_rfl

namespace Orbit

variable (h : Orbit x δ) (ha : e * x 40 = 1)
include h ha

theorem de : δ e = 2 - e * (e * x 44) := by
  have h₁ := congrArg δ ha
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero, h.da] at h₁
  linear_combination e * h₁ + (2 * (e * x 40 + 1) - δ e) * ha

theorem dw_scaled : e * δ (e * x 41) =
    (2 - e * (e * x 44)) * (e * x 41) + e ^ 2 * x 42 := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h.dw, h.de ha]
  ring

theorem ds_scaled : e * δ (e ^ 2 * x 42) =
    e * (e ^ 2 * x 45 - 2 * (e * x 44) * (e ^ 2 * x 42)) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h.dh, Derivation.leibniz_pow,
    h.de ha, smul_eq_mul]
  norm_num only [Nat.reduceSub, pow_one, two_smul]
  linear_combination -4 * e ^ 2 * x 42 * ha

theorem dp_scaled : e * δ (x 5) = x 5 - e * x 41 * x 12 := by
  rw [h.dp, mul_sub, ← mul_assoc, ha, one_mul, mul_assoc]

theorem dy_scaled : e * δ (x 12) = x 12 + e * x 41 * x 5 := by
  rw [h.dy, mul_add, ← mul_assoc, ha, one_mul, mul_assoc]

theorem dz_scaled : e * δ (x 43) = -2 * x 43 := by
  rw [h.dz]
  linear_combination -2 * x 43 * ha

theorem fixed_deriv (he : e ∈ R) (hz : Contains R (scaled e x) ratesState) :
    ∀ i ∈ fixedState, e * δ (x i) ∈ R := by
  have hm (i : ℕ) (hi : i ∈ fixedState) : x i ∈ R := by
    have hh := hz i (List.mem_append_right _ hi)
    have hg : ∀ j ∈ fixedState, grade j = 0 := by decide +kernel
    rwa [scaled, hg i hi, pow_zero, one_mul] at hh
  have hw : e * x 41 ∈ R := by
    simpa only [scaled, show grade 41 = 1 from rfl, pow_one] using hz 41 (by decide)
  have hall : ∀ j ∈ fixedState, j = 0 ∨ j = 1 ∨ j = 4 ∨ j = 5 ∨ j = 12 ∨
      j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 43 ∨ j ∈ consts := by decide +kernel
  intro i hi
  rcases hall i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hc
  · rw [h.model.d_k]
    exact R.mul_mem he (R.add_mem (R.mul_mem (R.neg_mem (hm _ hi)) (hm _ (by decide)))
      (R.mul_mem (hm _ hi) (hm _ (by decide))))
  · rw [h.model.d_ki]
    exact R.mul_mem he (R.sub_mem (R.mul_mem (hm _ hi) (hm _ (by decide)))
      (R.mul_mem (hm _ hi) (hm _ (by decide))))
  · rw [h.model.d_x]
    have hi' := hm 1 (by decide)
    have hn := hm 2 (by decide)
    exact R.mul_mem he (R.add_mem (R.add_mem (R.add_mem
      (R.mul_mem (R.neg_mem (pow_mem hi' _)) (pow_mem hn _))
      (R.mul_mem (R.mul_mem (R.mul_mem (ofNat_mem R 2) (pow_mem hi' _)) hn)
        (hm _ (by decide)))) (pow_mem hn _)) (pow_mem (hm _ hi) _))
  · rw [h.dp_scaled ha]; exact R.sub_mem (hm _ hi) (R.mul_mem hw (hm _ (by decide)))
  · rw [h.dy_scaled ha]; exact R.add_mem (hm _ hi) (R.mul_mem hw (hm _ (by decide)))
  · rw [h.model.d_a]
    exact R.mul_mem he (R.mul_mem (R.neg_mem (hm _ (by decide))) (hm _ (by decide)))
  · rw [h.model.d_b]; exact R.mul_mem he (R.mul_mem (hm _ (by decide)) (hm _ (by decide)))
  · rw [h.model.d_c]
    exact R.mul_mem he (R.mul_mem (R.mul_mem (R.neg_mem (ofNat_mem R 2)) (hm _ (by decide)))
      (hm _ (by decide)))
  · rw [h.model.d_d]
    exact R.mul_mem he (R.mul_mem (R.mul_mem (ofNat_mem R 2) (hm _ (by decide)))
      (hm _ (by decide)))
  · rw [h.dz_scaled ha]; exact R.mul_mem (R.neg_mem (ofNat_mem R 2)) (hm _ hi)
  · rw [h.model.consts_ok i hc, mul_zero]; exact R.zero_mem

end Orbit

namespace Scale

variable [CharZero K] (p : Scale x δ o e) (ha : e * x 40 = 1)
include p ha

theorem control :
    e ∈ controlled p.order (e • δ) ∧
      Contains (controlled p.order (e • δ)) (scaled e x) allowed := by
  let S : Set K := {a | a = e ∨ ∃ i ∈ ratesState, a = scaled e x i}
  have h₁ : ∀ a ∈ S, OrdGe o a 0 := by
    rintro _ (rfl | ⟨i, hi, rfl⟩)
    · exact Or.inr p.pos.le
    have h₁ := p.order.ge_mul (p.order.ge_pow (OrdGe.of_eq (a := e) rfl) (grade i)) (p.gs i hi)
    simpa only [scaled, mul_neg, add_neg_cancel] using! h₁
  have h₂ : ∀ R : Subring K, S ⊆ R → ∀ a ∈ S, (e • δ : Derivation ℤ K K) a ∈ R := by
    intro R hs
    have he : e ∈ R := hs (Or.inl rfl)
    have hz : Contains R (scaled e x) ratesState := fun i hi => hs (Or.inr ⟨i, hi, rfl⟩)
    have hp := p.h.scaled_pivots he hz
    have hl : e * x 44 ∈ R := by
      simpa only [scaled, show grade 44 = 1 from rfl, pow_one] using hp 44 (by decide)
    have hb : e ^ 2 * x 45 ∈ R := hp 45 (by decide)
    have hw : e * x 41 ∈ R := by
      simpa only [scaled, show grade 41 = 1 from rfl, pow_one] using hz 41 (by decide)
    have hh : e ^ 2 * x 42 ∈ R := hz 42 (by decide)
    intro a h
    change e * δ a ∈ R
    rcases h with rfl | ⟨i, hi, rfl⟩
    · rw [p.h.de ha]; exact R.mul_mem he (R.sub_mem (ofNat_mem R 2) (R.mul_mem he hl))
    simp only [ratesState, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | rfl | rfl) | hi
    · rw [scaled, show grade 40 = 1 from rfl, pow_one, ha, Derivation.map_one_eq_zero, mul_zero]
      exact R.zero_mem
    · rw [scaled, show grade 41 = 1 from rfl, pow_one, p.h.dw_scaled ha]
      exact R.add_mem (R.mul_mem (R.sub_mem (ofNat_mem R 2) (R.mul_mem he hl)) hw) hh
    · rw [scaled, show grade 42 = 2 from rfl, p.h.ds_scaled ha]
      exact R.mul_mem he (R.sub_mem hb (R.mul_mem (R.mul_mem (ofNat_mem R 2) hl) hh))
    · have hg : ∀ j ∈ fixedState, grade j = 0 := by decide +kernel
      rw [scaled, hg i hi, pow_zero, one_mul]
      exact p.h.fixed_deriv ha he hz _ hi
  have hh := control_many p.order (e • δ) h₁ h₂
  have he := hh (show e ∈ S from Or.inl rfl)
  exact ⟨he, p.h.scaled_frame he (fun i hi => hh (Or.inr ⟨i, hi, rfl⟩))⟩

end Scale

end QS.ActiveClock.Polar
