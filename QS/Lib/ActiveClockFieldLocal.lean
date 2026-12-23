module

public import QS.Lib.ActiveClockFieldControl
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The ring of controlled elements is local. Its differential quotient at a
nonunit e with e dividing D e is enough for a first-order computation. -/

@[expose] public section

namespace QS.ActiveClock

open MomentField

noncomputable section

variable {K : Type*} [Field K] {o : K → ℚ} (ho : IsOrder o) (D : Derivation ℤ K K)

def controlledD : Derivation ℤ (controlled ho D) (controlled ho D) :=
  let f : controlled ho D →+ controlled ho D :=
    ⟨⟨fun a => ⟨D a.val, Control.step a.property⟩, Subtype.ext (map_zero D)⟩,
      fun a b => Subtype.ext (map_add D a.val b.val)⟩
  Derivation.mk' f.toIntLinearMap fun a b => Subtype.ext (Derivation.leibniz D a.val b.val)

theorem controlledD_apply (a : controlled ho D) :
    (controlledD ho D a).val = D a.val := rfl

theorem controlled_unit (a : controlled ho D) :
    IsUnit a ↔ ¬Higher o a.val 0 := by
  constructor
  · intro h ha
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
    have he : a.val * b.val = 1 := congrArg Subtype.val hb
    have hh := ha.mul_ge ho (Control.bound (D := D) b.property)
    rw [he, zero_add] at hh
    exact (lt_irrefl _ (ho.one ▸ hh.resolve_left one_ne_zero : (0 : ℚ) < 0))
  · intro h
    obtain ⟨hn, hl⟩ := not_or.mp h
    have hi : OrdGe o a.val⁻¹ 0 := Or.inr (by rw [ho.inv hn]; exact neg_nonneg.mpr (le_of_not_gt hl))
    exact isUnit_iff_exists_inv.mpr
      ⟨⟨a.val⁻¹, Control.inv (D := D) a.property ho hi⟩, Subtype.ext (mul_inv_cancel₀ hn)⟩

theorem controlled_local (a b : controlled ho D) (h : IsUnit (a + b)) :
    IsUnit a ∨ IsUnit b := by
  rw [controlled_unit] at h
  rw [controlled_unit, controlled_unit]
  by_contra! hn
  exact h (hn.1.add ho hn.2)

theorem controlled_nat [CharZero K] (hi : ∀ a : ℤ, (a : K) ≠ 0 → o (a : K) = 0)
    (n : ℕ) (hn : n ≠ 0) : IsUnit (n : controlled ho D) := by
  rw [controlled_unit]
  have hn' : (n : K) ≠ 0 := by exact_mod_cast hn
  have h₁ : o (n : K) = 0 := by simpa using hi n (by simpa)
  change ¬ Higher o ((controlled ho D).subtype (n : controlled ho D)) 0
  rw [map_natCast]
  exact not_or.mpr ⟨hn', by rw [h₁]; exact lt_irrefl _⟩

section

variable {R : Type*} [CommRing R] (e : R)

abbrev Reduction := R ⧸ Ideal.span ({e} : Set R)
abbrev reduce : R →+* Reduction e := Ideal.Quotient.mk _

theorem reduce_zero (a : R) : reduce e a = 0 ↔ e ∣ a :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem reduce_self : reduce e e = 0 := (reduce_zero e e).mpr (dvd_refl _)

theorem reduce_eq {a b : R} : reduce e a = reduce e b ↔ e ∣ a - b := by
  rw [← reduce_zero, map_sub, sub_eq_zero]

theorem reduce_nontrivial (he : ¬ IsUnit e) : (1 : Reduction e) ≠ 0 := by
  intro h
  rw [← map_one (reduce e), reduce_zero, isUnit_iff_dvd_one.symm] at h
  exact he h

theorem reduce_derivation (d : Derivation ℤ R R) (h : e ∣ d e) :
    ∃ δ : Derivation ℤ (Reduction e) (Reduction e), ∀ a, δ (reduce e a) = reduce e (d a) := by
  let f := Ideal.Quotient.mkₐ ℤ (Ideal.span ({e} : Set R))
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hd : ∀ a, f a = 0 → f (d a) = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := (reduce_zero e a).mp ha
    change reduce e _ = 0
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, reduce_self,
      (reduce_zero e _).mpr h, zero_mul, mul_zero, add_zero]
  exact ⟨Derivation.liftOfSurjective hf hd, Derivation.liftOfSurjective_apply hf hd⟩

end

end

end QS.ActiveClock
