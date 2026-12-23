module

public import QS.Lib.ActiveClockFieldLocal
public import QS.Lib.ActiveClockFieldScaledFlow
import Mathlib.Tactic.Linarith

/-! Quotient of the controlled ring by those elements whose entire
differential orbit has positive order. In this quotient we can take
derivatives of leading relations without a continuity assumption on
the ambient derivation. -/

@[expose] public section

namespace QS.ActiveClock

open MomentField

noncomputable section

variable {K : Type*} [Field K] {o : K → ℚ} {D : Derivation ℤ K K}

theorem vanish_of_eigen (ho : IsOrder o) {e a : K} (h : Higher o e 0)
    (hd : D e = e*a) (ha : Control D o a) : Vanish D o e := by
  have aux (n : ℕ) : ∀ b, Control D o b → Higher o (D^[n] (e*b)) 0 := by
    induction n with
    | zero =>
      intro b hb
      simpa only [zero_add] using! h.mul_ge ho hb.bound
    | succ n ih =>
      intro b hb
      rw [iter_mul, hd, mul_assoc]
      exact (ih _ (ha.mul ho hb)).add ho (ih _ hb.step)
  intro n
  simpa only [mul_one] using aux n _ (Control.of_const (OrdGe.of_eq ho.one)
    (Derivation.map_one_eq_zero D))

variable (ho : IsOrder o) (D : Derivation ℤ K K)

def negligible : Ideal (controlled ho D) where
  carrier := {x | Vanish D o x.val}
  zero_mem' := by
    intro n
    change Higher o (D^[n] 0) 0
    rw [Function.iterate_fixed (map_zero D)]
    exact Higher.zero _ _
  add_mem' {x y} hx hy := Vanish.add hx ho hy
  smul_mem' a x hx := by
    change Vanish D o (a.val * x.val)
    rw [mul_comm]
    exact Vanish.mul hx ho a.property

abbrev Limit := (controlled ho D) ⧸ negligible ho D
abbrev limMap : controlled ho D →+* Limit ho D := Ideal.Quotient.mk _

theorem lim_zero (a : controlled ho D) (ha : Vanish D o a.val) : limMap ho D a = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr ha

theorem lim_nat [CharZero K] (hi : ∀ a : ℤ, (a : K) ≠ 0 → o (a : K) = 0)
    (n : ℕ) (hn : n ≠ 0) : IsUnit (n : Limit ho D) := by
  simpa only [map_natCast] using (controlled_nat ho D hi n hn).map (limMap ho D)

theorem lim_nonunit (a : controlled ho D) (ha : Higher o a.val 0) :
    ¬ IsUnit (limMap ho D a) := by
  intro h
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective b
  have he : limMap ho D (a*c - 1) = 0 := by
    rw [map_sub,map_mul,map_one]
    exact sub_eq_zero.mpr hb
  have hh : Vanish D o (a*c - 1).val := Ideal.Quotient.eq_zero_iff_mem.mp he
  have h₁ : Higher o (a.val*c.val) 0 := by
    simpa only [zero_add] using ha.mul_ge ho (Control.bound (D := D) c.property)
  have h₂ : Higher o (a.val*c.val - 1) 0 := hh.higher
  have h₃ := h₁.sub ho h₂
  rw [sub_sub_cancel] at h₃
  exact ho.one.not_gt (h₃.resolve_left one_ne_zero)

theorem lim_deriv :
    ∃ d : Derivation ℤ (Limit ho D) (Limit ho D),
      ∀ a, d (limMap ho D a) = limMap ho D (controlledD ho D a) := by
  let f := Ideal.Quotient.mkₐ ℤ (negligible ho D)
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hd : ∀ a, f a = 0 → f (controlledD ho D a) = 0 := by
    intro a ha
    have hh : Vanish D o a.val := Ideal.Quotient.eq_zero_iff_mem.mp ha
    exact lim_zero ho D _ hh.step
  exact ⟨Derivation.liftOfSurjective hf hd, Derivation.liftOfSurjective_apply hf hd⟩

end

end QS.ActiveClock
