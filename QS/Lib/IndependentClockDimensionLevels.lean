module

public import QS.Lib.ActiveClockFieldLimitRing
import Mathlib.Tactic.Ring

/-! A differential quotient keeping terms down to a prescribed
positive order. Elements of that order survive, their pairwise
products vanish. No compatibility of the valuation with arbitrary
differentiation is required. -/

@[expose] public section

namespace QS.IndependentClock.Jets

open ActiveClock MomentField

variable {K : Type*} [Field K] {o : K → ℚ} {D : Derivation ℤ K K} {a b : K} {r : ℚ}

def Above (D : Derivation ℤ K K) (o : K → ℚ) (r : ℚ) (a : K) :=
  ∀ n : ℕ, Higher o (D^[n] a) r

def Level (D : Derivation ℤ K K) (o : K → ℚ) (r : ℚ) (a : K) :=
  ∀ n : ℕ, OrdGe o (D^[n] a) r

theorem Above.step (h : Above D o r a) : Above D o r (D a) :=
  fun n => by rw [← Function.iterate_succ_apply];exact h _

theorem Level.step (h : Level D o r a) : Level D o r (D a) :=
  fun n => by rw [← Function.iterate_succ_apply];exact h _

theorem Level.small (h : Level D o r a) (hr : 0 < r) : Vanish D o a :=
  fun n => Higher.of_ge (h n) hr

theorem product {s : ℚ} (ha : Above D o s a) (ho : IsOrder o) (hb : Level D o r b) :
    Above D o (s+r) (a*b) := by
  intro n
  induction n generalizing a b with
  | zero => exact (ha 0).mul_ge ho (hb 0)
  | succ n ih =>
    rw [iter_mul]
    exact (ih ha.step hb).add ho (ih ha hb.step)

theorem Above.eigen (ho : IsOrder o) (ha : Higher o a r)
    (hd : D a = a*b) (hb : Control D o b) : Above D o r a := by
  have aux (n : ℕ) : ∀ v, Control D o v → Higher o (D^[n] (a*v)) r := by
    induction n with
    | zero =>
      intro v hv
      simpa only [add_zero] using! ha.mul_ge ho hv.bound
    | succ n ih =>
      intro v hv
      rw [iter_mul,hd,mul_assoc]
      exact (ih _ (hb.mul ho hv)).add ho (ih _ hv.step)
  intro n
  simpa only [mul_one] using aux n _ (Control.of_const (OrdGe.of_eq ho.one)
    (Derivation.map_one_eq_zero D))

variable (ho : IsOrder o) (D : Derivation ℤ K K) (r : ℚ)

noncomputable def discard : Ideal (controlled ho D) where
  carrier := {z | Above D o r z.val}
  zero_mem' := by
    intro n
    change Higher o (D^[n] 0) r
    rw [Function.iterate_fixed (map_zero D)]
    exact .zero _ _
  add_mem' {u v} hu hv := by
    intro n
    change Higher o (D^[n] (u.val+v.val)) r
    rw [iter_add]
    exact (hu n).add ho (hv n)
  smul_mem' u v hv := by
    change Above D o r (u.val*v.val)
    rw [mul_comm,← add_zero r]
    exact product hv ho (show Level D o 0 u.val from u.property)

noncomputable abbrev Layer := controlled ho D ⧸ discard ho D r

noncomputable abbrev cut : controlled ho D →+* Layer ho D r := Ideal.Quotient.mk _

theorem cut_zero (u : controlled ho D) : cut ho D r u = 0 ↔ Above D o r u.val :=
  Ideal.Quotient.eq_zero_iff_mem

theorem cut_product (u v : controlled ho D) (hu : Vanish D o u.val) (hv : Level D o r v.val) :
    cut ho D r u * cut ho D r v = 0 := by
  rw [← map_mul,cut_zero]
  simpa only [zero_add] using!
    product (show Above D o 0 u.val from hu) ho hv

theorem cut_numeric [CharZero K] (hc : ∀ a : ℤ, (a:K) ≠ 0 → o (a:K) = 0)
    (n : ℕ) (hn : n ≠ 0) : IsUnit (n : Layer ho D r) := by
  simpa only [map_natCast] using (controlled_nat ho D hc n hn).map (cut ho D r)

theorem cut_deriv : ∃ d : Derivation ℤ (Layer ho D r) (Layer ho D r),
    ∀ a, d (cut ho D r a) = cut ho D r (controlledD ho D a) := by
  let f := Ideal.Quotient.mkₐ ℤ (discard ho D r)
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hd : ∀ a, f a = 0 → f (controlledD ho D a) = 0 := by
    intro a ha
    exact (cut_zero ho D r _).mpr (Above.step ((cut_zero ho D r a).mp ha))
  exact ⟨Derivation.liftOfSurjective hf hd,Derivation.liftOfSurjective_apply hf hd⟩

end QS.IndependentClock.Jets
