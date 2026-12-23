module

public import QS.Lib.ActiveClockFieldLocal
public import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Linarith

/-! A differential valuation ring inside a specified intermediate
field. The ambient derivation can be restricted to the ring, then
descended to its residue field. -/

@[expose] public section

namespace QS.IndependentClock

open MomentField ActiveClock IntermediateField

universe u

variable {K : Type u} [Field K] [Algebra ℝ K] {o : K → ℚ}
  {F : IntermediateField ℝ K} {D : Derivation ℤ K K}

structure Disk (F : IntermediateField ℝ K) (D : Derivation ℤ K K) (o : K → ℚ) : Prop where
  order : IsOrder o
  mem : ∀ z ∈ F, D z ∈ F
  bound : ∀ z ∈ F, z ≠ 0 → OrdGe o (D z) (o z)

namespace Disk

variable (p : Disk F D o)

noncomputable section

include p in
theorem ge {a : K} {t : ℚ} (ha : a ∈ F) (ht : OrdGe o a t) :
    OrdGe o (D a) t := by
  by_cases hn : a = 0
  · rw [hn, map_zero]; exact .zero _
  exact (p.bound _ ha hn).mono (ht.resolve_left hn)

include p in
theorem higher {a : K} {t : ℚ} (ha : a ∈ F) (ht : Higher o a t) :
    Higher o (D a) t := by
  by_cases hn : a = 0
  · rw [hn, map_zero]; exact .zero _ _
  exact Higher.of_ge (p.bound _ ha hn) (ht.resolve_left hn)

def ring (p : Disk F D o) : Subring K where
  carrier := {a | a ∈ F ∧ OrdGe o a 0}
  zero_mem' := ⟨F.zero_mem,.zero _⟩
  one_mem' := ⟨F.one_mem,.of_eq p.order.one⟩
  add_mem' ha hb := ⟨F.add_mem ha.1 hb.1,p.order.ge_add ha.2 hb.2⟩
  neg_mem' ha := ⟨F.neg_mem ha.1,p.order.ge_neg ha.2⟩
  mul_mem' ha hb := ⟨F.mul_mem ha.1 hb.1,by simpa only [zero_add] using p.order.ge_mul ha.2 hb.2⟩

theorem ring_mem (a : p.ring) : a.val ∈ F := a.property.1

theorem ring_ge (a : p.ring) : OrdGe o a.val 0 := a.property.2

def deriv : Derivation ℤ p.ring p.ring :=
  let f : p.ring →+ p.ring :=
    ⟨⟨fun a => ⟨D a.val,p.mem _ (p.ring_mem a),p.ge (p.ring_mem a) (p.ring_ge a)⟩,
      Subtype.ext (map_zero D)⟩, fun a b => Subtype.ext (map_add D a.val b.val)⟩
  Derivation.mk' f.toIntLinearMap fun a b => Subtype.ext (Derivation.leibniz D a.val b.val)

theorem deriv_val (a : p.ring) : (p.deriv a).val = D a.val := rfl

def small : Ideal p.ring where
  carrier := {a | Higher o a.val 0}
  zero_mem' := Higher.zero _ _
  add_mem' ha hb := Higher.add ha p.order hb
  smul_mem' r a ha := by
    change Higher o (r.val*a.val) 0
    rw [mul_comm]
    simpa only [zero_add] using Higher.mul_ge ha p.order (p.ring_ge r)

theorem unit (a : p.ring) : IsUnit a ↔ ¬Higher o a.val 0 := by
  constructor
  · intro h ha
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
    have he : a.val*b.val = 1 := congrArg Subtype.val hb
    have ht := ha.mul_ge p.order (p.ring_ge b)
    rw [he, zero_add] at ht
    exact (lt_irrefl _ (p.order.one ▸ ht.resolve_left one_ne_zero : (0 : ℚ) < 0))
  intro ha
  obtain ⟨hn,hl⟩ := not_or.mp ha
  have hi : OrdGe o a.val⁻¹ 0 := Or.inr (by rw [p.order.inv hn]; exact neg_nonneg.mpr (le_of_not_gt hl))
  exact isUnit_iff_exists_inv.mpr
    ⟨⟨_,F.inv_mem (p.ring_mem a),hi⟩,Subtype.ext (mul_inv_cancel₀ hn)⟩

theorem maximal : p.small.IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨(p.unit 1).mp isUnit_one, ?_⟩
  intro I a _ ha hm
  rw [Ideal.eq_top_of_isUnit_mem I hm ((p.unit a).mpr ha)]
  trivial

theorem residue :
    ∃ (L : Type u) (_ : Field L) (π : p.ring →+* L) (δ : Derivation ℤ L L),
      Function.Surjective π ∧ (∀ a, π a = 0 ↔ Higher o a.val 0) ∧
      ∀ a, δ (π a) = π (p.deriv a) := by
  let := p.maximal
  let := Ideal.Quotient.field p.small
  let f := Ideal.Quotient.mkₐ ℤ p.small
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hd : ∀ a, f a = 0 → f (p.deriv a) = 0 := by
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact p.higher (p.ring_mem a) (Ideal.Quotient.eq_zero_iff_mem.mp ha)
  exact ⟨_,inferInstance,Ideal.Quotient.mk p.small,Derivation.liftOfSurjective hf hd,hf,
    fun _ => Ideal.Quotient.eq_zero_iff_mem,Derivation.liftOfSurjective_apply hf hd⟩

end
end Disk
end QS.IndependentClock
