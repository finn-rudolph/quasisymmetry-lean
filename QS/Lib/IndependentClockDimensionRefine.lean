module

public import QS.Lib.IndependentClockDimensionMotion
public import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.Ring

/-! Refine a place by a specialization of a ring of independent
residues. This supplies the boundary point without an implicit flow
or any change to the original germ. -/

@[expose] public section

namespace QS.IndependentClock.Refine

open ActiveClock MomentField

variable {K : Type*} [Field K] {o : K → ℚ} {R : Subring K}

structure Good (R : Subring K) (o : K → ℚ) : Prop where
  ge : ∀ x : R, OrdGe o x.val 0
  injective : ∀ x : R, Higher o x.val 0 → x = 0

namespace Good

variable (ho : IsOrder o) (h : Good R o)

noncomputable section

include ho h

theorem product {a b : K} {x y : R} (hx : Higher o (a-x.val) 0)
    (hy : Higher o (b-y.val) 0) : Higher o (a*b-(x*y).val) 0 := by
  have hb := ho.ge_add hy.ge (h.ge y)
  rw [sub_add_cancel] at hb
  rw [Subring.coe_mul,show a*b-x.val*y.val = (a-x.val)*b+(b-y.val)*x.val by ring]
  simpa only [zero_add] using (hx.mul_ge ho hb).add ho (hy.mul_ge ho (h.ge x))

def thicken (ho : IsOrder o) (h : Good R o) : Subring K where
  carrier := {a | ∃ u : R, Higher o (a-u.val) 0}
  zero_mem' := ⟨0,.inl (sub_self _)⟩
  one_mem' := ⟨1,.inl (sub_self _)⟩
  add_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,by rw [Subring.coe_add,add_sub_add_comm];exact hx.add ho hy⟩
  neg_mem' := by
    rintro a ⟨x,hx⟩
    exact ⟨-x,by rw [Subring.coe_neg,neg_sub_neg,← neg_sub];exact hx.neg ho⟩
  mul_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x*y,h.product ho hx hy⟩

def center (ho : IsOrder o) (h : Good R o) (f : R →+* K) : Ideal (h.thicken ho) where
  carrier := {a | ∃ u : R, f u = 0 ∧ Higher o (a.val-u.val) 0}
  zero_mem' := ⟨0,map_zero f,.inl (sub_self _)⟩
  add_mem' := by
    rintro a b ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
    exact ⟨x+y,by rw [map_add,hx,hy,add_zero],by
      rw [Subring.coe_add,Subring.coe_add,add_sub_add_comm];exact hx'.add ho hy'⟩
  smul_mem' := by
    rintro a b ⟨y,hy,hy'⟩
    obtain ⟨x,hx⟩ := a.property
    exact ⟨x*y,by rw [map_mul,hy,mul_zero],h.product ho hx hy'⟩

theorem refine_place (f : R →+* K) :
    ∃ V : ValuationSubring K, R ≤ V.toSubring ∧
      (∀ u : R, f u = 0 → u.val ∈ V.nonunits) ∧
      (∀ a, Higher o a 0 → a ∈ V.nonunits) := by
  have hh : h.center ho f ≠ ⊤ := by
    intro he
    have hm : (1:h.thicken ho) ∈ h.center ho f := by rw [he];trivial
    obtain ⟨u,hu,hv⟩ := hm
    have hn : 1-u = 0 := h.injective _ hv
    rw [← sub_eq_zero.mp hn,map_one] at hu
    exact one_ne_zero hu
  obtain ⟨V,hv,hi⟩ := Ideal.image_subset_nonunits_valuationSubring _ hh
  refine ⟨V,fun a ha => hv (show a ∈ h.thicken ho from ⟨⟨a,ha⟩,.inl (sub_self _)⟩),?_,?_⟩
  · intro u hu
    exact hi ⟨⟨u.val,⟨u,.inl (sub_self _)⟩⟩,⟨u,hu,.inl (sub_self _)⟩,rfl⟩
  intro a ha
  have hn : Higher o (a-(0:R).val) 0 := by rw [Subring.coe_zero,sub_zero];exact ha
  exact hi ⟨⟨a,⟨0,hn⟩⟩,⟨0,map_zero f,hn⟩,rfl⟩

end
end Good
end QS.IndependentClock.Refine
