module

public import QS.Proofs.TransverseGradingChart
import Mathlib.Tactic.Ring

/-! Extending from chart expressions to the full differential field.
Use the same numerator and denominator on both sides. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Grading

open QS.MomentField

noncomputable section

variable {F E : Type} [Field F] [Field E] [Algebra ℂ F] [Algebra ℂ E]
  {B : Subalgebra ℂ F} {σ : B →ₐ[ℂ] E} {x y : F} {u v : E}

def Rel (σ : B →ₐ[ℂ] E) (x : F) (u : E) :=
  ∃ a b : B, b ≠ 0 ∧ x = a.val / b.val ∧ u = σ a / σ b

namespace Rel

theorem of_chart (a : B) : Rel σ a.val (σ a) :=
  ⟨a,1,one_ne_zero,by simp⟩

theorem scalar (c : ℂ) : Rel σ (algebraMap ℂ F c) (algebraMap ℂ E c) := by
  rw [← σ.commutes]
  exact of_chart (σ := σ) (algebraMap ℂ B c)

theorem zero : Rel σ 0 0 := by simpa using (of_chart (σ := σ) 0)

theorem one : Rel σ 1 1 := by simpa using (of_chart (σ := σ) 1)

theorem num (k : ℕ) [k.AtLeastTwo] : Rel σ (OfNat.ofNat k) (OfNat.ofNat k) := by
  simpa only [map_ofNat] using (scalar (σ := σ) (OfNat.ofNat k : ℂ))

theorem neg (a : Rel σ x u) : Rel σ (-x) (-u) := by
  obtain ⟨c,d,h,rfl,rfl⟩ := a
  exact ⟨-c,d,h,by rw [Subalgebra.coe_neg,neg_div],by rw [map_neg,neg_div]⟩

theorem mul (a : Rel σ x u) (b : Rel σ y v) : Rel σ (x*y) (u*v) := by
  obtain ⟨c,d,h,rfl,rfl⟩ := a
  obtain ⟨s,t,k,rfl,rfl⟩ := b
  exact ⟨c*s,d*t,mul_ne_zero h k,div_mul_div_comm _ _ _ _,by rw [map_mul,map_mul,div_mul_div_comm]⟩

theorem inv (a : Rel σ x u) : Rel σ x⁻¹ u⁻¹ := by
  obtain ⟨c,d,h,rfl,rfl⟩ := a
  by_cases e : c = 0
  · rw [e,Subalgebra.coe_zero,map_zero,zero_div,zero_div,inv_zero,inv_zero]
    exact zero
  exact ⟨d,c,e,inv_div _ _,inv_div _ _⟩

theorem div (a : Rel σ x u) (b : Rel σ y v) : Rel σ (x/y) (u/v) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact a.mul b.inv

theorem sq (a : Rel σ x u) : Rel σ (x^2) (u^2) := by rw [pow_two,pow_two]; exact a.mul a

theorem congr (a : Rel σ x u) (h : x = y) (e : u = v) : Rel σ y v := h ▸ e ▸ a

private theorem val_ne {a : B} (h : a ≠ 0) : a.val ≠ 0 := fun e => h (Subtype.ext e)

variable (inj : Function.Injective σ)
include inj

theorem unique (a : Rel σ x u) (b : Rel σ x v) : u = v := by
  obtain ⟨c,d,h,rfl,rfl⟩ := a
  obtain ⟨s,t,k,e,rfl⟩ := b
  have he : c*t = s*d := Subtype.ext ((div_eq_div_iff (val_ne h)
    (val_ne k)).mp e)
  rw [div_eq_div_iff ((map_eq_zero_iff _ inj).not.mpr h) ((map_eq_zero_iff _ inj).not.mpr k),
    ← map_mul,← map_mul,he]

theorem add (a : Rel σ x u) (b : Rel σ y v) : Rel σ (x+y) (u+v) := by
  obtain ⟨c,d,h,rfl,rfl⟩ := a
  obtain ⟨s,t,k,rfl,rfl⟩ := b
  refine ⟨c*t+d*s,d*t,mul_ne_zero h k,?_,?_⟩
  · exact div_add_div _ _ (val_ne h) (val_ne k)
  rw [map_add,map_mul,map_mul,map_mul]
  exact div_add_div _ _ ((map_eq_zero_iff _ inj).not.mpr h) ((map_eq_zero_iff _ inj).not.mpr k)

theorem sub (a : Rel σ x u) (b : Rel σ y v) : Rel σ (x-y) (u-v) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact add inj a b.neg

variable [Algebra ℝ F] [Algebra ℝ E]

theorem deriv {D : F → F} {L : E → E} (hd : IsRealDeriv D) (hl : IsRealDeriv L)
    (diff : ∀ a : B, Rel σ (D a.val) (L (σ a))) (h : Rel σ x u) :
    Rel σ (D x) (L u) := by
  obtain ⟨a,b,hb,rfl,rfl⟩ := h
  rw [hd.div (val_ne hb),hl.div ((map_eq_zero_iff _ inj).not.mpr hb)]
  exact (sub inj ((diff a).mul (of_chart b)) ((of_chart a).mul (diff b))).div (of_chart b).sq

theorem hom {S : Set F} (h : ∀ a ∈ S, ∃ u, Rel σ a u)
    (hc : ∀ c : ℝ, Rel σ (algebraMap ℝ F c) (algebraMap ℝ E c)) :
    ∃ φ : IntermediateField.adjoin ℝ S →ₐ[ℝ] E, ∀ x, Rel σ x.val (φ x) := by
  have all (x : IntermediateField.adjoin ℝ S) : ∃ u, Rel σ x.val u := by
    obtain ⟨x,hx⟩ := x
    change ∃ u, Rel σ x u
    induction hx using IntermediateField.adjoin_induction with
    | mem a ha => exact h a ha
    | algebraMap c => exact ⟨_,hc c⟩
    | add _ _ _ _ l r => exact ⟨_,add inj l.choose_spec r.choose_spec⟩
    | mul _ _ _ _ l r => exact ⟨_,l.choose_spec.mul r.choose_spec⟩
    | inv _ _ l => exact ⟨_,l.choose_spec.inv⟩
  choose f hf using all
  refine ⟨{
    toFun := f
    map_zero' := unique inj (hf 0) zero
    map_one' := unique inj (hf 1) one
    map_add' := fun x y => unique inj (hf _) (add inj (hf x) (hf y))
    map_mul' := fun x y => unique inj (hf _) ((hf x).mul (hf y))
    commutes' := fun c => unique inj (hf _) (hc c) },hf⟩

end Rel
end
end QS.RankTransverse.V.Fast.Grading
