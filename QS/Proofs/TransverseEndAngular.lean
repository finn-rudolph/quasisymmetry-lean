module

public import QS.Proofs.TransverseInvReduction
import QS.Lib.MomentFieldPowerCore
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At an end, take leading coefficients in a field containing the residue
field. Extend reduction of units multiplicatively, with coefficient 1 on K.
This works even for a nondiscrete ambient order. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField IsLocalRing

noncomputable section

universe u
variable {F : Type u} {E : Type*} [Field F] [Field E]

private theorem extendUnits [IsAlgClosed E] {A B : Type*} [CommGroup A] [CommGroup B]
    (f : A →* B) (hf : Function.Injective f) (g : A →* Eˣ) :
    ∃ h : B →* Eˣ, ∀ a, h (f a) = g a := by
  letI : DivisibleBy (Additive Eˣ) ℕ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn x
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : E) (Nat.pos_of_ne_zero hn)
    have ny : y ≠ 0 := by
      intro h
      rw [h,zero_pow hn] at hy
      exact x.toMul.ne_zero hy.symm
    exact ⟨Additive.ofMul (Units.mk0 y ny), congrArg Additive.ofMul
      (show Units.mk0 y ny ^ n = x.toMul from Units.ext (by simpa using hy))⟩)
  letI := AddGroup.divisibleByIntOfDivisibleByNat (Additive Eˣ)
  obtain ⟨h,e⟩ := (Module.Baer.of_divisible (Additive Eˣ)).extension_property_addMonoidHom
    (MonoidHom.toAdditive f) hf (MonoidHom.toAdditive g)
  exact ⟨MonoidHom.toAdditive.symm h, fun a =>
    congrArg Additive.toMul (DFunLike.congr_fun e (Additive.ofMul a))⟩

variable [Algebra ℝ F] {o : F → ℚ} {K : F}

structure Angular (o : F → ℚ) (K : F) (E : Type*) [Field E] where
  over : Over o
  red : over.W →+* E
  small : ∀ w, Higher o (w : over.W).val 0 → red w = 0
  ac : Fˣ →* Eˣ
  unit : ∀ w : over.Wˣ, (ac (Units.map over.W.subtype.toMonoidHom w) : E) = red w
  normal : ∀ h : K ≠ 0, ac (Units.mk0 K h) = 1

theorem Over.angular [CharZero F] (v : Over o) (n : K ≠ 0) (k : o K ≠ 0) :
    ∃ (E : Type u) (_ : Field E) (_ : CharZero E), Nonempty (Angular o K E) := by
  let E := AlgebraicClosure (ResidueField v.W)
  letI : CharZero (ResidueField v.W) := v.char
  let r := (algebraMap (ResidueField v.W) E).comp (residue v.W)
  let i := Units.map v.W.subtype.toMonoidHom
  let g := zpowersHom Fˣ (Units.mk0 K n)
  have ord (w : v.Wˣ) : o (i w) = 0 := by
    have a : 0 ≤ o (i w) :=
      (v.mem_valuationSubring.mp (w.val.property)).resolve_left (i w).ne_zero
    have b : 0 ≤ o (i w⁻¹) :=
      (v.mem_valuationSubring.mp (w⁻¹.val.property)).resolve_left (i w⁻¹).ne_zero
    rw [map_inv,Units.val_inv_eq_inv_val,v.inv (i w).ne_zero] at b
    linarith
  have inj : Function.Injective (i.coprod g) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    change i a * g b = i c * g d at eq
    have val (w : v.Wˣ) (j : Multiplicative ℤ) :
        o ((i w * g j : Fˣ) : F) = (j.toAdd : ℚ)*o K := by
      rw [Units.val_mul,v.mul _ _ (i w).ne_zero (g j).ne_zero,ord,zero_add]
      change o (((Units.mk0 K n)^j.toAdd : Fˣ) : F) = _
      rw [Units.val_zpow_eq_zpow_val,Units.val_mk0,v.zpow n]
    have e := val a b
    rw [eq,val] at e
    have e' : d.toAdd = b.toAdd := Int.cast_injective (α := ℚ) (mul_right_cancel₀ k e)
    have db : d = b := congrArg Multiplicative.ofAdd e'
    subst d
    have ac := Units.map_injective (f := v.W.subtype.toMonoidHom)
      v.W.subtype_injective (mul_right_cancel eq)
    rw [ac]
  obtain ⟨h,e⟩ := extendUnits (E := E) (i.coprod g) inj
    ((Units.map r.toMonoidHom).comp (MonoidHom.fst _ _))
  refine ⟨E,inferInstance,inferInstance,⟨v,r,?_,h,?_,?_⟩⟩
  · intro w hw
    simp only [r,RingHom.comp_apply,v.red_pos hw,map_zero]
  · intro w
    have eq : h (i w * g 1) = Units.map r.toMonoidHom w := e (w,1)
    rw [map_one,mul_one] at eq
    exact congrArg Units.val eq
  · intro hn
    have eq : h (i 1 * (Units.mk0 K n)^((1 : ℤ))) = Units.map r.toMonoidHom 1 :=
      e (1,Multiplicative.ofAdd 1)
    rwa [map_one,one_mul,zpow_one,map_one] at eq

end

end QS.RankTransverse.V
