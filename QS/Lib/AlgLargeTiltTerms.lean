module

public import QS.Lib.AlgLargeTiltPair
import Mathlib.Tactic.Ring

/-! Initial leading coefficients for the irregular modes. -/

@[expose] public section

namespace QS.LargeTilt.Pair

open Polynomial

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] {t P M : A}

theorem constant (a b : ℂ) : Pair t P M 0 a b (algebraMap ℂ A a*P+algebraMap ℂ A b*M) :=
  ⟨C a,C b,by simp [Lead],by simp [Lead],by rw [aeval_C,aeval_C]⟩

theorem affine (a b c d : ℂ) :
    Pair t P M 1 a c
      ((algebraMap ℂ A a*t+algebraMap ℂ A b)*P+(algebraMap ℂ A c*t+algebraMap ℂ A d)*M) :=
  ⟨_,_,Lead.lin a b,Lead.lin c d,by simp only [map_add,map_mul,aeval_C,aeval_X]⟩

theorem quad (a b c d e f : ℂ) :
    Pair t P M 2 a d
      ((algebraMap ℂ A a*t^2+algebraMap ℂ A b*t+algebraMap ℂ A c)*P+
        (algebraMap ℂ A d*t^2+algebraMap ℂ A e*t+algebraMap ℂ A f)*M) := by
  have q := (affine (t := t) (P := P) (M := M) a b d e).shift.add
    ((constant c f).lower (by decide : 0 < 2))
  rw [add_zero,add_zero] at q
  convert q using 1
  ring

theorem cubic (a b c d e f : ℂ) :
    Pair t P M 3 256 (-256)
      ((256*t^3+algebraMap ℂ A a*t^2+algebraMap ℂ A b*t+algebraMap ℂ A c)*P+
        (-256*t^3+algebraMap ℂ A d*t^2+algebraMap ℂ A e*t+algebraMap ℂ A f)*M) := by
  have q := (quad (t := t) (P := P) (M := M) 256 a b (-256) d e).shift.add
    ((constant c f).lower (by decide : 0 < 3))
  simp only [add_zero,map_neg,map_ofNat] at q
  convert q using 1
  ring

end
end QS.LargeTilt.Pair
