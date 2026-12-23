module

public import QS.Lib.IndependentClockExclusionStationTable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Eliminate the two profile combinations from the four limiting
rows. Retain the first profile equation in order to show that the
spin is a scalar even at full speed. -/

@[expose] public section

namespace QS.ClockExclusion.Station

open ActiveClock PressurePlace PressurePlace.Face Formula Edge RowLift Cert MomentField

noncomputable section

variable {K : Type*} [Field K] {o : K → ℚ} {v : IsOrder o}
  {z : ℕ → K} {a : ℕ → Out v} {j k : Out v}

def Values {L : Type*} [Field L] (a : ℕ → L) := fun i => (model i).val a

theorem read (h : Slots v z (Values a) j k) (hk : k ≠ 0) (hj : j^2 = -1)
    {w : ℤ} {p : CPoly} {f : Formula} (hc : ok w p f = true)
    (he : eval z p = 0) : f.val a = 0 := by
  rw [ok,Bool.and_eq_true] at hc
  have hz := h.vanish hk hj hc.1 he
  have hp := hc.2
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hp
  rw [← Formula.eval_poly _ hp.1.2,← hp.2,Formula.eval_poly _ hp.1.1.2,
    val_substitute _ _ hp.1.1.1]
  exact hz

structure Conditions {L : Type*} [Field L] (r t e : L) : Prop where
  tilt : 2*e-1+2*r-2*t^2+8*r*t^2 = 0
  spin : t ≠ 0 → (r-1)*(9*r+2*t^2-4) = 0
  last : (r-1)*(95*r^2*t^2-4*r^2+14*r*(t^2)^2-109*r*t^2+6*r-6*(t^2)^2+34*t^2-2) = 0

theorem compare {L : Type*} [Field L] [CharZero L] {b : ℕ → L}
    (hq : qForm.val b = 0) (hc : cForm.val b = 0)
    (hm : mForm.val b = 0) (hn : nForm.val b = 0) :
    Conditions (b 0) (b 1) (b 2) := by
  have he : chi.val b = 0 := by
    rw [qForm,Formula.val,Formula.val] at hq
    exact (mul_eq_zero.mp hq).resolve_left (by norm_num)
  have hm' : mRem.val b = 0 := by
    rw [mForm,Formula.val,Formula.val,Formula.val,he,mul_zero,zero_add,Formula.val] at hm
    exact (mul_eq_zero.mp hm).resolve_left (by norm_num)
  refine ⟨?_,fun ht => ?_,?_⟩
  · simp only [chi,R,T,e,g,sum,prod,val_power,Formula.val] at he
    push_cast at he
    linear_combination he
  · simp only [cForm,R,T,dm,g,sum,prod,val_power,Formula.val,he] at hc
    push_cast at hc
    apply mul_left_cancel₀ ht
    linear_combination hc/6
  simp only [nForm,nRem,R,T,dm,g,sum,prod,val_power,Formula.val,he,hm'] at hn
  push_cast at hn
  linear_combination hn/48

end
end QS.ClockExclusion.Station
