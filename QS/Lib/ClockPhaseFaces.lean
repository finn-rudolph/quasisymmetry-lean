module

public import QS.Lib.ClockPhaseSlots
import QS.Lib.ParticularPlaceSignedFace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Extract the two linear equations on each face. At simple zeros
the determinant after removing the common factors is -168m. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}
open PressurePlace PressurePlace.Face PressurePlace.Face.ClockPhase Cert RowLift

variable {y : ℕ → ℂ} {k Q m Z : ℂ}

theorem unit_values (hj : j^2 = -1) (hb : u.B = 0) (hd : u.d₀ = 3)
    (hl : Limits v t atUnit (data u j) (values u y j k 1 1 Q 1)) :
    k^2 = 4*(u.d.profiles.I₂:ℂ)^2 ∧ Q = 0 := by
  obtain ⟨hq,hc,_⟩ := signed_rows u hj
  have eq := check_ok unit_q_value (values u y j k 1 1 Q 1)
  have ec := check_ok unit_c_value (values u y j k 1 1 Q 1)
  unfold values at eq ec hl
  rw [matches_signed,hl.vanish unit_q hq] at eq
  rw [matches_signed,hl.vanish unit_c hc] at ec
  norm_num only [signedQ,stepK,signedC,Face.power,Formula.val,putSign,amplitudes,↓reduceIte] at eq ec
  change (profile u y 26) = 0 at hb
  change 2-4*profile u y 25+2*profile u y 27-profile u y 37 = 3 at hd
  have hq' : k^2 - 4*profile u y 35^2 + 8*Q = 0 := by
    linear_combination eq + k^2*hd - 12*j*hb
  have hc' : 12*k^2 - 48*profile u y 35^2 - 912*Q = 0 := by
    apply mul_left_cancel₀ (sign_ne hj)
    linear_combination ec - 18*j*k^2*hd + 144*hb
  change k^2 = 4*profile u y 35^2 ∧ Q = 0
  constructor
  · linear_combination 19*hq'/21 + hc'/126
  · linear_combination hq'/84 - hc'/1008

theorem zero_values (hj : j^2 = -1) (hb : u.B = 0) (hm : m ≠ 0) (hm' : m+1 ≠ 0)
    (hl : Limits v t lossFour (data u j) (atData (-1) (profile u y) j m 4 Z)) :
    Z = 0 ∧ (u.d.profiles.I₂:ℂ) = 0 := by
  obtain ⟨hq,_,hc⟩ := signed_rows u hj
  have eq := index_ok zero_q_value (profile_n u y) hj m Z
  have ec := index_ok zero_c_value (profile_n u y) hj m Z
  norm_num only [Int.cast_ofNat] at eq ec
  rw [hl.vanish zero_q hq,eq_comm] at eq
  rw [hl.vanish zero_c hc,eq_comm] at ec
  norm_num only [fourQ,fourC,baseFactor,stepK,stepZ,Face.power,Formula.val,args,↓reduceIte] at eq ec
  change profile u y 26 = 0 at hb
  have hn : profile u y 2 ≠ 0 := u.nn
  replace eq := (mul_eq_zero.mp eq).resolve_left (by simp [hm,hm',hn])
  replace ec := (mul_eq_zero.mp ec).resolve_left (by simp [hm,hm',hn])
  have hz : Z = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hm (pow_ne_zero 2 hn))
    linear_combination ((3*m+5)*eq - ec)/168
  refine ⟨hz,?_⟩
  change profile u y 35 = 0
  apply (sq_eq_zero_iff).mp
  rw [hz] at eq
  linear_combination eq + 3*j*hb

end
end QS.ClockCurve.Curve.PhaseTest
