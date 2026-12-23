module

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The third factor of the divergent indicial determinant has
no projective root modulo 31. This excludes every rational root. -/

namespace QS.ClockCurve.Curve.OrdinaryPole.Series

private theorem residue_test :
    ∀ a b : Fin 31, (143492*a^3-2805516*a^2*b+16999595*a*b^2-32205205*b^3 = 0 →
      a = 0 ∧ b = 0) := by decide +kernel

public theorem cubic (q : ℚ) : 143492*q^3-2805516*q^2+16999595*q-32205205 ≠ 0 := by
  intro h
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have he : 143492*(q.num:ℚ)^3-2805516*(q.num:ℚ)^2*q.den+
      16999595*(q.num:ℚ)*(q.den:ℚ)^2-32205205*(q.den:ℚ)^3 = 0 := by
    rw [← Rat.num_div_den q] at h
    field_simp at h
    linear_combination h
  have hi : 143492*q.num^3-2805516*q.num^2*(q.den:ℤ)+
      16999595*q.num*(q.den:ℤ)^2-32205205*(q.den:ℤ)^3 = 0 := by exact_mod_cast he
  have hz := congrArg (fun x : ℤ => (x : ZMod 31)) hi
  push_cast at hz
  obtain ⟨hn,hm⟩ := residue_test (q.num : ZMod 31) (q.den : ZMod 31) hz
  have hn' : 31 ∣ q.num.natAbs :=
    Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd q.num 31).mp hn)
  have hm' : 31 ∣ q.den := (ZMod.natCast_eq_zero_iff q.den 31).mp hm
  have hh := Nat.dvd_gcd hn' hm'
  rw [q.reduced.gcd_eq_one] at hh
  exact (by decide : ¬ 31 ∣ 1) hh

end QS.ClockCurve.Curve.OrdinaryPole.Series
