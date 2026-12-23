module

public import QS.Lib.IndependentClockExclusionSeriesProfile
public import QS.Lib.IndependentClockExclusionSeriesTransport
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Recover complex tilt and oscillator constraints from the first
residue field. Transcendence of the initial clock enters afterwards. -/

public section

namespace QS.ClockExclusion

open ActiveClock MomentField Site Series

theorem scalar_tilt {K : Type*} [Field K] [CharZero K] (ι : ℂ →+* K) (n : ℂ)
    {a : K} (h : 2*a^2+ι n^2 = 0) : ∃ A : ℂ, a = ι A ∧ 2*A^2+n^2 = 0 := by
  obtain ⟨A,hA⟩ := IsAlgClosed.exists_pow_nat_eq (-(n^2)/2) (by decide : 0 < 2)
  have he : 2*A^2+n^2 = 0 := by rw [hA]; ring
  have hf := congrArg ι he
  simp only [map_add,map_mul,map_pow,map_ofNat,map_zero] at hf
  have hs : a^2 = ι A^2 := by linear_combination h/2-hf/2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with ha|ha
  · exact ⟨A,ha,he⟩
  exact ⟨-A,by rw [ha,map_neg],by rw [neg_sq,he]⟩

namespace Rapid

variable {u : Site} (w : Rapid u)

theorem harmonic {z a b d e : ℂ}
    (h : u.constant z + (u.constant a*w.env 19 + u.constant b*w.env 20) +
      (u.constant d*w.env 21 + u.constant e*w.env 22) = 0) :
    Higher u.o (u.test z a b d e) 0 := by
  let f := u.scalar z + (u.scalar a*w.input 19 + u.scalar b*w.input 20) +
    (u.scalar d*w.input 21 + u.scalar e*w.input 22)
  have hh : u.res f = u.res 0 := by
    rw [w.env_low (by decide : 19 < 39),w.env_low (by decide : 20 < 39),
      w.env_low (by decide : 21 < 39),w.env_low (by decide : 22 < 39)] at h
    simpa only [f,map_add,map_mul,map_zero,u.const_val] using h
  have he := (u.res_eq _ _).mp hh
  change Higher _ (c z + (c a*(w.input 19:Ser) + c b*(w.input 20:Ser)) +
    (c d*(w.input 21:Ser) + c e*(w.input 22:Ser))-0) _ at he
  rw [sub_zero,w.input_other (i := 19) (by decide),w.input_other (i := 20) (by decide),
    w.input_other (i := 21) (by decide),w.input_other (i := 22) (by decide)] at he
  exact he

end Rapid
end QS.ClockExclusion
