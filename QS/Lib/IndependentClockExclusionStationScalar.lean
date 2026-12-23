module

public import QS.Lib.IndependentClockExclusionStationRead
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Descent of the two limiting scalars. This does not assume
that the second residue field is algebraic over ℂ. -/

public section

namespace QS.ClockExclusion.Station

variable {L : Type*} [Field L] [CharZero L] (ι : ℂ →+* L) {r t : L} {e : ℂ}

theorem square_scalar {g : ℂ} (h : t^2 = ι g) : ∃ T, t = ι T := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq g (by decide : 0 < 2)
  rw [← ha,map_pow] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hh|hh
  · exact ⟨a,hh⟩
  exact ⟨-a,by rw [map_neg,hh]⟩

theorem Conditions.scalars (h : Conditions r t (ι e)) :
    ∃ R T : ℂ, r = ι R ∧ t = ι T := by
  have he := h.tilt
  by_cases hr : r = 1
  · rw [hr] at he
    have ht : t^2 = ι (-(2*e+1)/6) := by
      rw [map_div₀,map_neg,map_add,map_mul,map_ofNat,map_one,map_ofNat]
      linear_combination he/6
    obtain ⟨T,hT⟩ := square_scalar ι ht
    exact ⟨1,T,by rw [hr,map_one],hT⟩
  have hr' := pow_ne_zero 2 (sub_ne_zero.mpr hr)
  have hn := h.last
  by_cases ht : t = 0
  · refine ⟨1/2,0,?_,by rw [ht,map_zero]⟩
    rw [ht] at hn
    rw [map_div₀,map_one,map_ofNat]
    apply mul_left_cancel₀ hr'
    linear_combination -hn/4
  have hs := (mul_eq_zero.mp (h.spin ht)).resolve_left (sub_ne_zero.mpr hr)
  have hg : t^2 = 2-9*r/2 := by linear_combination hs/2
  rw [hg] at hn
  have hu : (3*r-2)*(16*r-7) = 0 := by
    apply mul_left_cancel₀ hr'
    linear_combination -hn/3
  obtain ⟨R,hR⟩ : ∃ R : ℂ, r = ι R := by
    rcases mul_eq_zero.mp hu with hu|hu
    · exact ⟨2/3,by rw [map_div₀,map_ofNat,map_ofNat];linear_combination hu/3⟩
    exact ⟨7/16,by rw [map_div₀,map_ofNat,map_ofNat];linear_combination hu/16⟩
  have ht' : t^2 = ι (2-9*R/2) := by
    rw [hg,hR,map_sub,map_div₀,map_mul,map_ofNat,map_ofNat]
  obtain ⟨T,hT⟩ := square_scalar ι ht'
  exact ⟨R,T,hR,hT⟩

theorem Conditions.residue {R T : ℂ} (h : Conditions (ι R) (ι T) (ι e)) :
    Residue R (T^2) := by
  constructor
  · intro ht
    have hx : ι T ≠ 0 := (map_ne_zero_iff _ ι.injective).mpr (fun hh => ht (by rw [hh];norm_num))
    apply div_eq_zero_iff.mpr
    left
    apply ι.injective
    simpa only [map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,map_zero] using h.spin hx
  unfold residueN
  apply div_eq_zero_iff.mpr
  left
  rw [mul_assoc]
  apply mul_eq_zero_of_right
  apply ι.injective
  simpa only [map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,map_zero] using h.last

end QS.ClockExclusion.Station
