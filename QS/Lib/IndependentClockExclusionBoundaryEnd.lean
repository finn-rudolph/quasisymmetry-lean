module

public import QS.Lib.IndependentClockExclusionBoundaryValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.IntermediateField

/-! Steep Q,C determine the signed correction and the profile in
the divergent-tilt branch. At bounded tilt they already conflict. -/

@[expose] public section

namespace QS.ClockExclusion.Edge

open ActiveClock MomentField

noncomputable section

def z₀ (a : ℚ) := (5*a^2+16*a+8)/(32*(a+1)*(4*a^2-a-2))
def d₁ (a : ℚ) := (4*a+4+8*(a+4)*(a+1)*z₀ a)/a

namespace Boundary

variable {u : Site} {a : ℚ} {j : ℂ}

theorem no_cold (h : Boundary u a j false) : False := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have he := h.cold_q.mul_ge u.ho (u.bounded (u.rational (a^3+4*a^2-3*a-4)))
  have hs : Higher u.o (((-a*(a+1)*(a+2):ℚ)):Ser) 0 := by
    convert h.cold_c.sub u.ho (he.mono (by norm_num)) using 1
    push_cast
    ring
  have hn : -a*(a+1)*(a+2) ≠ 0 := mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr h.pole.positive.ne') (by linarith [h.steep])) (by linarith [h.steep])
  exact hn (by exact_mod_cast u.trivial (u.rational _) hs)

theorem zone_limit (h : Boundary u a j true) :
    Higher u.o (zone u j-(z₀ a:Ser)) 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hf : 0 < 4*a^2-a-2 := by nlinarith [h.steep]
  have hn : 32*(a+1)*(4*a^2-a-2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by linarith [h.steep])) hf.ne'
  have hh : 32*((a:Ser)+1)*(4*(a:Ser)^2-a-2) ≠ 0 := by exact_mod_cast hn
  have he := h.hot_q.mul_ge u.ho (u.bounded (u.rational (3*a)))
  apply Site.cancelRat hn
  convert h.hot_c.add u.ho (he.mono (by norm_num)) using 1
  unfold z₀
  push_cast
  rw [mul_sub,← mul_div_assoc,mul_div_cancel_left₀ _ hh]
  ring

theorem profile (h : Boundary u a j true) : u.d₀ = (d₁ a:ℂ) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have he := h.zone_limit.mul_ge u.ho (u.bounded (u.rational (8*(a+4)*(a+1))))
  have hn : (a:Ser) ≠ 0 := by exact_mod_cast h.pole.positive.ne'
  have hs : Higher u.o (c u.d₀-(d₁ a:Ser)) 0 := by
    apply Site.cancelRat h.pole.positive.ne'
    convert h.hot_q.add u.ho (he.mono (by norm_num)) using 1
    unfold d₁
    push_cast
    field_simp
    ring
  apply c.injective
  rw [map_ratCast]
  exact sub_eq_zero.mp (u.trivial (sub_mem (C_mem _ _) (u.rational _)) hs)

end Boundary
end
end QS.ClockExclusion.Edge
