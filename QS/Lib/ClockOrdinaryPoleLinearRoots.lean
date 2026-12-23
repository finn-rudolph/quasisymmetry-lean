module

public import QS.Lib.ClockOrdinaryPoleLinearCode
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! With r=0, C and the joint M,N equation contradict positivity
of the rational slope. With r nonzero they give exactly the three
linear rows. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Linear

def equation (b s t : ℂ) :=
  (5*b^3-36*b^2-70*b)*t^2 + (52*b^3+186*b^2+221*b+95)*t -
    b^3-6*b^2-9*b-4 + 4843*t*s+20988*s^2+2152*s

theorem nonzero {b : ℚ} (hb : 0 < b) {y : ℂ}
    (hc : y*(6*(b:ℂ)^2+14*b+9-(6*(b:ℂ)^2+10*b)*y^2) = 0)
    (h : equation b 0 (y^2) = 0) : False := by
  rcases mul_eq_zero.mp hc with he|he
  · rw [he] at h
    have hh : (b:ℂ)^3+6*b^2+9*b+4 = 0 := by
      unfold equation at h
      linear_combination -h
    have ht : b^3+6*b^2+9*b+4 = 0 := by exact_mod_cast hh
    exact (by positivity : 0 < b^3+6*b^2+9*b+4).ne' ht
  let D := 6*b^2+10*b
  let N := 6*b^2+14*b+9
  have hd : D ≠ 0 := by unfold D; positivity
  have hy : y^2 = ↑(N/D) := by
    rw [Rat.cast_div,eq_div_iff (Rat.cast_ne_zero.mpr hd)]
    dsimp [N,D]
    push_cast
    linear_combination -he
  rw [hy,equation] at h
  have ht : (5*b^3-36*b^2-70*b)*(N/D)^2 + (52*b^3+186*b^2+221*b+95)*(N/D) -
      b^3-6*b^2-9*b-4 = 0 := by
    simp only [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] at h
    exact_mod_cast h
  field_simp at ht
  dsimp [N,D] at ht
  ring_nf at ht
  exact (ne_of_gt (by positivity)) ht

def Options (s t : ℂ) :=
    (s = -1/9 ∧ t = 0) ∨ (s = 5/583 ∧ t = 0) ∨
    (s = -3711/57904 ∧ t^2 = 29/16 - 4*s)

theorem roots {r y : ℂ} (hc : y*(29-16*y^2-64*r^2) = 0)
    (h : equation 1 (r^2) (y^2) = 0) : Options (r^2) y := by
  unfold equation at h
  rcases mul_eq_zero.mp hc with hy|hy
  · rw [hy] at h
    have hh : (r^2- -1/9)*(r^2-5/583) = 0 := by linear_combination h/20988
    exact (mul_eq_zero.mp hh).elim (fun ha => Or.inl ⟨sub_eq_zero.mp ha,hy⟩)
      (fun ha => Or.inr (Or.inl ⟨sub_eq_zero.mp ha,hy⟩))
  have he : y^2 = 29/16 - 4*r^2 := by linear_combination -hy/16
  rw [he] at h
  refine Or.inr (Or.inr ⟨?_,he⟩)
  ring_nf at h ⊢
  linear_combination 256*h/(45*57904)

end Linear
end

end QS.ClockCurve.Curve.OrdinaryPole
