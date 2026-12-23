module

public import QS.Lib.ClockEndBalanceIndicialAlgebra
public import QS.Lib.ClockEndBalanceIndicialWaves
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Comparison with M at the two possible off-grid inputs at
three quarters. The order chosen for the axial variables can be
earlier than that of the putative oscillator. -/

public section

namespace QS.ClockCurve.Curve.Rates.Indicial.Early

variable {u : Curve} {w : EndPlace u} {f : Grid w} {t a b x v : ℂ}

theorem axial (h : Early f 1 t a b 0 0) (hr : w.index u.k = 3/4) (ht : t^2 = -11/8) :
    a = 0 ∧ b = 0 := by
  have he := h.fit.system
  rw [hr,ht] at he
  have hk := hr
  rw [EndPlace.index,div_eq_iff w.pole.ne] at hk
  exact he.third (by rw [EndPlace.index,le_div_iff_of_neg w.pole]; linarith [h.low,f.pole])
    (div_neg_of_pos_of_neg f.pos w.pole)

theorem value (h : Early f 1 t a b x v) (hr : w.index u.k = 3/4)
    (ht : t^2 = -11/8) (he : elim (3/4) (-11/8) (w.index f.e) a b x = 0) :
    mval (3/4) (-11/8) (w.index f.e) a b x v = -54*(-11/8)*x/5 + 48*(-11/8)*v := by
  have hm := h.fit.residual rfl (h.lower rfl hr) (by rw [hr,ht]; push_cast; exact he)
  rw [hr,ht] at hm
  push_cast at hm
  exact mul_left_cancel₀ (pow_ne_zero 2 u.nn) hm

theorem kill_one (h : Early f 1 t a b x 0) (hr : w.index u.k = 3/4) (ht : t^2 = -11/8)
    (hl : x ≠ 0 → w.index f.e = -1/2) : a = 0 ∧ b = 0 ∧ x = 0 := by
  by_cases hx : x = 0
  · subst x
    obtain ⟨ha,hb⟩ := h.axial hr ht
    exact ⟨ha,hb,rfl⟩
  have he := h.fit.system
  rw [hr,ht,hl hx] at he
  obtain ⟨ha,hb⟩ := he.third_first
  have hm := h.value hr ht (by rw [ha,hb,hl hx]; unfold elim; push_cast; ring)
  rw [ha,hb,hl hx] at hm
  let k : ℂ := mval (3/4) (-11/8) (-1/2) (-35/381) (-4/127) 1 0 + 54*(-11/8)/5
  have hn : k ≠ 0 := by norm_num [k,mval]
  apply False.elim
  apply mul_ne_zero hn hx
  unfold k mval
  unfold mval at hm
  push_cast at hm
  linear_combination hm

theorem kill_two (h : Early f 1 t a b 0 v) (hr : w.index u.k = 3/4) (ht : t^2 = -11/8)
    (hl : v ≠ 0 → w.index f.e = -1/4) : a = 0 ∧ b = 0 ∧ v = 0 := by
  by_cases hv : v = 0
  · subst v
    obtain ⟨ha,hb⟩ := h.axial hr ht
    exact ⟨ha,hb,rfl⟩
  have he := h.fit.system
  rw [hr,ht,hl hv] at he
  obtain ⟨ha,hb⟩ := he.third_second
  have hm := h.value hr ht (by rw [ha,hb,hl hv]; unfold elim; push_cast; ring)
  rw [ha,hb,hl hv] at hm
  let k : ℂ := mval (3/4) (-11/8) (-1/4) (11/30) (-2/5) 0 1 - 48*(-11/8)
  have hn : k ≠ 0 := by norm_num [k,mval]
  apply False.elim
  apply mul_ne_zero hn hv
  unfold k mval
  unfold mval at hm
  push_cast at hm
  linear_combination hm

end QS.ClockCurve.Curve.Rates.Indicial.Early
