module

public import QS.Lib.ClockOrdinaryPoleJets
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Iterate D on the normalized jets in 1/k.
Only the factor for δ changes between the two kinds of tests. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Series

structure State where
  a : Form
  X : Seq
  V : Seq
  U : Seq
  tail : ℕ → Seq

namespace State
variable {u : Curve} {v : Place} {t : Probe u v} {z : ℕ → ℂ}
  {w : State} {x : Ser} {s : Seq}

def jets (w : State) (s : Seq) : ℕ → Seq
  | 0 => s
  | i+1 => Seq.mul w.V (Seq.add
      (Seq.mul (Seq.cn (.num (i+1:ℕ))) (jets w s i)) (Seq.diff w.a (jets w s i)))

def slot (w : State) (i : ℕ) :=
  if i < 2 then Seq.cn (.num 1) else
  if i < 4 then Seq.cn (.v i) else
  if i = 4 then w.X else
  if i < 12 then w.jets (Seq.add w.V w.X) (i-5) else
  if i < 19 then w.jets w.U (i-12) else w.tail i

structure Data (w : State) (t : Probe u v) (z : ℕ → ℂ) : Prop where
  a : w.a.val z = t.factor
  X : t.Has z (u.x/u.k) w.X
  V : t.Has z (u.P/u.k) w.V
  U : t.Has z (u.Y/u.k) w.U
  n : z 2 = u.n
  ni : z 3 = u.n⁻¹
  tail : ∀ i, 19 ≤ i → i < 39 → t.Has z (jetVars u.d u.s i) (w.tail i)

theorem advance (u : Curve) (x : Ser) (i : ℕ) :
    derivative ℂ x/u.k^(i+1+1) =
    u.P/u.k * (((i:Ser)+1)*(x/u.k^(i+1)) + derivative ℂ (x/u.k^(i+1))/u.P) := by
  have hn := u.nk
  have hp := nP u
  rw [div_eq_mul_inv x,derivative_mul,derivative_inv (pow_ne_zero _ hn),
    derivative_pow,k_D]
  simp only [pow_succ]
  field_simp
  ring

variable (h : Data w t z)
include h

theorem Data.iter (hx : x ∈ u.E) (hs : t.Has z (x/u.k) s) (i : ℕ) :
    t.Has z ((derivative ℂ)^[i] x/u.k^(i+1)) (w.jets s i) := by
  induction i with
  | zero => rw [Nat.zero_add,pow_one,jets,Function.iterate_zero_apply]; exact hs
  | succ i ih =>
    rw [Function.iterate_succ_apply',advance,jets]
    have hn := t.num z (↑(i+1:ℕ))
    rw [Int.cast_natCast,Nat.cast_succ] at hn
    exact h.V.mul ((hn.mul ih).add
      (ih.diff (div_mem (mem_iter hx i) (pow_mem u.state.1 _)) h.a))

theorem Data.input : Input t z w.slot := by
  intro i hi
  rw [Frame.scaled,unit,slot]
  by_cases h₀ : i < 5
  · interval_cases i
    · change t.Has z (u.k/u.k^(1:ℤ)) (Seq.cn (.num 1))
      rw [zpow_one,div_self u.nk]
      exact t.one z
    · rw [jet_k_inv u.hr u.hs]
      change t.Has z (u.k⁻¹/u.k^(-1:ℤ)) (Seq.cn (.num 1))
      rw [zpow_neg,zpow_one,div_self (inv_ne_zero u.nk)]
      exact t.one z
    · rw [jet_n,show height (degree 2) = 0 by rfl,zpow_zero,div_one]
      exact t.cn z (b := .v 2) h.n
    · have he : jetVars u.d u.s 3 = c u.n⁻¹ := by
        change Pressure.taylorAt (fun _ => u.d.profiles.n⁻¹) _ = _
        rw [taylor_const,Complex.ofReal_inv]
        rfl
      rw [he,show height (degree 3) = 0 by rfl,zpow_zero,div_one]
      exact t.cn z (b := .v 3) h.ni
    · rw [show height (degree 4) = 1 by rfl,zpow_one]
      exact h.X
  rw [ite_eq_right (by omega : ¬ i < 2),ite_eq_right (by omega : ¬ i < 4),
    ite_eq_right (by omega : i ≠ 4)]
  by_cases hp : i < 12
  · have he := jet_p u.d u.s (i-5) (by omega)
    rw [show 5+(i-5) = i by omega] at he
    have hh := h.V.add h.X
    rw [← add_div,← u.pn] at hh
    rw [ite_eq_left hp,he,← Tilt.taylor_iter,
      show height (degree i) = ((↑(i-5+1:ℕ)):ℤ) by unfold degree height; split_ifs <;> simp <;> omega,
      zpow_natCast]
    exact h.iter u.state.2.2.2.2.1 hh (i-5)
  rw [ite_eq_right hp]
  by_cases hy : i < 19
  · have he := jet_Y u.d u.s (i-12) (by omega)
    rw [show 12+(i-12) = i by omega] at he
    rw [ite_eq_left hy,he,← Tilt.taylor_iter,
      show height (degree i) = ((↑(i-12+1:ℕ)):ℤ) by unfold degree height; split_ifs <;> simp <;> omega,
      zpow_natCast]
    exact h.iter u.state.2.2.2.2.2 h.U (i-12)
  rw [ite_eq_right hy,show height (degree i) = 0 by
    unfold degree height; split_ifs <;> first | rfl | omega,zpow_zero,div_one]
  exact h.tail i (by omega) hi

end State
end Series

end

end QS.ClockCurve.Curve.OrdinaryPole
