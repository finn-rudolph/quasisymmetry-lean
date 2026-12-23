module

public import QS.Lib.ClockPhaseSlowEval
public import QS.Lib.ClockPhaseJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A strict monomial bound gives a zero limit after rescaling.
Only the finite support used by the two checked rows needs bounds. -/

@[expose] public section

namespace QS.ClockCurve.PhaseSlow

open Pressure ActiveClock Packed Cert RowLift LaurentSeries TaylorField MomentField
open Curve Curve.PhaseTest Curve.Ramification

noncomputable section

variable {u : Curve} {j : ℂ} {a : Ser} {p : Packed}

variable {w : Place} {t : Ser} {x : ℕ → Ser} {b : ℤ}

def Bounds (w : Place) (t : Ser) (x : ℕ → Ser) :=
  ∀ i ∈ allowed, t^wt i * x i ∈ w.reg

theorem mono_reg (hn : t ≠ 0) (h : Bounds w t x) {m : ℕ}
    (hs : ∀ i, digit m i ≠ 0 → i ∈ allowed) :
    t^(degree m 52) * mono x m ∈ w.reg := by
  have he (n : ℕ) :
      t^(degree m n) * (∏ i ∈ Finset.range n, x i ^ digit m i) ∈ w.reg := by
    induction n with
    | zero =>
      rw [show degree m 0 = 0 from rfl,Finset.range_zero,Finset.prod_empty,zpow_zero,mul_one]
      exact w.reg.one_mem
    | succ n ih =>
      rw [show degree m (n+1) = degree m n + (digit m n : ℤ)*wt n from rfl,
        Finset.prod_range_succ]
      by_cases hz : digit m n = 0
      · simpa only [hz,pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero] using! ih
      rw [mul_comm (digit m n : ℤ),zpow_add₀ hn,zpow_mul,zpow_natCast,
        mul_mul_mul_comm,← mul_pow]
      exact w.reg.mul_mem ih (w.reg.pow_mem (h n (hs n hz)) _)
  have hl (n : ℕ) (hn : 52 ≤ n) : degree m n = degree m 52 := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [show degree m (n+1) = degree m n + (digit m n : ℤ)*wt n from rfl,
        show wt n = 0 by unfold wt; split_ifs <;> omega,mul_zero,add_zero,ih]
  rw [mono_eq_prod x (le_max_right 52 m),← hl _ (le_max_left 52 m)]
  exact he _

theorem lower_eval (hn : t ≠ 0) (ht : w.small t) (h : Bounds w t x) {l : CPoly}
    (hd : l.all (fun e => decide (degree e.2 52 < b)) = true)
    (hs : ∀ e ∈ l, ∀ i, digit e.2 i ≠ 0 → i ∈ allowed) :
    w.small (t^b * eval x l) := by
  induction l with
  | nil => rw [eval_nil,mul_zero]; exact Or.inl rfl
  | cons e l ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hd
    rw [eval_cons,mul_add,mul_left_comm,mul_comm (e.1:Ser)]
    apply Place.small.add _ (ih hd.2 fun f hf => hs f (List.mem_cons_of_mem _ hf))
    have hr := mono_reg hn h (hs e List.mem_cons_self)
    have hz := near_pow (Near.zero.mpr ht) (b - degree e.2 52).toNat
    rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),zero_pow (by omega)] at hz
    have hh := (Near.zero.mp hz).mul hr
    rw [← mul_assoc,← zpow_add₀ hn,sub_add_cancel] at hh
    exact hh.mul (intCast_mem _ _)

theorem bounded (hn : t ≠ 0) (ht : w.small t) (h : Bounds w t x) {q : Packed}
    (he : Gives x q a) (hc : check b p q = true) : w.small (t^b*a) := by
  simp only [check,Bool.and_eq_true] at hc
  rw [← he hc.1.1.2]
  apply lower_eval hn ht h hc.2
  intro e he i hi
  exact suppOk_spec hc.1.2 i (Nat.ne_of_gt (lt_of_lt_of_le
    (Nat.pos_of_ne_zero hi) (digit_le_orAll he i)))

end
end QS.ClockCurve.PhaseSlow
