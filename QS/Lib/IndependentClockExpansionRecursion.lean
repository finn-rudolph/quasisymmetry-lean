module

public import QS.Lib.IndependentClockExpansionMotion
import Mathlib.Tactic.Ring

/-! A triangular nonlinear differential equation. Write the unknown
positive-order displacement as X·v, where X is the series variable.
The right hand side through degree n+1 uses v only below n. -/

public section

namespace QS.ClockExclusion.Expansion

open PowerSeries

variable {M : Type} [Field M] [CharZero M]

theorem diagonal (e b : ℕ) (hb : 0 < b) (A B : PowerSeries M) (i : ℕ) (w : Logs M) :
    ∃ c : Logs M, delta b c + Polynomial.C (HahnSeries.ofPowerSeries ℤ M A) *
        (number ((i:M)/e) * c) - Polynomial.C (HahnSeries.ofPowerSeries ℤ M B) * c = w := by
  obtain ⟨c,hc⟩ := solve b hb (A*C ((i:M)/e)-B) w
  rw [map_sub,map_mul,HahnSeries.ofPowerSeries_C,map_sub,map_mul] at hc
  refine ⟨c,?_⟩
  unfold number
  rw [← hc]
  ring

theorem recursion (e b : ℕ) (hb : 0 < b) (A B : PowerSeries M)
    (F : World M → World M)
    (h₀ : ∀ v, constantCoeff (F v) = 0)
    (h : ∀ n : ℕ, ∀ v w, X^n ∣ v-w → X^(n+2) ∣ F v-F w) :
    ∃ v, motion e b (embed (HahnSeries.ofPowerSeries ℤ M A)) (X*v) -
      embed (HahnSeries.ofPowerSeries ℤ M B) * (X*v) = F v := by
  classical
  choose solveRow hs using diagonal e b hb A B
  let step (n : ℕ) (p : ∀ k, k < n → Logs M) :=
    solveRow (n+1) (coeff (n+1) (F (PowerSeries.mk (fun k => if h : k < n then p k h else 0))))
  let x (n : ℕ) : Logs M := Nat.strongRecOn n step
  let v := PowerSeries.mk x
  refine ⟨v,?_⟩
  apply PowerSeries.ext
  intro i
  rw [map_sub,motion,map_add,read_psD,embed,embed,coeff_C_mul,coeff_C_mul,weight_read]
  cases i with
  | zero =>
    rw [coeff_zero_X_mul,(delta_rule (M:=M) b).zero,mul_zero,mul_zero,mul_zero,add_zero,
      sub_zero,coeff_zero_eq_constantCoeff_apply,h₀]
  | succ n =>
    let w := PowerSeries.mk (fun k => if k < n then x k else 0)
    have hx : x n = solveRow (n+1) (coeff (n+1) (F w)) := Nat.strongRecOn_eq step n
    have hh : X^n ∣ v-w := by
      rw [X_pow_dvd_iff]
      intro k hk
      simp only [v,w,map_sub,coeff_mk,ite_eq_left hk,sub_self]
    have he := X_pow_dvd_iff.mp (h n v w hh) _ (show n+1 < n+2 by omega)
    rw [map_sub,sub_eq_zero] at he
    rw [← pow_one (X : World M),coeff_X_pow_mul,he]
    rw [show coeff n v = x n from coeff_mk n x,hx]
    exact hs _ _

end QS.ClockExclusion.Expansion
