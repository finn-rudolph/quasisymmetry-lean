module

public import QS.Lib.ParticularPlaceN
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The low-degree remainder is negligible in the finite tests,
including after the signed substitution. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {u : ℕ → ℂ} {K T : ℂ}

open Face Cert Rows

theorem Face.Chart.weaker {t s : F} {w u : ℕ → ℤ} {z : ℕ → F} {a : ℕ → ℂ}
    {A B : ℤ} {P : CPoly} (l : Chart v t s w u z a) (hg : good w u A B P = true) :
    v (t ^ (A + 1) * (s ^ B * eval z P)) < 1 := by
  rw [add_comm A, zpow_add₀ l.nt, zpow_one, mul_assoc]
  rw [mul_comm t]
  exact mul_small ((l.top_limit hg).reg l.place) l.st

theorem Face.NIdentity.small (hn : NIdentity h u x p Y) (l : Scale h v x⁻¹) (hx : 1 < v x)
    (hk : HasLimit v k K) (hk' : K ≠ 0)
    (hp : HasLimit v (x⁻¹ * p) 1) (hy : HasLimit v (x⁻¹ * Y) T)
    (hd : HasLimit v (x⁻¹ * (h.diff x / x)) 1) :
    v (x⁻¹ ^ (5 : ℤ) * eval (jet h x p Y u) nHigh) < 1 := by
  have hv (c : ℕ → ℂ) := l.finite_chart (c := c) (y := 1) (T := T) (b := 1) hx hk hk' hp
    (by rw [zpow_one]; exact hy) hd (by rw [zpow_one]; exact h.log_inv (pole_ne hx) hd)
  obtain ⟨e, R, he, _, hz⟩ := hn
  rw [split_n] at hz
  have h1 := (hv e).weaker he
  have h2 := (hv u).weaker n_low
  rw [zpow_zero, one_mul, ← hz, mul_add] at h1
  rw [zpow_zero, one_mul] at h2
  have he := v.map_sub_lt h1 h2
  rwa [add_sub_cancel_right] at he

end QS.PressurePlace
