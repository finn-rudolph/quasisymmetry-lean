module

public import QS.Proofs.PlaceZeroSignedSlowForms
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read each slow face directly from scaled input limits. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero.Slow

open scoped LaurentSeries WithZero
open Face Cert Rows

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y R q t s g : F} {h : Curve F k}
  {u : ℕ → ℂ} {v : Valuation F ℤᵐ⁰} {J : ℂ}
variable {L W : F} {X P Z a b : ℂ}
variable {z : ℕ → F} {i j d r : ℤ} {f : Formula} {p₀ : CPoly}

structure Projected (z : ℕ → F) : Prop where
  q : eval z (raw rowQ) = 0
  c : eval z C = 0
  last : z 26 = 0 → z 35 = 0 → eval z H = 0

theorem edge_value (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (hc : edgeCheck d i j p₀ f = true)
    (l : Chart v k t wK (wS d) z (values u J X P Z a a b))
    (ht : v (k ^ (2 : ℤ) / t) < 1) (hp : eval z p₀ = 0) :
    f.val (values u J X P Z a a b) = 0 := by
  rw [edgeCheck, Bool.and_eq_true] at hc
  rw [← checked_ok hc.2 (values u J X P Z a a b) (by simp [values]) hn hj]
  exact l.interval ht hc.1 hp

theorem wedge_value (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (hc : wedgeCheck r d i j p₀ f = true)
    (l : Chart v k t wK (wS d) (shift g wW z) (values u J X P Z a a b))
    (ht : ord v t < 2 * ord v k)
    (ng : g ≠ 0) (hg : v g < 1) (hr : ord v g < r * ord v t)
    (hp : eval z p₀ = 0) :
    f.val (values u J X P Z a a b) = 0 := by
  rw [wedgeCheck, Bool.and_eq_true] at hc
  rw [← checked_ok hc.2 (values u J X P Z a a b) (by simp [values]) hn hj]
  exact l.region_zero ht ng hg (by simpa using hr) hc.1 hp

open Formula

theorem q_lead (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1) (hz : Z ≠ 0)
    (he : Qpos.val (values u J X P Z a a b) = 0) : X - 3*b = 0 := by
  have hn' := left_ne_zero_of_mul_eq_one hn
  norm_num [Qpos, Qpart, V₁, V, val, invK, jn, val_power, values, rise, sign_ne hj, hn'] at he
  apply (mul_eq_zero.mp (show (2 * (J * u 2) * Z) * (X - 3*b) = 0 from ?_)).resolve_left
    (by simp [sign_ne hj, hn', hz])
  linear_combination he

theorem c_lead (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (he : Cpos.val (values u J X P 1 a a b) = 0) : X = 0 := by
  norm_num [Cpos, Cpart, V, val, jn, val_power, values, rise,
    sign_ne hj, left_ne_zero_of_mul_eq_one hn] at he
  exact he

theorem c_upper (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1) (hz : Z ≠ 0)
    (he : Cbig.val (values u J X P Z a a b) = 0) :
    X * (92 * X ^ 2 + 93 * (2 * (J * u 2) * Z)) = 0 := by
  norm_num [Cbig, Cpos, Cpart, V, val, jn, val_power, values, rise] at he
  apply (mul_eq_zero.mp (show (24^6/6 * J * (2 * (J * u 2) * Z)) *
    (X * (92 * X ^ 2 + 93 * (2 * (J * u 2) * Z))) = 0 from ?_)).resolve_left
    (by norm_num [sign_ne hj, left_ne_zero_of_mul_eq_one hn, hz])
  linear_combination he

theorem regular_lead (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (he : Qreg.val (values u J 1 P Z 1 1 0) = 0)
    (hf : Creg.val (values u J 1 P Z 1 1 0) = 0) :
    Z = 0 ∧ u 35 ^ 2 - 3 * J * u 26 = 0 := by
  have nn := left_ne_zero_of_mul_eq_one hn
  have nj := sign_ne hj
  have hq := (mul_eq_zero.mp he).resolve_left (by
    norm_num [val, values, jn, invK, val_power, nj, nn])
  have hc := (mul_eq_zero.mp hf).resolve_left (by
    norm_num [val, values, val_power, nj])
  norm_num [val, values, rise, jn, V, V₁, stepK, val_power] at hq hc
  constructor
  · apply (mul_eq_zero.mp (show J * u 2 * Z = 0 from ?_)).resolve_left (mul_ne_zero nj nn)
    linear_combination (hc - 4*hq) / 84
  · linear_combination (46*hq - hc) / 42

theorem last_false (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (he : Qsmall.val (values u J 1 P Z 1 1 (-1)) = 0)
    (hf : Csmall.val (values u J 1 P Z 1 1 (-1)) = 0)
    (hg : Hsmall.val (values u J 1 P Z 1 1 (-1)) = 0) : False := by
  have hc := (mul_eq_zero.mp hf).resolve_left (by norm_num [val, values, val_power])
  have hh := (mul_eq_zero.mp hg).resolve_left (by norm_num [val, values, val_power, invK])
  norm_num [val, values, rise, jn, V, V₁, stepA, val_power, invK, Qsmall, Qpos,
    Qpart] at he hc hh
  have nn := left_ne_zero_of_mul_eq_one hn
  have Hq : 8*(-2*Z) - 2*(2*u 27 - 4*u 25 - u 37) - 3 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nn)
    linear_combination he / 2 - 16*(u 2)^2*Z*hj
  have Hc : 184*(-2*Z) - 16*(2*u 27 - 4*u 25 - u 37) - 45 = 0 := by
    apply mul_left_cancel₀ nn
    linear_combination hc - 368*u 2*Z*hj
  have Hh : 572*(-2*Z) - 62*(2*u 27 - 4*u 25 - u 37) - 129 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (sign_ne hj) nn)
    linear_combination hh
  apply one_ne_zero (α := ℂ)
  linear_combination (10*(Hh - 31*Hq) - 27*(Hc - 8*Hq)) / 207

end QS.PressurePlace.SignedZero.Slow
