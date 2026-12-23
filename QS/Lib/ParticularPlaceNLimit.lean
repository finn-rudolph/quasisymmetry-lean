module

public import QS.Lib.ParticularPlaceNError
public import QS.Lib.ParticularPlaceNFixed
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {u : ℕ → ℂ} {V T : ℂ}

open Face Cert Rows Formula

theorem Face.Chart.tail {t s : F} {κ d y : ℤ} {K X P A a b : ℂ}
    (l : Chart v t s (weight κ d y) flat (jet h x p Y u) (amplitudes u K X P A a b)) (e : ℕ → ℂ) :
    Chart v t s (weight κ d y) flat (jet h x p Y e) (amplitudes e K X P A a b) := by
  refine ⟨l.place, l.nt, l.ns, l.st, l.ss, fun i => ?_⟩
  match i with
  | 0 => exact l.limits 0
  | 1 => exact l.limits 1
  | 4 => exact l.limits 4
  | 5 => exact l.limits 5
  | 6 => exact l.limits 6
  | 7 => exact l.limits 7
  | 8 => exact l.limits 8
  | 9 => exact l.limits 9
  | 10 => exact l.limits 10
  | 11 => exact l.limits 11
  | 12 => exact l.limits 12
  | 13 => exact l.limits 13
  | 14 => exact l.limits 14
  | 15 => exact l.limits 15
  | 16 => exact l.limits 16
  | 17 => exact l.limits 17
  | 18 => exact l.limits 18
  | 2 | 3 | 19 | 20 | 21 | 22 | 23 | 24 =>
    simp [cap, weight, flat, jet, amplitudes, HasLimit]
  | i + 25 =>
    have hi : ¬i + 25 < 19 := by omega
    simp only [cap, hi, ↓reduceIte, zpow_zero, one_mul]
    exact limit_const v (e (i + 25))

theorem Face.good_left {w u : ℕ → ℤ} {A B : ℤ} {P : CPoly} (hg : good w u A B P = true) :
    good w flat A 0 P = true := by
  have he (i n : ℕ) : degN flat i n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [degN, ih]; simp [flat]
  simp only [good, List.all_eq_true, decide_eq_true_eq] at hg ⊢
  exact fun i hi => ⟨(hg i hi).1, (he i.2 19).le⟩

theorem Face.Chart.vanish_lower {t s : F} {w q : ℕ → ℤ}
    {z z' : ℕ → F} {a a' : ℕ → ℂ} {A B : ℤ} {P R : CPoly}
    (l : Chart v t s w q z a) (l' : Chart v t s w q z' a')
    (hP : good w q (A + 1) B P = true) (hR : good w q A B R = true)
    (hz : eval z P = eval z' R) : eval a (top w q (A + 1) B P) = 0 := by
  have he := l.top_limit hP
  rw [hz] at he
  exact he.unique (limit_zero.mpr (l'.weaker hR)) l.place

theorem Face.NIdentity.fixed (hn : NIdentity h u x p Y)
    (l : Chart v k⁻¹ k⁻¹ fixedW flat (jet h x p Y u)
      (amplitudes u 1 (J * u 2) (J * u 2 * V) T 0 0)) :
    eval (amplitudes u 1 (J * u 2) (J * u 2 * V) T 0 0)
      (top fixedW flat 4 0 rowN) = 0 := by
  obtain ⟨e, R, _, hg, hz⟩ := hn
  exact l.vanish_lower (A := 3) (l.tail e) n_fixed (good_left hg) hz

theorem mix_val (hu : u 27 = u 25 + (V - 1 / 2) + J * u 26) :
    (fun i => (fixedMix i).val (boundArgs u J V T (V - 1 / 2))) =
      amplitudes u 1 (J * u 2) (J * u 2 * V) T 0 0 := by
  funext i
  match i with
  | 0 | 1 => norm_num [fixedMix, boundModel, val, amplitudes]
  | 2 | 3 | 4 | 5 | 12 | 25 | 26 | _ + 28 => rfl
  | 6 | 7 | 8 | 9 | 10 | 11 | 13 | 14 | 15 | 16 | 17 | 18
  | 19 | 20 | 21 | 22 | 23 | 24 =>
    norm_num [fixedMix, boundModel, zeroF, val, amplitudes, rise]
  | 27 => exact hu.symm

theorem n_speed (hj : J ^ 2 = -1) (hn : u 2 * u 3 = 1)
    (hu : u 27 = u 25 + (V - 1 / 2) + J * u 26)
    (hN : eval (amplitudes u 1 (J * u 2) (J * u 2 * V) T 0 0) (top fixedW flat 4 0 rowN) = 0)
    (hM : eval (amplitudes u 1 (J * u 2) (J * u 2 * V) T 0 0) (top fixedW flat 2 0 rowM) = 0) :
    V ^ 2 * (2 * V - 1) = 0 := by
  have he := checked_ok n_fixed_check (boundArgs u J V T (V - 1 / 2)) (by simp [boundArgs]) hn hj
  rw [mix_val hu, nMix, eval_append, hN, eval_mulP _ _ _ n_carry, hM, mul_zero, add_zero] at he
  have h0 : (atEV 2 (-2) 1).val (boundArgs u J V T (V - 1 / 2)) = 0 := by
    norm_num [atEV, val, boundArgs]; ring
  simp only [nAnswer, Formula.val, h0, zero_mul, add_zero] at he
  norm_num only [boundArgs, power, val] at he
  have hj' := sign_ne hj
  have hn' := left_ne_zero_of_mul_eq_one hn
  apply mul_left_cancel₀ (show (96 : ℂ) * J * u 2 ^ 3 ≠ 0 by exact mul_ne_zero (mul_ne_zero (by norm_num) hj') (pow_ne_zero _ hn'))
  linear_combination he

end QS.PressurePlace
