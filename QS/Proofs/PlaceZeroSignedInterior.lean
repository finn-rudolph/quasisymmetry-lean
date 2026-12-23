module

public import QS.Proofs.PlaceZeroSignedTests
public import QS.Proofs.PlaceZeroSignedEliminate
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! In the open interval 2 ≤ b < 4 we allow the two signed components to
have independent orders. For e = -1 the first exponent equals b. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero

open scoped LaurentSeries WithZero
open Face Cert Rows

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y R q t s g : F} {h : Curve F k}
  {u : ℕ → ℂ} {v : Valuation F ℤᵐ⁰} {J : ℂ}

open Formula

variable {e : ℤ} {T : ℂ} {a b : ℚ}

theorem open_test {P : CPoly} {D : ℤ} {f : Formula}
    (hc : checkOpen P e D f = true)
    (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (hc' : Chart v k R⁻¹ (baseW 4) (rateW (idx e)) (shift g smallW (inputs h u J t R q))
      (atEdge u J (e * (J * u 2)) T a b 1))
    (hs : ord v R⁻¹ < 2 * ord v k) (ng : g ≠ 0)
    (hg : v g < 1) (hd : ord v g < 4 * ord v k)
    (he : eval (inputs h u J t R q) (poly e P) = 0) :
    f.val (args u 1 J a b T) = 0 := by
  rw [checkOpen, Bool.and_eq_true] at hc
  rw [← inside_ok hc.2 hn hj]
  exact hc'.region_zero hs ng hg (by simpa using hd) hc.1 he

theorem inside_test
    (hn : u 2 ≠ 0) (hab : a < b)
    (hα : (if e = 1 then -a else b) ≠ 0)
    (hq : (insideQ e).val (args u 1 J a b T) = 0)
    (hc : (insideC e).val (args u 1 J a b T) = 0) : False := by
  have hq' := (mul_eq_zero.mp hq).resolve_left (by norm_num [val, args, val_power, hn])
  have hc' := (mul_eq_zero.mp hc).resolve_left (by norm_num [val, args, val_power, hn])
  norm_num only [val, args, val_power, diffBA, firstExp] at hq' hc'
  apply inside_false (sub_pos.mpr hab) hα
  · split_ifs at * <;> norm_num [val, args] at hq' ⊢ <;> linear_combination hq'
  · split_ifs at * <;> norm_num [val, args] at hc' ⊢ <;> linear_combination hc'

theorem order_four
    (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (c : Edge h v R q (e * (J * u 2)) a)
    (ht : HasLimit v (R⁻¹ ^ idx e * t) T)
    (cq : checkOpen rowQ e 0 (insideQ e) = true)
    (cc : checkOpen rowC32 e 2 (insideC e) = true)
    (hq : eval (inputs h u J t R q) (poly e rowQ) = 0)
    (hc : eval (inputs h u J t R q) (poly e rowC32) = 0) : v q ≤ v (k ^ 4) := by
  by_contra! hh
  obtain ⟨b,g,hb,_,ng,hg,hd,chart⟩ := c.interior u J ht hh
  apply inside_test (left_ne_zero_of_mul_eq_one hn) (c.bounds.2.trans_le hb) _
    (open_test cq hn hj chart c.sub ng hg hd hq)
    (open_test cc hn hj chart c.sub ng hg hd hc)
  split <;> linarith [c.bounds.1]

theorem first_test (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (c : Edge h v R q ((-1 : ℤ) * (J * u 2) : ℂ) a)
    (ht : HasLimit v (R⁻¹ ^ (1 : ℤ) * t) T)
    (hq : eval (inputs h u J t R q) (moved (-1) rowQ) = 0)
    (hc : eval (inputs h u J t R q) (moved (-1) rowC32) = 0) :
    u 35 ^ 2 - 3 * J * u 26 = 0 := by
  obtain ⟨Z,_,chart⟩ := c.boundary u J 2 ht c.high
  have eq := first_q
  have ec := first_c
  rw [checkTwo, Bool.and_eq_true] at eq ec
  have hq' := boundary_ok eq.2 hn hj a T Z
  have hc' := boundary_ok ec.2 hn hj a T Z
  norm_num at chart hq' hc'
  have E := chart.interval c.interval eq.1 hq
  have H := chart.interval c.interval ec.1 hc
  rw [hq'] at E
  rw [hc'] at H
  have nn := left_ne_zero_of_mul_eq_one hn
  have E' := (mul_eq_zero.mp E).resolve_left (by norm_num [val, args, nn])
  have H' := (mul_eq_zero.mp H).resolve_left (by norm_num [val, args, val_power, nn])
  norm_num [val, args, stepK, deg4, cub, quad, lin, val_power] at E' H'
  apply (mul_eq_zero.mp (show J * (u 35 ^ 2 - 3 * J * u 26) = 0 from ?_)).resolve_left (sign_ne hj)
  apply two_zero c.bounds.1 c.bounds.2 _ (u 2 * Z)
  · linear_combination E'
  · linear_combination H'

end QS.PressurePlace.SignedZero
