module

public import QS.Proofs.PlaceZeroSignedInterior
public import QS.Proofs.PlaceZeroSignedHighplus
public import QS.Proofs.PlaceZeroSignedHighminus
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two augmented minors at q = O(k⁴). The lower-sign minor leaves
one exceptional rational root. We retain all three leading values there. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero

open scoped LaurentSeries WithZero
open Face Cert Rows

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y R q t s g : F} {h : Curve F k}
  {u : ℕ → ℂ} {v : Valuation F ℤᵐ⁰} {J : ℂ}

open Formula

variable {e : ℤ} {T Z : ℂ} {a : ℚ}

noncomputable def strength (u : ℕ → ℂ) := 2 * u 27 - 4 * u 25 - u 37

theorem four_test {P : CPoly} {D : ℤ} {j : ℕ} {d w y z : Formula}
    (hc : checkFour P e D (edgeRow j d w y z) = true)
    (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (chart : Chart v k R⁻¹ (baseW 4) (rateW (idx e)) (inputs h u J t R q)
      (atEdge u J (e * (J * u 2)) T a 4 Z))
    (hs : v (k ^ (2 : ℤ) / R⁻¹) < 1)
    (he : eval (inputs h u J t R q) (poly e P) = 0) :
    let b := args u 1 J a T Z
    w.val b * (-2 * J * u 2 * Z) + y.val b * d.val b + z.val b = 0 := by
  rw [checkFour, Bool.and_eq_true] at hc
  have hb := boundary_ok hc.2 hn hj a T Z
  norm_num only [Int.cast_ofNat] at hb
  have H := chart.interval hs hc.1 he
  rw [hb] at H
  have H' := (mul_eq_zero.mp H).resolve_left (by
    norm_num [val, args, val_power, sign_ne hj, left_ne_zero_of_mul_eq_one hn])
  norm_num only [val, jn, args] at H'
  dsimp only
  linear_combination H'

theorem positive_end
    (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (c : Edge h v R q ((1 : ℤ) * (J * u 2) : ℂ) a)
    (ht : HasLimit v (R⁻¹ ^ idx 1 * t) T)
    (hq : eval (inputs h u J t R q) (poly 1 rowQ) = 0)
    (hc : eval (inputs h u J t R q) (poly 1 rowC32) = 0)
    (hh : eval (inputs h u J t R q) (poly 1 rowQ3) = 0) :
    False := by
  have ho := order_four hn hj c ht open_plus_q open_plus_c hq hc
  obtain ⟨Z, _, chart⟩ := c.boundary u J 4 ht ho
  simp only [Nat.cast_ofNat] at chart
  have E := four_test plus_q hn hj chart c.interval hq
  have F' := four_test plus_c hn hj chart c.interval hc
  have G := four_test plus_h hn hj chart c.interval hh
  norm_num [deg5, deg4, cub, quad, lin, val_power, val, args] at E F' G
  apply plus_impossible c.bounds.1 c.bounds.2 (-2 * J * u 2 * Z)
    (shiftedA.val (args u 1 J a T Z))
  · linear_combination E
  · linear_combination F'
  · linear_combination G

theorem negative_end
    (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (c : Edge h v R q ((-1 : ℤ) * (J * u 2) : ℂ) a)
    (ht : HasLimit v (R⁻¹ ^ idx (-1) * t) T) (hT : (a : ℂ)*T = 4)
    (hq : eval (inputs h u J t R q) (poly (-1) rowQ) = 0)
    (hc : eval (inputs h u J t R q) (poly (-1) rowC32) = 0)
    (hh : eval (inputs h u J t R q) (poly (-1) rowQ3) = 0) :
    a = 1 ∧ strength u = 0 ∧ HasLimit v ((k ^ 4)⁻¹ * q) (-J * u 3 / 168) := by
  have ho := order_four hn hj c ht open_minus_q open_minus_c hq hc
  obtain ⟨Z, hz, chart⟩ := c.boundary u J 4 ht ho
  simp only [Nat.cast_ofNat] at chart
  have E := four_test minus_q hn hj chart c.interval hq
  have F' := four_test minus_c hn hj chart c.interval hc
  have G := four_test minus_h hn hj chart c.interval hh
  norm_num [deg5, deg4, cub, quad, lin, val_power, val, args, stepA] at E F' G
  have h1 := minus_exception c.bounds.1 c.bounds.2 (-2 * J * u 2 * Z) (strength u) T hT
    (by unfold strength; linear_combination E)
    (by unfold strength; linear_combination F')
    (by unfold strength; linear_combination G)
  have hZ : Z = -J * u 3 / 168 := by
    apply mul_left_cancel₀ (mul_ne_zero (sign_ne hj) (left_ne_zero_of_mul_eq_one hn))
    linear_combination -h1.2.2 / 2 + (u 2 * u 3 * hj - hn) / 168
  exact ⟨h1.1, h1.2.1, hZ ▸ hz⟩

end QS.PressurePlace.SignedZero
