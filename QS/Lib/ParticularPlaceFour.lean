module

public import QS.Lib.ParticularPlaceSecondTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two equations at the first boundary d=4. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula Cert

def atIndex (D : ℤ) (f : ℕ → Formula) (i : ℕ) : Formula :=
  match i with
  | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => f i
  | 13 | 14 | 15 | 16 | 17 | 18 =>
    let n := mul (x 19) (x 2)
    let L := mul (c (-1)) (x 4)
    jetF (mul (c (-2)) (mul L n)) (mul (add (c D) (c (-2))) (mul L n))
      (mul (x 12) n) (i - 12)
  | i => f i

theorem index_eq (D : ℤ) (u : ℕ → ℂ) (J m Z : ℂ) :
    let y := args u 1 J m D Z
    (fun i => (atIndex D (atZero (-1)) i).val y) = fun i => (atZero (-1) i).val y := by
  intro y
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 19 => rfl
  | 13 | 14 | 15 | 16 | 17 | 18 => rfl

theorem index_ok {u : ℕ → ℂ} {J : ℂ} {D : ℤ} {p : CPoly} {f : Formula}
    (h : checked (atIndex D (atZero (-1))) p f = true) (hc : u 2 * u 3 = 1)
    (hj : J ^ 2 = -1) (m Z : ℂ) :
    eval (atData (-1) u J m D Z) p = f.val (args u 1 J m D Z) := by
  rw [← checked_ok h (args u 1 J m D Z) (by simp [args]) hc hj, index_eq]
  unfold atData atZero
  dsimp only
  rw [unitK_val]
  apply congrArg (fun z => eval z p)
  symm
  apply nom_val <;> norm_num [val, args, sub_eq_add_neg]

def stepK := add (power (x 35) 2) (mul (c (-3)) (mul (x 19) (x 26)))

def stepZ := mul (power (x 2) 2) (x 12)

def baseFactor (a : ℤ) (j : ℕ) (f : Formula) :=
  mul (mul (mul (c a) (power (x 4) j)) (mul (power (x 2) (j + 1)) (add (x 4) (c 1)))) f

def fourQ := baseFactor (-8) 1
  (add stepK (mul (add (mul (c 2) (x 4)) (c (-2))) stepZ))

def fourC :=
  let m := x 4
  let S := add (mul (c 3) m) (c 5)
  let T := add (mul (add (mul (c 6) m) (c (-164))) m) (c (-10))
  baseFactor 32 2 (add (mul S stepK) (mul T stepZ))

theorem q_four :
    checked (atIndex 4 (atZero (-1))) (top lossFour flat 4 0 (signPoly rowQ)) fourQ = true := by
  decide +kernel

theorem c_four :
    checked (atIndex 4 (atZero (-1))) (top lossFour flat 6 0 (signPoly rowC32)) fourC = true := by
  decide +kernel

end QS.PressurePlace.Face
