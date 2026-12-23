module

public import QS.Lib.ParticularPlaceReduce
import Mathlib.Tactic.Ring

/-! Full jet model up to order six. The signed indicial tests at a
curvature zero have m=b-1, normalized second amplitude Z and loss d. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Cert Formula

def jetF (a b p : Formula) : ℕ → Formula
  | 0 => p
  | j + 1 => mul (add (mul (c j) a) b) (jetF a b p j)

theorem jetF_val (u : ℕ → ℂ) (a b p : Formula) (j : ℕ) :
    (jetF a b p j).val u = rise (a.val u) (b.val u) (p.val u) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [jetF, val, ih, rise]

def nominal (X P T a b : Formula) : ℕ → Formula
  | 4 => X
  | 5 => P
  | 6 => jetF a a P 1
  | 7 => jetF a a P 2
  | 8 => jetF a a P 3
  | 9 => jetF a a P 4
  | 10 => jetF a a P 5
  | 11 => jetF a a P 6
  | 12 => T
  | 13 => jetF a b T 1
  | 14 => jetF a b T 2
  | 15 => jetF a b T 3
  | 16 => jetF a b T 4
  | 17 => jetF a b T 5
  | 18 => jetF a b T 6
  | i => x i

noncomputable def args (u : ℕ → ℂ) (K J m d Z : ℂ) : ℕ → ℂ
  | 0 => K
  | 1 => K⁻¹
  | 4 => m
  | 5 => d
  | 12 => Z
  | 19 => J
  | 20 | 21 | 22 | 23 | 24 => 0
  | i => u i

theorem nom_val {X P T a b : Formula} {u : ℕ → ℂ} {K J m d Z x p t μ ν : ℂ}
    (hx : X.val (args u K J m d Z) = x)
    (hp : P.val (args u K J m d Z) = p)
    (ht : T.val (args u K J m d Z) = t)
    (ha : a.val (args u K J m d Z) = μ)
    (hb : b.val (args u K J m d Z) = ν) :
    (fun i => (nominal X P T a b i).val (args u K J m d Z)) =
      putSign J (amplitudes u K x p t μ ν) := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 19 | 20 | 21 | 22 | 23 | 24 | _ + 25 => rfl
  | 4 => exact hx
  | 5 => exact hp
  | 12 => exact ht
  | 6 | 7 | 8 | 9 | 10 | 11 | 13 | 14 | 15 | 16 | 17 | 18 =>
    simp only [nominal, jetF_val, ha, hb, hp, ht]
    rfl

def unitK (f : ℕ → Formula) (i : ℕ) := if i < 2 then c 1 else f i

theorem unitK_val {u : ℕ → ℂ} {J m d Z : ℂ} {X P T a b : Formula} :
    let y := args u 1 J m d Z
    (fun i => (unitK (nominal X P T a b) i).val y) = fun i => (nominal X P T a b i).val y := by
  intro y
  funext i
  match i with
  | 0 | 1 => simp [unitK, y, val, nominal, args]
  | _ + 2 => simp [unitK]

def atZero (e : ℤ) :=
  let m := x 4
  let n := mul (x 19) (x 2)
  let L := mul (c e) m
  let b := add m (c 1)
  let a := mul (c (-2)) (mul L n)
  let B := mul (add (x 5) (c (-2))) (mul L n)
  unitK (nominal (mul (add b (mul (c (-1)) L)) n) (mul b n) (mul (x 12) n) a B)

noncomputable def atData (e : ℤ) (u : ℕ → ℂ) (J m d Z : ℂ) :=
  let n := J * u 2
  let L := e * m
  putSign J (amplitudes u 1 ((m + 1 - L) * n) ((m + 1) * n) (Z * n)
    (-2 * (L * n)) ((d - 2) * (L * n)))

theorem atZero_ok {u : ℕ → ℂ} {J : ℂ} {e : ℤ} {p : CPoly} {f : Formula}
    (h : checked (atZero e) p f = true) (hc : u 2 * u 3 = 1)
    (hj : J ^ 2 = -1) (m d Z : ℂ) :
    eval (atData e u J m d Z) p = f.val (args u 1 J m d Z) := by
  rw [← checked_ok h (args u 1 J m d Z) (by simp [args]) hc hj]
  unfold atData atZero
  dsimp only
  rw [unitK_val]
  apply congrArg (fun z => eval z p)
  symm
  apply nom_val <;> norm_num [val, args, sub_eq_add_neg]

end QS.PressurePlace.Face
