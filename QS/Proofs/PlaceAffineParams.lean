module

public import QS.Proofs.PlaceAffineRows
public import QS.Proofs.PlaceAffineClean
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Common profile coordinates. Write ℓ = n for b = 2 and ℓ = n/e for b ≠ 2. The latter absorbs
the sign ε. The first fifteen slots are i, t, U, S, ℓ, y, 1/y, n, 1/n, E, B, c₃₀, c₁₂, H, F₄.
Only the second model needs U, S, 1/y. The original slot j survives at j + 15. -/

@[expose] public section

namespace QS.PressurePlace.Affine

open Cert Formula Rows Face

noncomputable section

def params (w : ℕ → ℂ) (t₀ y ℓ U S : ℂ) : ℕ → ℂ
  | 0 => w 35 / ℓ
  | 1 => t₀ / ℓ
  | 2 => U
  | 3 => S
  | 4 => ℓ
  | 5 => y
  | 6 => y⁻¹
  | 7 => w 2
  | 8 => w 3
  | 9 => w 27 - w 25
  | 10 => w 25
  | 11 => w 28
  | 12 => w 30
  | 13 => w 32 / w 2
  | 14 => w 36 / ℓ
  | j + 15 => w j

def ell2 := mul (x 4) (x 4)
def ell3 := mul (x 4) ell2
def bU := add (c 4) (mul (c (-2)) (x 1))

/-- The extra coordinates in L2, in order c, e, be, bn. -/
def shape (lin : Bool) (f : Formula) := if lin then Poly.ofF f else Poly.raw []

def changeVars (lin : Bool) : ℕ → Poly
  | 2 => Poly.var 7
  | 3 => Poly.var 8
  | 5 => Poly.ofF (mul (x 4) (x 1))
  | 6 => Poly.var 5
  | 7 => shape lin ell2
  | 8 => shape lin (mul (mul (x 2) ell2) (x 6))
  | 9 => shape lin (mul (mul bU ell2) (x 6))
  | 10 => shape lin (mul (mul bU ell3) (x 6))
  | 25 => Poly.var 10
  | 26 => Poly.raw []
  | 27 => Poly.ofF (add (x 10) (x 9))
  | 28 => Poly.var 11
  | 30 => Poly.var 12
  | 32 => Poly.ofF (mul (x 7) (x 13))
  | 35 => Poly.ofF (mul (x 4) (x 0))
  | 36 => Poly.ofF (mul (x 4) (x 14))
  | 37 => Poly.ofF (add (add (c (-6)) (mul (c (-2)) (x 10)))
      (add (mul (c 2) (x 9)) (mul (c (-80)) (x 5))))
  | i => Poly.var (i + 15)

def model (lin : Bool) := if lin then linear else double

def scaled (lin : Bool) (r : CPoly) (d : ℤ) :=
  ((rowAt (model lin) r d).subst 39 (changeVars lin)).insert 8 (Poly.var 7) (Poly.num 1)

structure Scaled (lin : Bool) (u : ℕ → ℂ) : Prop where
  q : ∀ d, (scaled lin rowQ d).Represents u 0
  c : ∀ d, (scaled lin rowC d).Represents u 0
  mrow : ∀ d, (scaled lin rowM d).Represents u 0

def shapeValue (lin : Bool) (a : ℂ) : ℂ := if lin then a else 0

structure ScaleFit (lin : Bool) (w : ℕ → ℂ) (t₀ y ℓ U c₀ e f g : ℂ) : Prop where
  unit : ℓ ≠ 0
  inv : w 2 * w 3 = 1
  dcoef : 2 - 4 * w 25 + 2 * w 27 - w 37 = 8 + 80 * y
  c : shapeValue lin (ℓ * ℓ) = c₀
  e₁ : shapeValue lin (U * (ℓ * ℓ) * y⁻¹) = e
  be : shapeValue lin ((4 - 2 * (t₀ / ℓ)) * (ℓ * ℓ) * y⁻¹) = f
  bn : shapeValue lin ((4 - 2 * (t₀ / ℓ)) * (ℓ * (ℓ * ℓ)) * y⁻¹) = g

variable {lin : Bool} {w : ℕ → ℂ} {t₀ y ℓ U S c₀ e f g : ℂ}

private theorem ofF_eq {u : ℕ → ℂ} {f : Formula} {a : ℂ} (h : f.val u = a) :
    (Poly.ofF f).Represents u a := h ▸ Poly.ofF_rep _ _

private theorem shape_eq {u : ℕ → ℂ} {f : Formula} {a : ℂ}
    (h : shapeValue lin (f.val u) = a) : (shape lin f).Represents u a := by
  cases lin
  · rw [← h]; intro _; rfl
  · exact ofF_eq h

theorem ScaleFit.coordinates (s : ScaleFit lin w t₀ y ℓ U c₀ e f g) (hb : w 26 = 0)
    (S : ℂ) (i : ℕ) :
    (changeVars lin i).Represents (params w t₀ y ℓ U S) (extra w t₀ y c₀ e f g i) := by
  have hn := s.unit
  match i with
  | 2 | 3 | 6 | 25 | 28 | 30 => exact Poly.var_rep _ _
  | 5 => exact ofF_eq (mul_div_cancel₀ _ hn)
  | 7 => exact shape_eq s.c
  | 8 => exact shape_eq s.e₁
  | 9 =>
    apply shape_eq
    simpa [val, bU, ell2, params, extra, sub_eq_add_neg] using s.be
  | 10 =>
    apply shape_eq
    simpa [val, bU, ell2, ell3, params, extra, sub_eq_add_neg] using s.bn
  | 26 => simp [extra, hb]; intro _; rfl
  | 27 => apply ofF_eq; simp [val, params, extra]
  | 32 => exact ofF_eq (mul_div_cancel₀ _ (left_ne_zero_of_mul_eq_one s.inv))
  | 35 | 36 => exact ofF_eq (mul_div_cancel₀ _ hn)
  | 37 =>
    apply ofF_eq
    norm_num [val, params, extra]
    linear_combination s.dcoef
  | 0 | 1 | 4 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23
  | 24 | 29 | 31 | 33 | 34 | _ + 38 => exact Poly.var_rep _ _

theorem ScaleFit.scaled (s : ScaleFit lin w t₀ y ℓ U c₀ e f g)
    (h : Vanishes (model lin) (extra w t₀ y c₀ e f g)) (S : ℂ) :
    Scaled lin (params w t₀ y ℓ U S) := by
  have hb : w 26 = 0 := h.b11 (left_ne_zero_of_mul_eq_one s.inv)
    (by cases lin; exact double_odd; exact linear_odd)
  have he {p : Poly} (hp : p.Represents (extra w t₀ y c₀ e f g) 0) :=
    (hp.subst 39 (s.coordinates hb S)).insert 8 (Poly.var_rep _ 7) (Poly.num_rep _ 1)
      (by rw [Int.cast_one]; exact s.inv)
  exact ⟨fun d => he (h.q d), fun d => he (h.c d), fun d => he (h.mrow d)⟩

end

end QS.PressurePlace.Affine
