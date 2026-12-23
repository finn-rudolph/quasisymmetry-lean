module

public import QS.Proofs.PlaceAffineLaurent
public import QS.Lib.ParticularPlaceModel
public import QS.Lib.ParticularPlaceMotion
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Pull back a row by either affine parametrization. The only differential
inputs are k' = kL, Z' and constancy of the remaining entries. The jet
iteration is checked by the existing `Cert.checkDeriv` theorem. -/

@[expose] public section

namespace QS.PressurePlace.Affine

open Cert Rows Formula
open scoped LaurentSeries WithZero

noncomputable section

structure Model where
  tilt : Formula
  speed : Formula
  spin : Formula
  logK : Formula
  rateZ : Formula
  squareZ : Formula

namespace Model

def dk (m : Model) := mul (x 0) m.logK
def di (m : Model) := mul (mul (c (-1)) (x 1)) m.logK
def rates (m : Model) : List (ℕ × CPoly) :=
  [(0, m.dk.poly), (1, m.di.poly), (4, m.rateZ.poly)]

def next (m : Model) (p : Poly) : Poly :=
  let q := derivD 0 0 m.rates p.tab
  ⟨q, p.ok && checkDeriv 0 0 m.rates p.tab q⟩

def iter (m : Model) (p : Formula) (n : ℕ) := m.next^[n] (Poly.ofF p)

def jets (m : Model) : ℕ → Poly
  | 4 => Poly.ofF m.tilt
  | 5 => m.iter m.speed 0
  | 6 => m.iter m.speed 1
  | 7 => m.iter m.speed 2
  | 8 => m.iter m.speed 3
  | 9 => m.iter m.speed 4
  | 10 => m.iter m.speed 5
  | 11 => m.iter m.speed 6
  | 12 => m.iter m.spin 0
  | 13 => m.iter m.spin 1
  | 14 => m.iter m.spin 2
  | 15 => m.iter m.spin 3
  | 16 => m.iter m.spin 4
  | 17 => m.iter m.spin 5
  | 18 => m.iter m.spin 6
  | 19 | 20 | 21 | 22 | 23 | 24 => Poly.raw []
  | i => Poly.var i

def pull (m : Model) (row : CPoly) :=
  ((Poly.raw row).subst 39 m.jets).replace 4 2 8 (Poly.num 1) (Poly.ofF m.squareZ)

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k Z X P T : F} {h : Curve F k}
  {m : Model} {u w : ℕ → ℂ} {v : Valuation F ℤᵐ⁰}

def deriv (h : Curve F k) : Derivation ℤ F F :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    (⟨⟨h.diff, h.diff_zero⟩, h.diff_add⟩ : F →+ F)) (fun a b => by
      change h.diff (a * b) = a * h.diff b + b * h.diff a
      rw [h.diff_mul]; ring)

structure Fits (m : Model) (h : Curve F k) (Z X P T : F) (u w : ℕ → ℂ) : Prop where
  tilt : m.tilt.val (point k Z u) = X
  speed : m.speed.val (point k Z u) = P
  spin : m.spin.val (point k Z u) = T
  logK : m.logK.val (point k Z u) = P - X
  rateZ : m.rateZ.val (point k Z u) = h.diff Z
  squareZ : m.squareZ.val (point k Z u) = Z ^ 2
  consts : ∀ i, i = 2 ∨ i = 3 ∨ 25 ≤ i → u i = w i
  safe : m.dk.safe && m.di.safe && m.rateZ.safe = true

variable {n : ℂ} (mo : Motion h n X P T) (fit : m.Fits h Z X P T u w)

include mo fit

theorem Fits.step {p : Poly} {a : F} (hp : p.Represents (point k Z u) a) :
    (m.next p).Represents (point k Z u) (h.diff a) := by
  intro hs
  obtain ⟨ho, hc⟩ := Bool.and_eq_true _ _ |>.mp hs
  have hh := fit.safe
  simp only [Bool.and_eq_true] at hh
  have he := checkDeriv_sound 0 0 m.rates p.tab _ hc (point k Z u) (deriv h) (by
    intro t ht
    simp only [rates, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    all_goals simp only [dropVar, digit_zero_left, ↓reduceIte, mono_zero, one_mul]
    · rw [Formula.eval_poly _ hh.1.1]
      change k * m.logK.val (point k Z u) = h.diff k
      rw [fit.logK, mo.speed]
    · rw [Formula.eval_poly _ hh.1.2]
      change ((-1 : ℤ) : F) * k⁻¹ * m.logK.val (point k Z u) = h.diff k⁻¹
      rw [fit.logK, Int.cast_neg, Int.cast_one]
      have hd := h.diff_mul k k⁻¹
      rw [mul_inv_cancel₀ mo.nk, mo.speed, show h.diff 1 = 0 by
        simpa using h.diff_const 1] at hd
      apply mul_left_cancel₀ mo.nk
      rw [eq_neg_of_add_eq_zero_right hd.symm]
      ring
    · rw [Formula.eval_poly _ hh.2]
      change m.rateZ.val (point k Z u) = h.diff Z
      rw [fit.rateZ]) (by
    intro j hj
    match j with
    | 0 | 1 | 4 => simp [rates] at hj
    | 2 | 3 | _ + 5 => exact h.diff_const _)
  rw [hp ho, mono_zero, one_mul, Nat.cast_zero, zero_mul, zero_mul, sub_zero] at he
  exact he

theorem Fits.iter (p : Formula) (j : ℕ) :
    (m.iter p j).Represents (point k Z u) (h.diff^[j] (p.val (point k Z u))) := by
  unfold Model.iter
  induction j with
  | zero => exact Poly.ofF_rep _ _
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact fit.step mo ih

theorem Fits.jets (i : ℕ) :
    (m.jets i).Represents (point k Z u) (jet h X P T w i) := by
  have hp (j : ℕ) := fit.iter mo m.speed j
  have hy (j : ℕ) := fit.iter mo m.spin j
  simp only [fit.speed] at hp
  simp only [fit.spin] at hy
  match i with
  | 0 | 1 => exact Poly.var_rep _ _
  | 2 => simpa only [Model.jets, jet, point, fit.consts 2 (by decide)] using Poly.var_rep (point k Z u) 2
  | 3 => simpa only [Model.jets, jet, point, fit.consts 3 (by decide)] using Poly.var_rep (point k Z u) 3
  | j + 25 =>
    simpa only [Model.jets, jet, point, fit.consts (j+25) (by omega)] using
      Poly.var_rep (point k Z u) (j+25)
  | 4 => rw [jet, ← fit.tilt]; exact Poly.ofF_rep _ _
  | 5 => exact hp 0
  | 6 => exact hp 1
  | 7 => exact hp 2
  | 8 => exact hp 3
  | 9 => exact hp 4
  | 10 => exact hp 5
  | 11 => exact hp 6
  | 12 => exact hy 0
  | 13 => exact hy 1
  | 14 => exact hy 2
  | 15 => exact hy 3
  | 16 => exact hy 4
  | 17 => exact hy 5
  | 18 => exact hy 6
  | 19 | 20 | 21 | 22 | 23 | 24 => intro _; rfl

theorem Fits.vanish (hv : IsPlace v) (hk : 1 < v k) (hz : v (Z / k) = 1)
    {row : CPoly} (he : eval (jet h X P T w) row = 0) (d : ℤ) :
    (coeff (m.pull row) d).Represents (fixed u) 0 := by
  have hr : (Poly.raw row).Represents (jet h X P T w) 0 := fun _ => he
  exact ((hr.subst 39 (fit.jets mo)).elim 4 2 8 (Poly.num_rep _ 1)
    (Poly.ofF_rep _ m.squareZ) (by simp [point, fit.squareZ])).coeff hv hk hz d

end Model

end

end QS.PressurePlace.Affine
