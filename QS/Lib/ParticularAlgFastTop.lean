module

public import QS.Lib.ParticularAlgSymbols
public import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Ring

/-! Linear terms of the two leading rows at the fast point. We
check the full weight-four and weight-five parts first, then
evaluate them at dual numbers, so products with two vanishing
factors automatically drop out. -/

@[expose] public section

namespace QS.ParticularAlg.Fast

open Cert RowLift Symbols Form TrivSqZeroExt

noncomputable section

def weight : ℕ → ℕ
  | 0 | 4 | 5 | 12 => 1
  | 6 | 13 => 2
  | 7 | 14 => 3
  | 8 | 15 => 4
  | _ => 0

def sum : List Form → Form
  | [] => num 0
  | [f] => f
  | f :: l => add f (sum l)

def radial : Form :=
  let K := (v 0).sq
  let x := v 4
  let p := v 5
  let t := v 12
  sum [
    mul (mul K x.sq) profile,
    scale (-6) (mul (mul K x) p),
    scale (-4) (mul (mul x p) (add p.sq t.sq)),
    scale 2 (mul K (v 6)),
    mul (add (scale (-4) x) (scale (-16) p)) (add (mul p (v 6)) (mul t (v 13))),
    scale 8 (sum [(v 6).sq, (v 13).sq, mul p (v 7), mul t (v 14)])]

def angular : Form :=
  let K := (v 0).sq
  let x := v 4
  let p := v 5
  let t := v 12
  let l := v 6
  let b := v 7
  let j := v 13
  let g := add p.sq t.sq
  sum [
    mul t (sum [
      scale 18 (mul (mul K x.sq) profile),
      scale (-132) (mul (mul K x) p),
      scale 48 (mul K p.sq),
      scale (-60) (mul x.sq g),
      scale (-48) (mul (mul x p) g),
      scale 48 (mul K l),
      scale 60 (mul x.sq l),
      scale (-120) (mul (mul x p) l),
      scale (-192) (mul p.sq l),
      scale 144 l.sq,
      scale 60 (mul x b),
      scale 144 (mul p b),
      scale 24 (v 8)]),
    mul j (sum [
      scale (-6) (mul K x),
      scale 12 (mul K p),
      scale (-60) (mul x.sq p),
      scale (-84) (mul x p.sq),
      scale (-48) (mul p l),
      scale 24 b,
      scale (-204) (mul x t.sq),
      scale (-192) (mul p t.sq),
      scale 96 (mul t j)]),
    mul (v 14) (sum [
      scale (-6) K,
      scale (-60) (mul x p),
      scale (-48) p.sq,
      scale (-24) l,
      scale 96 t.sq]),
    scale (-24) (mul p (v 15))]

theorem q_fits : Weight.fits weight 4 jet_Q2_0 = true := by decide +kernel
theorem c_fits : Weight.fits weight 5 angularRow = true := by decide +kernel
theorem q_ok : radial.checks (Weight.top weight 4 jet_Q2_0) = true := by decide +kernel
theorem c_ok : angular.checks (Weight.top weight 5 angularRow) = true := by decide +kernel

variable {F : Type} [Field F]

structure Base (y : ℕ → DualNumber F) : Prop where
  k : (y 0).fst ^ 2 = -4
  x : (y 4).fst = 0
  p : (y 5).fst = 1
  p₁ : (y 6).fst = 1
  p₂ : (y 7).fst = 2
  p₃ : (y 8).fst = 6
  T : (y 12).fst = 0
  T₁ : (y 13).fst = 0
  T₂ : (y 14).fst = 0
  T₃ : (y 15).fst = 0
  dk : (y 0).snd = 0

variable {y : ℕ → DualNumber F}

theorem Base.radial (h : Base y) :
    (eval y (Weight.top weight 4 jet_Q2_0)).snd =
      16*(y 4).snd - 16*(y 5).snd - 8*(y 6).snd + 8*(y 7).snd := by
  rw [checked y q_ok]
  simp only [Fast.radial, sum, scale, Form.sq, profile, value, fst_add, fst_mul, fst_sub,
    snd_add, snd_sub, DualNumber.snd_mul, fst_intCast, snd_intCast, h.x, h.p, h.p₁, h.p₂,
    h.T, h.T₁, h.T₂, h.dk, mul_zero, zero_mul, add_zero, zero_add,
    ← pow_two (y 0).fst, h.k]
  ring

theorem Base.angular (h : Base y) :
    (eval y (Weight.top weight 5 angularRow)).snd =
      -48*(y 13).snd - 48*(y 14).snd - 24*(y 15).snd := by
  rw [checked y c_ok]
  simp only [Fast.angular, sum, scale, Form.sq, profile, value, fst_add, fst_mul, fst_sub,
    snd_add, snd_sub, DualNumber.snd_mul, fst_intCast, snd_intCast, h.x, h.p, h.p₁, h.p₂, h.p₃,
    h.T, h.T₁, h.T₂, h.T₃, h.dk, mul_zero, zero_mul, add_zero, zero_add,
    ← pow_two (y 0).fst, h.k]
  ring

end

end QS.ParticularAlg.Fast
