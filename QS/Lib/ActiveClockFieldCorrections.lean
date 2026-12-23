module

public import QS.Lib.ActiveClockFieldTranslated
import Mathlib.Tactic.Ring

/-! Four equations on the translated coordinates E and F. The reduced
row M has been differentiated in the jet reduction, so the oscillator
coefficient of interest occurs at second order here. -/

@[expose] public section

namespace QS.ActiveClock.Torsion

open Packed

noncomputable section

def qR := plus (plus (times (sq (v 2)) (plus (const 1) (neg (sq (sq (v 1))))))
  (sq (v 40))) (v 41)
def qW := plus (sq (v 35)) (prod [const (-3),v 47,v 26])
def qL := plus (plus (times (const 4) (v 25)) (times (const (-2)) (v 27))) (v 37)

def dF := plus Frame.acc (times (const 16)
  (plus (times (sq (v 44)) (plus (v 41)
    (prod [const (-2),v 47,v 2,sq (v 1),v 40]))) (neg (prod [v 44,v 46,pn]))))

def affine (a b : ℤ) (q : Packed) :=
  plus (times (v 47) (plus (times (const a) (v 48)) (times (const b) (v 49))))
    (times q (sq (v 44)))

def f2 := plus (plus (neg (times (sq (v 0)) (plus qL (const 2))))
  (times (const 12) qR)) (times (const 4) qW)
def c2 := plus (plus (prod [const (-960),sq (v 0),plus qL (const 4)])
  (times (const (-6912)) qR)) (times (const 11520) qW)
def m2 := plus (plus (plus (prod [const (-127872),sq (v 1),qR])
  (prod [const 84096,sq (v 1),qW])) (prod [const (-1152),v 3,v 19,v 47]))
  (plus (times (const (-8736)) qL) (const (-25152)))

def fTarget := affine 28 (-28) f2
def cTarget := affine 20736 6912 c2
def mTarget := plus (prod [sq (v 1),v 47,
    plus (times (const (-86400)) (v 48)) (times (const 127872) (v 49))])
  (times m2 (sq (v 44)))

variable {K : Type*} [Field K] {x : ℕ → K} {δ : Derivation ℤ K K} {o : K → ℚ}

def R (x : ℕ → K) := bias x + x 40 ^ 2 + x 41
def W (x : ℕ → K) := x 35 ^ 2 - 3 * x 47 * x 26
def L (x : ℕ → K) := 4*x 25 - 2*x 27 + x 37
def fc (x : ℕ → K) := -(x 0 ^ 2 * (L x + 2)) + 12*R x + 4*W x
def cc (x : ℕ → K) := -960*x 0 ^ 2*(L x+4) - 6912*R x + 11520*W x
def mc (x : ℕ → K) := -127872*x 1 ^ 2*R x + 84096*x 1 ^ 2*W x -
  1152*x 3*x 19*x 47 - 8736*L x - 25152
def lin (x : ℕ → K) (a b c : K) :=
  x 47*(a*x 48 + b*x 49) + c*x 44 ^ 2

theorem qR_val (x : ℕ → K) : Gives x qR (R x) := by
  have h := (((var x 2).square.mul ((num x 1).add (var x 1).square.square.neg)).add
    (var x 40).square).add (var x 41)
  simpa only [qR,R,bias,Int.cast_one,sub_eq_add_neg,← pow_mul,show 2*2=4 by decide] using! h

theorem qL_val (x : ℕ → K) : Gives x qL (L x) := by
  have h := (((num x 4).mul (var x 25)).add ((num x (-2)).mul (var x 27))).add (var x 37)
  simpa only [qL,L,Int.cast_neg,Int.cast_ofNat,neg_mul,sub_eq_add_neg] using! h

theorem qW_val (x : ℕ → K) : Gives x qW (W x) := by
  have h := (var x 35).square.add ((num x (-3)).mul ((var x 47).mul (var x 26)))
  simpa only [W,Int.cast_neg,Int.cast_ofNat,neg_mul,sub_eq_add_neg,mul_assoc] using! h

theorem affine_val (a b : ℤ) {q : Packed} {c : K} (h : Gives x q c) :
    Gives x (affine a b q) (lin x a b c) :=
  ((var x 47).mul (((num x a).mul (var x 48)).add ((num x b).mul (var x 49)))).add
    (h.mul (var x 44).square)

theorem fTarget_val (x : ℕ → K) : Gives x fTarget (lin x 28 (-28) (fc x)) := by
  have h : Gives x f2 (fc x) := by
    have h := ((((var x 0).square.mul ((qL_val x).add (num x 2))).neg).add
      ((num x 12).mul (qR_val x))).add ((num x 4).mul (qW_val x))
    simpa only [fc,Int.cast_ofNat] using! h
  simpa only [Int.cast_ofNat,Int.cast_neg] using! affine_val 28 (-28) h

theorem cTarget_val (x : ℕ → K) : Gives x cTarget (lin x 20736 6912 (cc x)) := by
  have h : Gives x c2 (cc x) := by
    have h := (((num x (-960)).mul ((var x 0).square.mul ((qL_val x).add (num x 4)))).add
      ((num x (-6912)).mul (qR_val x))).add ((num x 11520).mul (qW_val x))
    simpa only [cc,Int.cast_ofNat,Int.cast_neg,neg_mul,sub_eq_add_neg,mul_assoc] using! h
  simpa only [Int.cast_ofNat] using! affine_val 20736 6912 h

theorem mTarget_val (x : ℕ → K) :
    Gives x mTarget (lin x (-86400*x 1^2) (127872*x 1^2) (mc x)) := by
  have h : Gives x m2 (mc x) := by
    have h := ((((num x (-127872)).mul ((var x 1).square.mul (qR_val x))).add
      ((num x 84096).mul ((var x 1).square.mul (qW_val x)))).add
      ((num x (-1152)).mul ((var x 3).mul ((var x 19).mul (var x 47))))).add
      (((num x (-8736)).mul (qL_val x)).add (num x (-25152)))
    simpa only [mc,Int.cast_ofNat,Int.cast_neg,neg_mul,sub_eq_add_neg,mul_assoc,add_assoc] using! h
  have h' := ((var x 1).square.mul ((var x 47).mul
    (((num x (-86400)).mul (var x 48)).add ((num x 127872).mul (var x 49))))).add
      (h.mul (var x 44).square)
  have he : lin x (-86400*x 1^2) (127872*x 1^2) (mc x) =
      x 1 ^ 2 * (x 47 * (-86400 * x 48 + 127872 * x 49)) + mc x * x 44 ^ 2 := by
    unfold lin; ring
  rw [he]
  simpa only [Int.cast_ofNat,Int.cast_neg] using! h'

namespace Signed

variable (s : Signed x δ o)
include s

theorem du : x 44 * δ (x 45) = x 45 * (x 45 - x 46) + 2*N x*x 44 + bias x*x 44 ^ 2 := by
  rw [s.u, s.h, s.vel]
  exact U_deriv s.model s.ne

theorem Hdot : δ (x 44) = -x 46 := by rw [s.h,s.vel,H_deriv s.model]

theorem Ndot : δ (N x) = -2*N x*x 40 := by
  rw [N, pow_two, Derivation.leibniz, Derivation.leibniz, s.model.d_nu, s.model.d_ki, s.p, P]
  simp only [smul_eq_mul]; ring

theorem Eeq : x 45 = x 47 - x 40*x 44 + x 48 := by rw [s.u,s.p,s.h,s.e,E]; ring

theorem Feq : x 46 = x 47 - 2*(x 40+x 47*N x)*x 44 + x 49 := by
  rw [s.vel,s.p,s.h,s.f,F,N₁]; ring

theorem Edot : x 44 * δ (x 48) =
    lin x 1 (-1) (R x) + x 48 * (x 48 - x 49 + 2*x 47*N x*x 44) := by
  have he : x 48 = x 45 - x 47 + x 40*x 44 := by rw [s.Eeq]; ring
  have hd := s.du
  conv_rhs at hd => rw [s.Eeq, s.Feq]
  conv_lhs => rw [he, map_add, map_sub, s.dj, Derivation.leibniz, s.p1, s.Hdot]
  simp only [smul_eq_mul]
  rw [s.Feq]
  unfold R lin
  linear_combination hd + 2*N x*x 44 * s.j

theorem dF_val : Gives x dF (8 * x 44 * δ (x 49)) := by
  have h := s.acc_val.add ((num x 16).mul (((var x 44).square.mul ((var x 41).add
    ((num x (-2)).mul ((var x 47).mul ((var x 2).mul ((var x 1).square.mul (var x 40))))))).add
    ((var x 44).mul ((var x 46).mul (pn_val (x := x)))).neg))
  have he : x 49 = x 46 - x 47 + 2*(x 40+x 47*N x)*x 44 := by rw [s.Feq]; ring
  unfold dF
  convert h using 1
  · rfl
  rw [he, map_add, map_sub, s.dj, Derivation.leibniz, Derivation.leibniz,
    show δ 2 = 0 by simpa using δ.map_natCast 2, map_add, s.p1, Derivation.leibniz,
    s.dj, s.Ndot,s.Hdot]
  simp only [smul_eq_mul]
  unfold N
  push_cast; ring

end Signed

end

end QS.ActiveClock.Torsion
