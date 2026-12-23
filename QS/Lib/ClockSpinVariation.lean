module

public import QS.Lib.ClockSpinBase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.Ring

/-! First nonintegral variation in Q and C. The order S is
measured relative to the phase, so its upper bound is 4/3.
The determinant apart from scales is (S−3)(15S²−7S−14). -/

@[expose] public section

namespace QS.ClockCurve.Curve.SpinJet.Variation

open ActiveClock Form RowLift Slice

noncomputable section

def a := v 44
def b := v 45
def S := v 46
def rate := neg (prod [J,n,S])

def y : ℕ → Form
  | 0 => b
  | i+1 => Form.plus (times (Form.plus speed.hi rate) (y i)) (times a (ySlot i).hi)

def entry (i : ℕ) :=
  if i < 5 then num 0 else
  if i < 12 then times (Lift.raised rate (i-5)) a else
  if i < 19 then y (i-12) else num 0

def data (i : ℕ) : Pair := ⟨(table i).a,Lift.packed (entry i)⟩

def qForm := prod [num 2,n,Form.plus S (num (-3)),
  Form.plus (prod [num 9,J,a]) (prod [n,t,b,Form.plus (num 10) (times (num (-12)) S)])]

def cForm := prod [num (-2),n,
  Form.plus (prod [num (-1),J,t,a,Form.plus (times (num 27) S) (num (-171))])
    (prod [n,b,sum [times (num (-51)) (sq S),times (num 265) S,num (-176)]])]

def test (z : ℤ) (row : Cert.CPoly) (a : ℤ) (target : Form) :=
  verified false data z row && SpinJet.compare a (Slice.reduce false data z row).lo slowRules target

theorem valid : (List.range 39).all (fun i => (entry i).ok) = true := by decide +kernel

theorem q : test 2 jet_Q2_0 3 qForm = true := by decide +kernel

theorem c₃ : test 3 jet_C_0 1 cForm = true := by decide +kernel

private theorem irrational (s : ℚ) : 15*(s:ℂ)^2-7*s-14 ≠ 0 := by
  intro h
  have he : 15*s^2-7*s-14 = 0 := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact h
  have hn : ¬ IsSquare (889 : ℚ) := by norm_num
  exact hn ⟨30*s-7,by linear_combination -60*he⟩

theorem nonsingular {s : ℚ} {t n a b : ℂ} (hn : n ≠ 0) (ht : t^2 = -1) (hs : s < 4/3)
    (hq : 2*n*((s:ℂ)-3)*(9*Complex.I*a+n*t*b*(10-12*s)) = 0)
    (hc : -2*n*(-Complex.I*t*a*(27*(s:ℂ)-171)+n*b*(-51*(s:ℂ)^2+265*s-176)) = 0) :
    a = 0 ∧ b = 0 := by
  have h₀ : (s:ℂ)-3 ≠ 0 := by
    have h : s-3 ≠ 0 := by linarith
    exact_mod_cast h
  have hq' := (mul_eq_zero.mp hq).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hn) h₀)
  have hc' := (mul_eq_zero.mp hc).resolve_left (mul_ne_zero (by norm_num) hn)
  have h₁ : t ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  have h₂ : b = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hn h₁) (irrational s))
    linear_combination ((27*(s:ℂ)-171)*hq' - 9*t*hc' -
      9*Complex.I*a*(27*(s:ℂ)-171)*ht)/9
  rw [h₂,mul_zero,zero_mul,add_zero] at hq'
  exact ⟨(mul_eq_zero.mp hq').resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero),h₂⟩

end

end QS.ClockCurve.Curve.SpinJet.Variation
