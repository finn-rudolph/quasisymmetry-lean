module

public import QS.Lib.ClockEndBalanceCoupledRow
import QS.Lib.ActiveClockFieldInfinity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Factor the terms one power above the desired weight into
three explicit phase differences. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Coupled

open ActiveClock Cert Envelope LaurentSeries

noncomputable section

variable (u : Curve)

def first := (u.sinMode 1 1-u.x*u.cosMode 1 1/c u.n)/u.k
def second := (u.sinMode 2 2-u.x*u.cosMode 2 2/c u.n)/u.K
def other := (u.cosMode 2 2+u.x*u.sinMode 2 2/c u.n)/u.K

def leadM := m₁.val (jetVars u.d u.s) / u.k
def leadN := n₁.val (jetVars u.d u.s) / u.k
def j₃ := (c (-72)*u.cosMode 3 1+c 216*u.cosMode 3 3)/u.k^4
def lowerM := eval (jetVars u.d u.s) Middle.tail/u.K
def lowerN := eval (jetVars u.d u.s) tail/u.k^4

def polarM := 24*(c u.n * second u + u.p * other u)
def polarN := 96*((c u.n^2-2*u.p^2+derivative ℂ u.p)*other u - 3*c u.n*u.p*second u)

theorem exactM : lowerM u + leadM u * first u + polarM u = 0 := by
  have h₃ : jetVars u.d u.s 3 = (c u.n)⁻¹ := jet_n_inv _ _
  rw [lowerM,Middle.tail_exact,leadM]
  simp only [Middle.singular,m₁,Slice.Lift.neg,Form.prod,Form.sq,Form.sum,Form.val,
    show jetVars u.d u.s 2 = c u.n from jet_n _ _,h₃,
    show jetVars u.d u.s 4 = u.x from rfl,show jetVars u.d u.s 5 = u.p from rfl,
    show jetVars u.d u.s 19 = u.cosMode 1 1 from rfl,show jetVars u.d u.s 20 = u.sinMode 1 1 from rfl,
    show jetVars u.d u.s 21 = u.cosMode 2 2 from rfl,show jetVars u.d u.s 22 = u.sinMode 2 2 from rfl,
    Int.cast_neg,Int.cast_one,Int.cast_ofNat]
  unfold first polarM second other K
  have hn := u.cn
  have hk := u.nk
  field_simp
  ring

theorem stripN : eval (jetVars u.d u.s) tail =
    -(c (-72)*u.cosMode 3 1+c 216*u.cosMode 3 3) - singular.val (jetVars u.d u.s) := by
  have he (x : ℕ → Ser) (p : CPoly) (h : eval x p = 0) :
      eval x (addP (addP p (negP oscD.code)) (negP singular.code)) =
        -oscD.val x-singular.val x := by
    rw [eval_addP,eval_addP,h,zero_add,eval_negP,eval_negP,Form.eval_code _ oscD (by decide +kernel),
      Form.eval_code _ singular (by decide +kernel),sub_eq_add_neg]
  have ho := he _ _ u.four_rows.2
  change eval (jetVars u.d u.s) tail =
    -(((-72:ℤ):Ser)*u.cosMode 3 1+((216:ℤ):Ser)*u.cosMode 3 3) - _ at ho
  simpa only [map_neg,map_ofNat,Int.cast_neg,Int.cast_ofNat] using ho

theorem exactN : lowerN u + leadN u * first u + polarN u + j₃ u = 0 := by
  have h₃ : jetVars u.d u.s 3 = (c u.n)⁻¹ := jet_n_inv _ _
  have hd : jetVars u.d u.s 6 = derivative ℂ u.p := taylor_deriv _ _
  rw [lowerN,stripN,leadN]
  simp only [singular,n₁,delta,Slice.Lift.neg,Form.prod,Form.sq,Form.sum,Form.val,
    show jetVars u.d u.s 0 = u.k from rfl,show jetVars u.d u.s 2 = c u.n from jet_n _ _,h₃,hd,
    show jetVars u.d u.s 4 = u.x from rfl,show jetVars u.d u.s 5 = u.p from rfl,
    show jetVars u.d u.s 19 = u.cosMode 1 1 from rfl,show jetVars u.d u.s 20 = u.sinMode 1 1 from rfl,
    show jetVars u.d u.s 21 = u.cosMode 2 2 from rfl,show jetVars u.d u.s 22 = u.sinMode 2 2 from rfl,
    Int.cast_neg,Int.cast_one,Int.cast_ofNat]
  unfold first polarN second other K j₃
  have hn := u.cn
  have hk := u.nk
  field_simp
  ring

end

end QS.ClockCurve.Curve.Rates.Coupled
