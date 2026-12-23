module

public import QS.Lib.ClockOrdinaryPoleProfile
import Mathlib.Tactic.Ring

/-! At a linear tilt take T=k and A=P. The two reductions
b d₀ = 4b+4+4(b+4)y²+80r² and rb = r work at all slopes at
once. N+4b M in packed normalizations eliminates the first oscillator
including when the spin is unbounded. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Linear
open Form Code
open Slice.Lift (asPacked embed)

def slot (i : ℕ) :=
  if i < 2 then num 1 else if i < 4 then v i else if i = 4 then b else
  if i < 12 then times (Form.plus (num 1) b) (jump b b (i-5)) else
  if i < 19 then times Code.Y (jump (num 1) b (i-12)) else v i

def test (p q : ℤ) : Test := ⟨true,(0,p,q),Code.K,R,Code.E,slot⟩

def m := test 2 2
def n := test 3 4
def Δ := Form.plus (v 27) (times (num (-1)) (v 25))
def C₀ := Form.plus (v 28) (times (num (-1)) (v 30))

def replacePP : Packed.Rule := ⟨1,[37],asPacked (sum [num 2,times (num (-4)) (v 25),
  times (num 2) (v 27),times (num (-1)) (v 47)])⟩
def replaceD : Packed.Rule := ⟨1,[46,47],asPacked (sum [times (num 4) b,num 4,
  prod [num 4,Form.plus b (num 4),Form.sq Code.Y],times (num 80) (Form.sq R)])⟩
def replaceR : Packed.Rule := ⟨1,[46,40],asPacked R⟩
def rules := [replacePP,replacePP,replaceD,replaceD] ++ List.replicate 7 replaceR

def Y4 := Form.sq (Form.sq Code.Y)
def R4 := Form.sq (Form.sq R)

def shift := sum [
  prod [num (-6),Form.sq (v 26),Form.sq b],prod [num (-6),C₀,Form.sq b],prod [num 12,Form.sq Δ,Form.sq b],
  prod [num (-12),Δ,Form.sq Code.Y,Form.sq b],prod [num (-48),Δ,Form.sq Code.Y,b],prod [num (-6),Δ,Form.sq b],
  prod [num (-12),Δ,b],prod [num (-2),Y4,Form.sq b],prod [num 28,Y4,b],times (num 96) Y4,
  prod [num 28,Form.sq Code.Y,Form.sq b],prod [num 84,Form.sq Code.Y,b],times (num 66) (Form.sq Code.Y),
  times (num 3) (Form.sq b),times (num 8) b,num 6,
  prod [num (-240),Δ,Form.sq R],prod [num 1274,Form.sq Code.Y,Form.sq R],prod [num 3,Code.Y,v 19,R,v 3],
  times (num 3144) R4,times (num 476) (Form.sq R)]

def relation := sum [
  prod [num 5,Y4,cube b],prod [num (-36),Y4,Form.sq b],prod [num (-70),Y4,b],
  prod [num 52,Form.sq Code.Y,cube b],prod [num 186,Form.sq Code.Y,Form.sq b],prod [num 221,Form.sq Code.Y,b],
  times (num 95) (Form.sq Code.Y),times (num (-1)) (cube b),times (num (-6)) (Form.sq b),
  times (num (-9)) b,num (-4),prod [num 4843,Form.sq Code.Y,Form.sq R],times (num 20988) R4,
  times (num 2152) (Form.sq R)]

def comparison (p q : Form) :=
  let a := (asPacked p).rewriteAll rules
  let c := asPacked q
  Packed.check (a.plus a) (c.plus c)

def first := m.top lowM
def combo := Form.plus (n.top jet_N_0) (prod [num 4,b,first])

def checks := lowM.all m.guard && jet_N_0.all n.guard &&
  comparison first (times (num 18) shift) && comparison combo (times (num (-48)) relation)

theorem comparison_sound (z : ℕ → ℂ) {p q : Form} (hr : ∀ a ∈ rules, Packed.Rule.Holds a z)
    (hc : comparison p q = true) : p.val z = q.val z := by
  have ha := (embed z p).rewriteAll hr
  have hb := embed z q
  have ht := (ha.add ha).checked (hb.add hb) hc
  rw [← two_mul,← two_mul] at ht
  exact mul_left_cancel₀ two_ne_zero ht

end Linear
end

end QS.ClockCurve.Curve.OrdinaryPole
