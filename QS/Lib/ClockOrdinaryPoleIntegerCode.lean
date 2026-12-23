module

public import QS.Lib.ClockOrdinaryPoleState
public import QS.Lib.ClockOrdinaryPoleLinearCode
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Integer coefficients of the packed equations. For the linear
row the combination N₁ + 8r M₁ − 4A M₀ removes both occurrences of
the first oscillator. The remaining terms reduce by Q₁ and Π. For the
fast row N₂ simplifies after subtracting a multiple of Q₂. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Series.Integral

open Form
open Slice.Lift (asPacked embed)

def R := v 39
def A := v 40
def E := v 41
def V := v 43
def N := v 2
def W := v 35

def jets (x : Form) (j : ℕ) : Seq := fun i =>
  if i = 0 then x else v (j + (i-1))

def tail (j : ℕ) : Seq := if j < 25 then fun i => v (j + 30*i) else Seq.cn (v j)

def state (linear : Bool) : State :=
  ⟨num 1,jets (if linear then R else num 0) 40,jets R 43,jets (num 0) 46,tail⟩

def rowAt (linear : Bool) (l : CPoly) (d i : ℕ) := row true d (state linear).slot l i

def ni : Packed.Rule := ⟨1,[2,3],asPacked (num 1)⟩
def rs : Packed.Rule := ⟨4,[39,39],asPacked (num (-1))⟩
def tilt : Packed.Rule := ⟨1,[41],asPacked (prod [num 4,R,Form.plus (sq A) (sq N)])⟩
def tiltSq : Packed.Rule := ⟨2,[40,40],asPacked (times (num (-1)) (sq N))⟩
def speed (p : Form) : Packed.Rule := ⟨1,[43],asPacked p⟩
def vanish (i : ℕ) : Packed.Rule := ⟨1,[i],asPacked (num 0)⟩
def pp (p : Form) : Packed.Rule :=
  ⟨1,[37],asPacked (sum [num 2,times (num (-4)) (v 25),times (num 2) (v 27),times (num (-1)) p])⟩

def fastD := Form.plus (times (num 12) Linear.Δ) (num 7)
def linearD := Form.plus (num 8) (times (num 80) (sq R))

def common := List.replicate 4 ni
def fastRules := common ++ List.replicate 5 rs
def secondRules := [speed (num 0),speed (num 0),tilt] ++ fastRules
def thirdRules := List.replicate 3 (speed (num 0)) ++
  List.replicate 3 (vanish 26) ++ [vanish 29,pp fastD,pp fastD,tilt,tiltSq,tiltSq] ++ fastRules
def linearRules := [speed (times (num 2) A),pp linearD,pp linearD] ++ common

/-- Clear the denominators of repeated replacements 4r² = −1
and 2A² = −n² before reduction. -/
def compare (rules : List Packed.Rule) (lhs rhs : Form) :=
  let fac := num 65536
  let l := (asPacked (times fac lhs)).rewriteAll rules
  let r := asPacked (times fac rhs)
  Packed.check (l.plus l) (r.plus r)

theorem vanishes {z : ℕ → ℂ} {rules : List Packed.Rule} {lhs rhs : Form}
    (hr : ∀ a ∈ rules, Packed.Rule.Holds a z) (hc : compare rules lhs rhs = true)
    (he : lhs.val z = 0) : rhs.val z = 0 := by
  have ha := (embed z (times (num 65536) lhs)).rewriteAll hr
  have hb := embed z (times (num 65536) rhs)
  have ht := (ha.add ha).checked (hb.add hb) hc
  rw [← two_mul,← two_mul] at ht
  have hh := mul_left_cancel₀ two_ne_zero ht
  change ((65536:ℤ):ℂ)*lhs.val z = ((65536:ℤ):ℂ)*rhs.val z at hh
  exact (mul_left_cancel₀ (by norm_num : ((65536:ℤ):ℂ) ≠ 0) hh).symm.trans he

def n₁ := rowAt false jet_N_0 7 1
def n₂ := rowAt false jet_N_0 7 2
def q₂ := rowAt false jet_Q2_0 4 2
def m₃ := rowAt false jet_M_0 5 3

def qGoal := sum [
  prod [num 2,sq A,Form.plus Code.d (num 4)],prod [num 12,A,v 26,N],
  times (sum [times (num (-12)) Linear.Δ,times (num 2) Code.d,num (-3)]) (sq N)]

def nCombo := Form.plus n₂ (prod [R,sum [times (num 144) Linear.Δ,
  prod [num (-208),W,N],times (num 48) Code.d,num (-97)],q₂])

def nGoal := prod [num (-144),R,Form.plus (times (num 2) (sq A)) (sq N)]

def mGoal := prod [num 3,sq N,sum [times (num 120) Linear.C₀,sq fastD,
  times (num 12) fastD,num (-39)]]

def fastTests :=
  jet_Q2_0.all (guard 4) && jet_N_0.all (guard 7) && jet_M_0.all (guard 5) &&
  compare fastRules n₁ (times (num 180) V) &&
  compare secondRules (times (num 2) q₂) qGoal &&
  compare secondRules nCombo nGoal &&
  compare thirdRules (times (num 4) m₃) mGoal

def lq := rowAt true jet_Q2_0 4 1
def lm := rowAt true Code.lowM 4 1
def lm₀ := rowAt true Code.lowM 4 0
def ln := rowAt true jet_N_0 7 1

def lqGoal := prod [num (-6),R,sum [prod [num 52,A,sq R],A,prod [num (-1),v 26,N]]]

def lCombo := sum [ln,prod [num 8,R,lm],prod [num (-4),A,lm₀],
  prod [num (-108),sq R,N,Code.pi],prod [R,lq,sum [times (num 216) Linear.Δ,
    prod [num (-432),W,N],times (num 11953) (sq R),num 768]]]

def lGoal := prod [num (-24),A,sq R,
  sum [times (num 331576) (sq (sq R)),times (num 29216) (sq R),num (-197)]]

def linearTests :=
  jet_Q2_0.all (guard 4) && jet_N_0.all (guard 7) && Code.lowM.all (guard 4) &&
  compare linearRules lq lqGoal && compare linearRules lCombo lGoal

end Series.Integral

end

end QS.ClockCurve.Curve.OrdinaryPole
