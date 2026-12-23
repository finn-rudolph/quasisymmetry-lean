module

public import QS.Lib.ClockOrdinaryPoleState
public import QS.Lib.ClockOrdinaryPoleModes
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The indicial equations for the two bounded-spin rows.
Coefficients refer to q=1/k. The parameter t is a positive rational,
the order of a putative first noninteger correction. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Series.Indicial

open Form

def R := v 39
def T := v 40
def A := v 41
def B' := v 42
def Y := v 43

def window (p s : Form) : Seq := fun i => if i = 0 then p else s
def state (linear : Bool) : State :=
  ⟨T,window (if linear then R else num 0) A,window R B',window (num 0) Y,
    fun i => Seq.cn (v i)⟩

def qFast := sum [
  times A (sum [prod [num 8,cube R,sq T],prod [num (-24),cube R,T],times (num (-8)) (cube R),
    prod [num (-2),R,T],times (num (-4)) R]),
  times B' (sum [prod [num 8,cube R,sq T],prod [num (-32),cube R,T],times (num 32) (cube R),
    prod [num (-2),R,T],times (num 4) R])]

def R4 := sq (sq R)
def cFast := times Y (sum [
  prod [num 24,R4,cube T],prod [num (-216),R4,sq T],prod [num 480,R4,T],times (num 96) R4,
  prod [num (-6),sq R,sq T],prod [num 6,sq R,T],times (num 96) (sq R)])

def qLinear := sum [
  times A (sum [prod [num 2,Code.d,R],prod [num 16,cube R,sq T],prod [num (-8),cube R,T],
    times (num (-208)) (cube R),prod [num (-2),R,T],times (num (-16)) R]),
  times B' (sum [prod [num 16,cube R,sq T],prod [num (-40),cube R,T],times (num (-112)) (cube R),
    prod [num (-2),R,T]])]

def cLinear := times Y (sum [
  prod [num 18,Code.d,sq R],prod [num 48,R4,cube T],prod [num (-648),R4,sq T],prod [num 2160,R4,T],
  times (num (-1824)) R4,prod [num (-6),sq R,sq T],times (num 30) (sq R)])

def tests (linear : Bool) :=
  check false 4 (state linear).slot jet_Q2_0 1 [] (if linear then qLinear else qFast) &&
  check false 5 (state linear).slot jet_C_0 1 [] (if linear then cLinear else cFast)

variable {u : Curve} {v : Place} {r a b y : ℂ}

def env (u : Curve) (r t a b y : ℂ) (z : ℕ → ℂ) (i : ℕ) :=
  if i = 2 then u.n else if i = 3 then u.n⁻¹ else if i < 25 then z i else
  if i < 39 then (PressureRowModel.vars u.d i u.s : ℂ) else
  if i = 39 then r else if i = 40 then t else if i = 41 then a else if i = 42 then b else y

theorem d_val (z : ℕ → ℂ) (t : ℂ) :
    Code.d.val (env u r t a b y z) = u.d₀ := by
  simp only [Code.d,Form.sum,Form.val,env,PressureRowModel.vars,d₀]
  norm_num
  ring

theorem data (f : Gap u v) (linear : Bool) (z : ℕ → ℂ)
    (hx : f.Has (u.x/u.k) (if linear then r else 0) a)
    (hp : f.Has (u.P/u.k) r b) (hy : f.Has (u.Y/u.k) 0 y)
    (hh : ∀ i, 19 ≤ i → i < 25 → f.Has (jetVars u.d u.s i) (z i) 0) :
    (state linear).Data (.gap f) (env u r f.order a b y z) := by
  refine ⟨rfl,?_,hp,?_,rfl,rfl,?_⟩
  · cases linear
    · change f.Has _ ((0:ℤ):ℂ) _
      rw [Int.cast_zero]
      exact hx
    · exact hx
  · change f.Has _ ((0:ℤ):ℂ) _
    rw [Int.cast_zero]
    exact hy
  intro i hi hj
  change f.Has _ (env u r f.order a b y z i) ((0:ℤ):ℂ)
  rw [Int.cast_zero,env,ite_eq_right (by omega : i ≠ 2),ite_eq_right (by omega : i ≠ 3)]
  by_cases hm : i < 25
  · rw [ite_eq_left hm]
    exact hh i hi hm
  rw [ite_eq_right hm,ite_eq_left hj]
  have hc : jetVars u.d u.s i = c (PressureRowModel.vars u.d i u.s) := by
    interval_cases i <;> exact taylor_const _ _
  rw [hc]
  exact f.const _

end Series.Indicial

end

end QS.ClockCurve.Curve.OrdinaryPole
