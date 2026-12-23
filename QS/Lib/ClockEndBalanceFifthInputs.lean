module

public import QS.Lib.ClockEndBalanceFifthCode
public import QS.Lib.ClockEndBalanceTripleRow
public import QS.Lib.ClockEndBalanceSquareInputs
import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Put the P and Y variations into the packed slots. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Slice.Lift.Fifth

open ActiveClock TaylorField LaurentSeries

noncomputable section

structure Args where
  z : Coords
  V : ℂ
  U : ℂ
  e₁ : ℂ
  e₂ : ℂ
  e₃ : ℂ
  e₄ : ℂ

namespace Args

variable (v : Args)

def env (i : ℕ) :=
  if i = 46 then v.V else if i = 47 then v.U else
  if i = 48 then v.e₁ else if i = 49 then v.e₂ else
  if i = 50 then v.e₃ else if i = 51 then v.e₄ else
  if i = 52 then -3*(Complex.I*v.z.u.n)/5 else v.z.env i

def Fits {w : EndPlace v.z.u} (s : Square w) (i : ℕ) :=
  s.Has (scale v.z.u (weight i) (jetVars v.z.u.d v.z.u.s i))
    ((parts i).1.val v.env) ((midAt i).val v.env) ((lowAt i).val v.env)

theorem power (g : Form) (m : ℕ) : (raised g m).val v.env = (g.val v.env)^m := by
  induction m with
  | zero => simp [raised,Form.val]
  | succ j ih => rw [raised,Form.val,ih,pow_succ']

theorem N : speed.val v.env = Complex.I*v.z.u.n := rfl

variable {v} {w : EndPlace v.z.u} {s : Square w}

theorem delta (v : Args) {w : EndPlace v.z.u} {s : Square w} (hf : s.f.order = 3/5) :
    δ.val v.env = s.f.speed := by
  change -3*(Complex.I*v.z.u.n)/5 = _
  rw [Fraction.speed,hf]
  push_cast
  ring

theorem delta₂ (v : Args) {w : EndPlace v.z.u} {s : Square w} (hf : s.f.order = 3/5) :
    δ₂.val v.env = 2*s.f.speed := by
  rw [δ₂,Form.val,v.delta hf,Form.val,Int.cast_ofNat]

theorem p_iter (hf : s.f.order = 3/5) (hx : s.Has v.z.u.x (-Complex.I*v.z.u.n) 0 0)
    (hp : s.Has v.z.u.P (Complex.I*v.z.u.n) (a.val v.env) (A.val v.env)) (m : ℕ) :
    s.Has ((derivative ℂ)^[m] v.z.u.p) 0 ((Form.times (raised δ m) a).val v.env)
      ((Form.times (raised δ₂ m) A).val v.env) := by
  induction m with
  | zero =>
    rw [Function.iterate_zero_apply,v.z.u.pn]
    simp only [Form.val,raised,Int.cast_one,one_mul]
    convert hp.add hx using 1 <;> ring
  | succ m ih =>
    rw [Function.iterate_succ_apply',raised,raised,Form.val,Form.val,Form.val,Form.val,
      v.delta hf,v.delta₂ hf,mul_assoc,mul_assoc]
    exact ih.D (Expansion.mem_iter v.z.u.state.2.2.2.2.1 m) hp.1

theorem y_iter (hk : w.o v.z.u.k = w.o v.z.u.z) (hf : s.f.order = 3/5)
    (hp : s.Has v.z.u.P (Complex.I*v.z.u.n) (a.val v.env) (A.val v.env))
    (hy : s.Has (v.z.u.Y/v.z.u.k) v.z.t (b.val v.env) (B.val v.env)) (m : ℕ) :
    s.Has ((derivative ℂ)^[m] v.z.u.Y/v.z.u.k) ((Complex.I*v.z.u.n)^m*v.z.t)
      ((y₁ m).val v.env) ((y₂ m).val v.env) := by
  induction m with
  | zero =>
    rw [pow_zero,one_mul]
    exact hy
  | succ m ih =>
    rw [Function.iterate_succ_apply',y₁,y₂,Form.sum,Form.sum,Form.sum]
    simp only [Form.val,v.power,v.N,v.delta hf,v.delta₂ hf]
    have he : t.val v.env = v.z.t := rfl
    rw [he,pow_succ']
    convert ih.next hk (Expansion.mem_iter v.z.u.state.2.2.2.2.2 m) hp using 1 <;> ring

theorem p_coeff (hf : s.f.order = 3/5) (hx : s.Has v.z.u.x (-Complex.I*v.z.u.n) 0 0)
    (hp : s.Has v.z.u.P (Complex.I*v.z.u.n) (a.val v.env) (A.val v.env)) {i : ℕ}
    (hi : 5 ≤ i) (hj : i < 12) : v.Fits s i := by
  have h₁ : weight i = 0 := by unfold weight; split_ifs <;> omega
  have h₂ : (parts i).1 = .num 0 := by unfold parts; split_ifs <;> first | rfl | omega
  have h₃ : midAt i = .times (raised δ (i-5)) a := by interval_cases i <;> rfl
  have h₄ : lowAt i = .times (raised δ₂ (i-5)) A := by interval_cases i <;> rfl
  have he := jet_p v.z.u.d v.z.u.s (i-5) (by omega)
  rw [show 5+(i-5) = i by omega] at he
  rw [Fits,h₁,h₂,h₃,h₄,v.z.scale0,he,← Tilt.taylor_iter,Form.val,Int.cast_zero]
  exact p_iter hf hx hp (i-5)

theorem y_coeff (hk : w.o v.z.u.k = w.o v.z.u.z) (hf : s.f.order = 3/5)
    (hp : s.Has v.z.u.P (Complex.I*v.z.u.n) (a.val v.env) (A.val v.env))
    (hy : s.Has (v.z.u.Y/v.z.u.k) v.z.t (b.val v.env) (B.val v.env)) {i : ℕ}
    (hi : 12 ≤ i) (hj : i < 19) : v.Fits s i := by
  have h₁ : weight i = 1 := by unfold weight; split_ifs <;> omega
  have h₂ : (parts i).1.val v.env = (Complex.I*v.z.u.n)^(i-12)*v.z.t := by
    by_cases he : i = 12
    · subst i
      rw [Nat.sub_self,pow_zero,one_mul]
      rfl
    have hl : (parts i).1 = Form.times (raised speed (i-12)) t := by
      unfold parts
      split_ifs <;> first | rfl | omega
    rw [hl,Form.val,v.power,v.N]
    rfl
  have h₃ : midAt i = y₁ (i-12) := by interval_cases i <;> rfl
  have h₄ : lowAt i = y₂ (i-12) := by interval_cases i <;> rfl
  have he := jet_Y v.z.u.d v.z.u.s (i-12) (by omega)
  rw [show 12+(i-12) = i by omega] at he
  rw [Fits,h₁,h₂,h₃,h₄,v.z.scale1,he,← Tilt.taylor_iter]
  exact y_iter hk hf hp hy (i-12)

end Args

end

end QS.ClockCurve.Curve.Slice.Lift.Fifth
