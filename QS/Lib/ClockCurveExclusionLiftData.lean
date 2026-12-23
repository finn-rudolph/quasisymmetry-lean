module

public import QS.Lib.ClockCurveExclusionLiftCode
public import QS.Lib.ClockCurveExclusionJetRow
public import QS.Lib.ClockCurveExclusionJetModes
import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! Match the slots in the kernel calculation with the actual jets. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Slice.Lift

open ActiveClock PressureRowModel TaylorField LaurentSeries

noncomputable section

structure Coords where
  u : Curve
  t : ℂ
  L : ℂ
  r : ℂ
  a : ℂ
  b : ℂ
  c' : ℂ
  d : ℂ

namespace Coords

variable (z : Coords)

def lead (j m : ℕ) := z.u.amp j m * (-z.u.n/(z.t*z.r))^m

def env (i : ℕ) : ℂ :=
  if 25 ≤ i ∧ i < 39 then vars z.u.d i z.u.s
  else match i with
  | 2 => z.u.n
  | 3 => z.u.n⁻¹
  | 19 => z.lead 1 1
  | 21 => z.lead 2 2
  | 23 => z.lead 3 1
  | 24 => z.lead 3 3
  | 39 => Complex.I
  | 40 => z.t
  | 41 => z.L
  | 42 => z.a
  | 43 => z.b
  | 44 => z.c'
  | 45 => z.d
  | _ => 0

def Fits (w : EndPlace z.u) (i : ℕ) :=
  Jet w (scale z.u (weight i) (jetVars z.u.d z.u.s i))
    ((parts i).1.val z.env) ((parts i).2.val z.env)

theorem scale0 (x : Ser) : scale z.u 0 x = x := by rw [scale,neg_zero,zpow_zero,mul_one]
theorem scale1 (x : Ser) : scale z.u 1 x = x/z.u.k := by
  rw [scale,zpow_neg,zpow_one,div_eq_mul_inv]

theorem scaleN (x : Ser) (n : ℕ) : scale z.u n x = x/z.u.k^n := by
  rw [scale,zpow_neg,zpow_natCast,div_eq_mul_inv]

theorem power (f : Form) (n : ℕ) :
    (raised f n).val z.env = (f.val z.env)^n := by
  induction n with
  | zero => simp [raised,Form.val]
  | succ n ih => rw [raised,Form.val,ih,pow_succ']

variable {z} {w : EndPlace z.u}

theorem param {i : ℕ} (hi : 25 ≤ i) (hj : i < 39) : z.Fits w i := by
  have h₁ : weight i = 0 := by unfold weight; split_ifs <;> omega
  have h₂ : parts i = (.v i,.num 0) := by interval_cases i <;> rfl
  have hh : jetVars z.u.d z.u.s i = c (z.env i) := by
    interval_cases i <;> exact taylor_const _ _
  rw [Fits,h₁,h₂,z.scale0,hh]
  simp only [Form.val,Int.cast_zero]
  exact Jet.const _ _

theorem p_coeff (he : Expansion w z.r z.L z.t) {i : ℕ} (hi : 5 ≤ i) (hj : i < 12) :
    z.Fits w i := by
  have h₁ : weight i = 0 := by unfold weight; split_ifs <;> omega
  have h₂ : parts i = (.num 0,Form.prod [raised (neg speed) (i-5),J,Lift.t,
      .plus Lift.L (.num (-2))]) := by interval_cases i <;> rfl
  have hp : jetVars z.u.d z.u.s i = (derivative ℂ)^[i-5] z.u.p := by
    have hh := jet_p z.u.d z.u.s (i-5) (by omega)
    rw [show 5+(i-5) = i by omega] at hh
    rw [hh,Curve.p,Tilt.taylor_iter]
  rw [Fits,h₁,h₂,z.scale0,hp]
  simp only [Form.prod,power,J,Lift.t,Lift.L,speed,n,neg,Form.val]
  norm_num [env]
  convert he.p_iter (i-5) using 1
  ring

theorem Y_coeff (he : Expansion w z.r z.L z.t) {i : ℕ} (hi : 13 ≤ i) (hj : i < 19) :
    z.Fits w i := by
  have h₁ : weight i = 1 := by unfold weight; split_ifs <;> omega
  have h₂ : parts i = (.times (raised speed (i-12)) Lift.t,
      Form.prod [raised speed (i-13),J,g,Lift.L]) := by interval_cases i <;> rfl
  have hp : jetVars z.u.d z.u.s i = (derivative ℂ)^[i-12] z.u.Y := by
    have hh := jet_Y z.u.d z.u.s (i-12) (by omega)
    rw [show 12+(i-12) = i by omega] at hh
    rw [hh,Curve.Y,Tilt.taylor_iter]
  rw [Fits,h₁,h₂,z.scale1,hp]
  simp only [Form.prod,power,J,g,Lift.t,Lift.L,speed,n,Form.sq,Form.val]
  rw [show i-12 = i-13+1 by omega]
  change Jet w _ ((Complex.I*z.u.n)^(i-13+1)*z.t)
    ((Complex.I*z.u.n)^(i-13)*(Complex.I*(z.t*z.t*z.L)))
  convert he.Y_iter (i-13) using 1
  ring

end Coords

end

end QS.ClockCurve.Curve.Slice.Lift

end

/-! The scaled data for the four-row test, including both phases. -/

public section

namespace QS.ClockCurve.Curve.Slice.Lift

open TaylorField ActiveClock Packed

theorem packed_eval (X : ℕ → ℂ) {f : Form} (h : f.ok = true) :
    val X (packed f) = f.val X := by
  unfold packed
  split
  · simp only [Pair.val_zero,Form.val,Int.cast_zero]
  · exact Form.eval_code X f h

theorem slots :
    (List.range 39).all (fun i => (parts i).1.ok && (parts i).2.ok) = true := by
  decide +kernel

namespace Coords

variable {z : Coords} {w : EndPlace z.u}

theorem start (h : Expansion w z.r z.L z.t) {i : ℕ} (hi : i ≤ 4) : z.Fits w i := by
  interval_cases i
  · have he : jetVars z.u.d z.u.s 0 = z.u.k := rfl
    rw [Fits,he,show weight 0 = 1 from rfl,z.scale1,div_self z.u.nk]
    change Jet w 1 ((1:ℤ):ℂ) ((0:ℤ):ℂ)
    simpa only [map_one,Int.cast_one,Int.cast_zero] using Jet.const w 1
  · rw [Fits,show jetVars z.u.d z.u.s 1 = z.u.k⁻¹ from jet_k_inv z.u.hr z.u.hs,show weight 1 = -1 from rfl,scale,neg_neg,
      zpow_one,inv_mul_cancel₀ z.u.nk]
    change Jet w 1 ((1:ℤ):ℂ) ((0:ℤ):ℂ)
    simpa only [map_one,Int.cast_one,Int.cast_zero] using Jet.const w 1
  · rw [Fits,jet_n,show weight 2 = 0 from rfl,z.scale0]
    change Jet w (c z.u.n) z.u.n ((0:ℤ):ℂ)
    rw [Int.cast_zero]
    exact Jet.const _ _
  · have he : jetVars z.u.d z.u.s 3 = c (z.u.n⁻¹) := by
      change Pressure.taylorAt (fun _ => z.u.d.profiles.n⁻¹) _ = _
      rw [taylor_const,Complex.ofReal_inv]
      rfl
    rw [Fits,he,show weight 3 = 0 from rfl,z.scale0]
    change Jet w (c (z.u.n⁻¹)) (z.u.n⁻¹) ((0:ℤ):ℂ)
    rw [Int.cast_zero]
    exact Jet.const _ _
  · rw [Fits,show weight 4 = 0 from rfl,z.scale0]
    change Jet w z.u.x (((-1:ℤ):ℂ)*(Complex.I*z.u.n)) (((-2:ℤ):ℂ)*(Complex.I*z.t))
    convert h.jet_x using 1 <;> push_cast <;> ring

theorem Y0 (h : Expansion w z.r z.L z.t) : z.Fits w 12 := by
  rw [Fits,show weight 12 = 1 from rfl,z.scale1]
  change Jet w (z.u.Y/z.u.k) z.t
    (z.t*z.t*((((2:ℤ):ℂ)+((-1:ℤ):ℂ)*z.L)*z.u.n⁻¹))
  convert h.jet_Y using 1
  push_cast
  ring

theorem input (h : Expansion w z.r z.L z.t)
    (ha : Jet w (z.u.cosMode 1 1/z.u.k^1) (z.lead 1 1) z.a)
    (ha' : Jet w (z.u.sinMode 1 1/z.u.k^1) (-Complex.I*z.lead 1 1) (-Complex.I*z.a))
    (hb : Jet w (z.u.cosMode 2 2/z.u.k^2) (z.lead 2 2) z.b)
    (hb' : Jet w (z.u.sinMode 2 2/z.u.k^2) (-Complex.I*z.lead 2 2) (-Complex.I*z.b))
    (hc : Jet w (z.u.cosMode 3 1/z.u.k^1) (z.lead 3 1) z.c')
    (hd : Jet w (z.u.cosMode 3 3/z.u.k^3) (z.lead 3 3) z.d) :
    Input (standard w) z.env data (jetVars z.u.d z.u.s) := by
  refine ⟨h.hk,?_⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp slots i (List.mem_range.mpr hi))
  rw [data,packed_eval _ h₁,packed_eval _ h₂]
  change z.Fits w i
  by_cases hl : i ≤ 4
  · exact start h hl
  by_cases hp : i < 12
  · exact p_coeff h (by omega) hp
  by_cases hy : i = 12
  · subst i
    exact Y0 h
  by_cases hn : i < 19
  · exact Y_coeff h (by omega) hn
  by_cases hm : 25 ≤ i
  · exact param hm hi
  have h' : 19 ≤ i := by omega
  have h'' : i ≤ 24 := by omega
  interval_cases i
  · rw [Fits,show weight 19 = (1:ℕ) from rfl,z.scaleN]
    exact ha
  · rw [Fits,show weight 20 = (1:ℕ) from rfl,z.scaleN]
    change Jet w (z.u.sinMode 1 1/z.u.k^1) (((-1:ℤ):ℂ)*Complex.I*z.lead 1 1)
      (((-1:ℤ):ℂ)*Complex.I*z.a)
    simpa only [Int.cast_neg,Int.cast_one,neg_one_mul] using ha'
  · rw [Fits,show weight 21 = (2:ℕ) from rfl,z.scaleN]
    exact hb
  · rw [Fits,show weight 22 = (2:ℕ) from rfl,z.scaleN]
    change Jet w (z.u.sinMode 2 2/z.u.k^2) (((-1:ℤ):ℂ)*Complex.I*z.lead 2 2)
      (((-1:ℤ):ℂ)*Complex.I*z.b)
    simpa only [Int.cast_neg,Int.cast_one,neg_one_mul] using hb'
  · rw [Fits,show weight 23 = (1:ℕ) from rfl,z.scaleN]
    exact hc
  · rw [Fits,show weight 24 = (3:ℕ) from rfl,z.scaleN]
    exact hd

end Coords

end QS.ClockCurve.Curve.Slice.Lift
