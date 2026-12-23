module

public import QS.Lib.ClockEndBalanceFifthInputs
import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.IntervalCases

/-! All slots of the three row computations, including both phases. -/

public section

namespace QS.ClockCurve.Curve.Slice.Lift.Fifth.Args

open ActiveClock TaylorField

variable {v : Args} {w : EndPlace v.z.u} {s : Square w}

theorem param (hk : w.o v.z.u.k = w.o v.z.u.z) {i : ℕ} (hi : 25 ≤ i) (hj : i < 39) :
    v.Fits s i := by
  have h₁ : weight i = 0 := by unfold weight; split_ifs <;> omega
  have h₂ : parts i = (.v i,.num 0) := by interval_cases i <;> rfl
  have h₃ : midAt i = .num 0 := by interval_cases i <;> rfl
  have h₄ : lowAt i = .num 0 := by interval_cases i <;> rfl
  have hh : jetVars v.z.u.d v.z.u.s i = c (v.env i) := by
    interval_cases i <;> exact taylor_const _ _
  rw [Fits,h₁,h₃,h₄,h₂,v.z.scale0,hh]
  simp only [Form.val,Int.cast_zero]
  exact s.const hk _

theorem start (hk : w.o v.z.u.k = w.o v.z.u.z)
    (hx : s.Has v.z.u.x (-Complex.I*v.z.u.n) 0 0) {i : ℕ} (hi : i ≤ 4) : v.Fits s i := by
  interval_cases i
  · have he : jetVars v.z.u.d v.z.u.s 0 = v.z.u.k := rfl
    rw [Fits,he,show weight 0 = 1 from rfl,v.z.scale1,div_self v.z.u.nk]
    change s.Has 1 ((1:ℤ):ℂ) ((0:ℤ):ℂ) ((0:ℤ):ℂ)
    simpa only [map_one,Int.cast_one,Int.cast_zero] using s.const hk 1
  · rw [Fits,show jetVars v.z.u.d v.z.u.s 1 = v.z.u.k⁻¹ from jet_k_inv v.z.u.hr v.z.u.hs,
      show weight 1 = -1 from rfl,scale,neg_neg,zpow_one,inv_mul_cancel₀ v.z.u.nk]
    change s.Has 1 ((1:ℤ):ℂ) ((0:ℤ):ℂ) ((0:ℤ):ℂ)
    simpa only [map_one,Int.cast_one,Int.cast_zero] using s.const hk 1
  · rw [Fits,jet_n,show weight 2 = 0 from rfl,v.z.scale0]
    change s.Has (c v.z.u.n) v.z.u.n ((0:ℤ):ℂ) ((0:ℤ):ℂ)
    rw [Int.cast_zero]
    exact s.const hk _
  · have he : jetVars v.z.u.d v.z.u.s 3 = c (v.z.u.n⁻¹) := by
      change Pressure.taylorAt (fun _ => v.z.u.d.profiles.n⁻¹) _ = _
      rw [taylor_const,Complex.ofReal_inv]
      rfl
    rw [Fits,he,show weight 3 = 0 from rfl,v.z.scale0]
    change s.Has (c (v.z.u.n⁻¹)) (v.z.u.n⁻¹) ((0:ℤ):ℂ) ((0:ℤ):ℂ)
    rw [Int.cast_zero]
    exact s.const hk _
  · rw [Fits,show weight 4 = 0 from rfl,v.z.scale0]
    change s.Has v.z.u.x (((-1:ℤ):ℂ)*(Complex.I*v.z.u.n)) ((0:ℤ):ℂ) ((0:ℤ):ℂ)
    simpa only [Int.cast_zero,Int.cast_neg,Int.cast_one,neg_one_mul,neg_mul,one_mul] using hx

theorem slots :
    (List.range 39).all (fun i => (parts i).1.ok && (midAt i).ok && (lowAt i).ok) = true := by
  decide +kernel

theorem input (hk : w.o v.z.u.k = w.o v.z.u.z) (hf : s.f.order = 3/5)
    (hx : s.Has v.z.u.x (-Complex.I*v.z.u.n) 0 0)
    (hp : s.Has v.z.u.P (Complex.I*v.z.u.n) (a.val v.env) (A.val v.env))
    (hy : s.Has (v.z.u.Y/v.z.u.k) v.z.t (b.val v.env) (B.val v.env))
    (ha : s.Has (v.z.u.cosMode 1 1/v.z.u.k^1) (v.z.lead 1 1) v.z.a v.e₁)
    (ha' : s.Has (v.z.u.sinMode 1 1/v.z.u.k^1) (-Complex.I*v.z.lead 1 1)
      (-Complex.I*v.z.a) (-Complex.I*v.e₁))
    (hb : s.Has (v.z.u.cosMode 2 2/v.z.u.k^2) (v.z.lead 2 2) v.z.b v.e₂)
    (hb' : s.Has (v.z.u.sinMode 2 2/v.z.u.k^2) (-Complex.I*v.z.lead 2 2)
      (-Complex.I*v.z.b) (-Complex.I*v.e₂))
    (hc : s.Has (v.z.u.cosMode 3 1/v.z.u.k^1) (v.z.lead 3 1) v.z.c' v.e₃)
    (hd : s.Has (v.z.u.cosMode 3 3/v.z.u.k^3) (v.z.lead 3 3) v.z.d v.e₄) :
    Triple.Inputs s v.env src (jetVars v.z.u.d v.z.u.s) := by
  refine ⟨hk,s.inv hf hp.1,?_⟩
  intro i hi
  have hh := List.all_eq_true.mp slots i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at hh
  change s.Has _ (Packed.val v.env (packed (parts i).1)) (Packed.val v.env (packed (midAt i)))
    (Packed.val v.env (packed (lowAt i)))
  rw [packed_eval _ hh.1.1,packed_eval _ hh.1.2,packed_eval _ hh.2]
  change v.Fits s i
  by_cases hl : i ≤ 4
  · exact start hk hx hl
  by_cases hp' : i < 12
  · exact p_coeff hf hx hp (by omega) hp'
  by_cases hn : i < 19
  · exact y_coeff hk hf hp hy (by omega) hn
  by_cases hm : 25 ≤ i
  · exact param hk hm hi
  have h' : 19 ≤ i := by omega
  have h'' : i ≤ 24 := by omega
  interval_cases i
  · rw [Fits,show weight 19 = (1:ℕ) from rfl,v.z.scaleN]
    exact ha
  · rw [Fits,show weight 20 = (1:ℕ) from rfl,v.z.scaleN]
    change s.Has (v.z.u.sinMode 1 1/v.z.u.k^1) (((-1:ℤ):ℂ)*Complex.I*v.z.lead 1 1)
      (((-1:ℤ):ℂ)*Complex.I*v.z.a) (((-1:ℤ):ℂ)*Complex.I*v.e₁)
    simpa only [Int.cast_neg,Int.cast_one,neg_one_mul] using ha'
  · rw [Fits,show weight 21 = (2:ℕ) from rfl,v.z.scaleN]
    exact hb
  · rw [Fits,show weight 22 = (2:ℕ) from rfl,v.z.scaleN]
    change s.Has (v.z.u.sinMode 2 2/v.z.u.k^2) (((-1:ℤ):ℂ)*Complex.I*v.z.lead 2 2)
      (((-1:ℤ):ℂ)*Complex.I*v.z.b) (((-1:ℤ):ℂ)*Complex.I*v.e₂)
    simpa only [Int.cast_neg,Int.cast_one,neg_one_mul] using hb'
  · rw [Fits,show weight 23 = (1:ℕ) from rfl,v.z.scaleN]
    exact hc
  · rw [Fits,show weight 24 = (3:ℕ) from rfl,v.z.scaleN]
    exact hd

end QS.ClockCurve.Curve.Slice.Lift.Fifth.Args
