module

public import QS.Lib.ClockEndBalanceSlowLinearCode
public import QS.Lib.ClockEndBalanceSlowEnd
import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Substitution in the first nonintegral variation at the slow
divergent pole. The index L is measured against z. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.SlowCase.Linear

open ActiveClock LaurentSeries TaylorField Slice.Lift Cap.Boundary Envelope

noncomputable section

variable {u : Curve} {w : EndPlace u} {f : Grid w} {t a b x : ℂ}

structure Fit (f : Grid w) (t a b x : ℂ) : Prop where
  base : Limit w t
  tilt : f.Has u.x (-Complex.I*u.n) 0
  rate : f.Has u.P (EndPlace.rate u (w.index u.k)) (Complex.I*u.n*a)
  spin : f.Has (u.Y/u.k) t (t*b)
  hcos : f.Has (u.cosMode 1 1/u.K) 0 (Complex.I*u.n*x)
  hsin : f.Has (u.sinMode 1 1/u.K) 0 (u.n*x)

def env (f : Grid w) (t a b x : ℂ) (i : ℕ) : ℂ :=
  if i = 50 then a else if i = 51 then b else if i = 48 then x else if i = 49 then w.index f.e
  else (rapid w 1 t 0 0).env i

theorem resp (j : ℕ) : (response j).val (env f t a b x) =
    Fraction.response (EndPlace.rate u (w.index u.k)) f.speed t (Complex.I*u.n*a) (t*b) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [response,Fraction.response,Form.prod,Form.prod,Form.prod,Form.val,Form.val,Form.val,
      Form.val,Form.val,ih,Cap.raised_val]
    rfl

theorem ok : (List.range 39).all (fun i => (p i).ok) = true := by decide +kernel

namespace Fit

variable (h : Fit f t a b x)
include h

/- Finite case split across the 39 jet variables of a packed row. -/
set_option maxHeartbeats 520000 in
theorem slot (i : ℕ) (hi : i < 39) :
    f.Has (Slice.scale u (mid.wt i) ((rapid w 1 t 0 0).jets i))
      ((Chart.fast.src i).val (env f t a b x)) ((changeOf i).val (env f t a b x)) := by
  let z := rapid w 1 t 0 0
  let X := env f t a b x
  have hz : nilSlot.val X = 0 := by simp [nilSlot,Form.val]
  have scaled (y : Ser) : Slice.scale u (mid.wt i) y = z.divide i y := by
    unfold Level.wt Point.divide
    rw [show z.H = u.k from rfl]
    change _ = if i = 0 then y/u.k else if i = 1 then y*u.k else if i < 12 then y
      else if i < 19 then y/u.k else if i < 21 then y/u.K else if i < 23 then y/(u.K*u.k)
      else if i < 25 then y/(u.k^4*u.k) else y
    split_ifs <;> simp [Slice.scale,mid,K,zpow_neg,div_eq_mul_inv] <;>
      first | rfl | ring | field_simp [u.nk]
    all_goals simp
  rw [scaled]
  by_cases ht : i = 23 ∨ i = 24
  · have h₀ : f.Has 0 0 0 := by simpa using f.const 0
    rcases ht with rfl|rfl
    · change f.Has (0/(u.k^4*u.k)) (Complex.I*((u.n*(u.n*(u.n*((1:ℤ):ℂ))))*0)) (nilSlot.val X)
      rwa [hz,mul_zero,mul_zero,zero_div]
    · change f.Has (0/(u.k^4*u.k)) (Complex.I*((u.n*(u.n*(u.n*((1:ℤ):ℂ))))*0)) (nilSlot.val X)
      rwa [hz,mul_zero,mul_zero,zero_div]
  rw [Point.jets_eq _ (by omega),show (rapid w 1 t 0 0).u = u from rfl]
  by_cases h₅ : i < 5
  · rw [changeOf,ite_eq_left h₅,hz]
    interval_cases i
    · change f.Has (u.k/u.k) ((1:ℤ):ℂ) 0
      rw [div_self u.nk,Int.cast_one]
      simpa using f.const 1
    · change f.Has (jetVars u.d u.s 1*u.k) ((1:ℤ):ℂ) 0
      rw [show jetVars u.d u.s 1 = u.k⁻¹ from jet_k_inv u.hr u.hs,inv_mul_cancel₀ u.nk,Int.cast_one]
      simpa using f.const 1
    · rw [jet_n]; exact f.const _
    · have he : jetVars u.d u.s 3 = c (u.n⁻¹) := by
        change Pressure.taylorAt (fun _ => u.d.profiles.n⁻¹) _ = _
        rw [taylor_const,Complex.ofReal_inv]; rfl
      rw [he]; exact f.const _
    · change f.Has u.x (((-1:ℤ):ℂ)*(Complex.I*u.n*((1:ℚ):ℂ))) 0
      simpa using h.tilt
  rw [changeOf,ite_eq_right h₅]
  by_cases h₁₂ : i < 12
  · have he := jet_p u.d u.s (i-5) (by omega)
    rw [show 5+(i-5) = i by omega] at he
    rw [show z.divide i = id by funext y; unfold Point.divide; split_ifs <;> first | rfl | omega,
      id_eq,he,← Tilt.taylor_iter,Chart.src,ite_eq_left h₁₂,ite_eq_left h₁₂,Form.val,Cap.raised_val]
    have hp := h.rate.add h.tilt
    rw [← u.pn,add_zero] at hp
    have hv := hp.iter u.state.2.2.2.2.1 h.rate (i-5)
    by_cases hi' : i = 5
    · subst i
      rw [ite_eq_left (by decide)] at hv
      change f.Has _ (Complex.I*u.n*((w.index u.k:ℂ)+((-1:ℤ):ℂ)*((1:ℚ):ℂ))) _
      rw [show Complex.I*u.n*((w.index u.k:ℂ)+((-1:ℤ):ℂ)*((1:ℚ):ℂ)) =
          EndPlace.rate u (w.index u.k) + -Complex.I*u.n by
        simp only [EndPlace.rate,Rat.cast_one,Int.cast_neg,Int.cast_one]; ring]
      exact hv
    rw [ite_eq_right (by omega)] at hv
    have hs : Cap.Boundary.src i = nilSlot := by unfold Cap.Boundary.src; split_ifs <;> first | rfl | omega
    rw [hs,hz]
    exact hv
  rw [ite_eq_right h₁₂]
  by_cases h₁₉ : i < 19
  · have he := jet_Y u.d u.s (i-12) (by omega)
    rw [show 12+(i-12) = i by omega] at he
    rw [Point.divide,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right h₁₂,ite_eq_left h₁₉,
      he,← Tilt.taylor_iter,Chart.src,ite_eq_right h₁₂,ite_eq_left h₁₉,Chart.spin,Form.val,Cap.raised_val,
      ite_eq_left h₁₉,resp]
    exact h.spin.spin h.rate (i-12)
  rw [ite_eq_right h₁₉]
  by_cases h₂₅ : 25 ≤ i
  · have hh : jetVars u.d u.s i = c (X i) := by interval_cases i <;> exact taylor_const _ _
    have hs : Chart.fast.src i = .v i := by unfold Chart.src; split_ifs <;> first | rfl | omega
    rw [show z.divide i = id by funext y; unfold Point.divide; split_ifs <;> first | rfl | omega,
      id_eq,hh,hs,ite_eq_right (by omega),ite_eq_right (by omega),hz]
    exact f.const _
  obtain ⟨h₀,h₁⟩ := inactive_zero u.hr u.hs (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) h.base.absent
  have ht : f.Has 0 0 0 := by simpa using f.const 0
  rcases (show i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 by omega) with rfl | rfl | rfl | rfl
  · change f.Has _ (Complex.I*(u.n*((1:ℤ):ℂ)*0)) (Complex.I*u.n*x)
    rw [mul_zero,mul_zero]
    exact h.hcos
  · change f.Has _ (u.n*((1:ℤ):ℂ)*0) (u.n*x)
    rw [mul_zero]
    exact h.hsin
  · change f.Has (u.cosMode 2 2/(u.K*u.k)) (Complex.I*(u.n*(u.n*((1:ℤ):ℂ))*0)) (nilSlot.val X)
    rwa [cosMode,h₀,mul_zero,mul_zero,hz,zero_div]
  · change f.Has (u.sinMode 2 2/(u.K*u.k)) (u.n*(u.n*((1:ℤ):ℂ))*0) (nilSlot.val X)
    rwa [sinMode,h₁,mul_zero,hz,zero_div]

theorem input : Layer.Input f.window (env f t a b x) p mid.wt (rapid w 1 t 0 0).jets := by
  refine ⟨f.pole,rfl,?_⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
  erw [embed _ _ h₁,embed _ _ h₂]
  exact h.slot i hi

end Fit

end

end QS.ClockCurve.Curve.Rates.SlowCase.Linear
