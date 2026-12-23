module

public import QS.Lib.ClockEndBalanceIndicialBase
public import QS.Lib.ClockEndBalanceIndicialTest
import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Read the variation of the jets on either orientation. The
cosine amplitudes x and v fit the actual first variation, including
the case where the earlier one of the two waves is absent. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Indicial

open ActiveClock LaurentSeries TaylorField Slice.Lift Cap.Boundary Envelope SlowCase.Linear

noncomputable section

variable {u : Curve} {w : EndPlace u} {f : Grid w} {s : ℚ} {t a b x v y : ℂ}

def env (f : Grid w) (s : ℚ) (t a b x v y : ℂ) (i : ℕ) : ℂ :=
  if i = 52 then v else if i = 50 then a else if i = 51 then b else if i = 48 then x
  else if i = 49 then w.index f.e else (rapid w s t 0 y).env i

theorem resp (j : ℕ) : (response j).val (env f s t a b x v y) =
    Fraction.response (EndPlace.rate u (w.index u.k)) f.speed t (Complex.I*u.n*a) (t*b) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [response,Fraction.response,Form.prod,Form.prod,Form.prod,Form.val,Form.val,Form.val,
      Form.val,Form.val,ih,Cap.raised_val]
    rfl

/-- Include the matched second harmonic y in the base values. -/
structure Sample (f : Grid w) (s : ℚ) (t a b x v y : ℂ) : Prop where
  fast : Fast w s t 0 y
  real_B : u.B = 0
  tilt : f.Has u.x (EndPlace.rate u (-s)) 0
  rate : f.Has u.P (EndPlace.rate u (w.index u.k)) (Complex.I*u.n*a)
  spin : f.Has (u.Y/u.k) t (t*b)
  hcos : f.Has (u.cosMode 1 1/u.K) 0 (Complex.I*u.n*x)
  hsin : f.Has (u.sinMode 1 1/u.K) 0 (u.n*x)
  vcos : f.Has (u.cosMode 2 2/(u.K*u.k)) (Complex.I*(u.n^2*y)) (Complex.I*u.n^2*(t*v))
  vsin : f.Has (u.sinMode 2 2/(u.K*u.k)) (u.n^2*y) (u.n^2*(t*v))

theorem Fit.sample (h : Fit f s t a b x v) : Sample f s t a b x v 0 :=
  ⟨h.branch.fast,h.branch.real_B,h.tilt,h.rate,h.spin,h.hcos,h.hsin,
    by simpa only [mul_zero] using h.vcos,by simpa only [mul_zero] using h.vsin⟩

namespace Sample

variable (h : Sample f s t a b x v y)
include h

/- Finite case split across the 39 jet variables of a packed row. -/
set_option maxHeartbeats 520000 in
theorem slot (i : ℕ) (hi : i < 39) :
    f.Has (Slice.scale u (mid.wt i) ((rapid w s t 0 y).jets i))
      ((Chart.fast.src i).val (env f s t a b x v y)) ((change i).val (env f s t a b x v y)) := by
  let z := rapid w s t 0 y
  let X := env f s t a b x v y
  have hz : nilSlot.val X = 0 := by simp [nilSlot,Form.val]
  have scaled (y : Ser) : Slice.scale u (mid.wt i) y = z.divide i y := by
    unfold Level.wt Point.divide
    rw [show z.H = u.k from rfl]
    change _ = if i = 0 then y/u.k else if i = 1 then y*u.k else if i < 12 then y
      else if i < 19 then y/u.k else if i < 21 then y/u.K else if i < 23 then y/(u.K*u.k)
      else if i < 25 then y/(u.k^4*u.k) else y
    split_ifs <;> simp [Slice.scale,mid,K,zpow_neg,div_eq_mul_inv] <;>
      ring_nf
    all_goals simp
  rw [scaled]
  by_cases ht : i = 23 ∨ i = 24
  · have h₀ : f.Has 0 0 0 := by simpa using f.const 0
    rcases ht with rfl|rfl
    · change f.Has (0/(u.k^4*u.k)) (Complex.I*((u.n*(u.n*(u.n*((1:ℤ):ℂ))))*0)) (nilSlot.val X)
      rwa [hz,mul_zero,mul_zero,zero_div]
    · change f.Has (0/(u.k^4*u.k)) (Complex.I*((u.n*(u.n*(u.n*((1:ℤ):ℂ))))*0)) (nilSlot.val X)
      rwa [hz,mul_zero,mul_zero,zero_div]
  rw [Point.jets_eq _ (by omega),show (rapid w s t 0 y).u = u from rfl]
  by_cases h₅ : i < 5
  · rw [change,ite_eq_right (by omega),ite_eq_right (by omega),SlowCase.Linear.changeOf,ite_eq_left h₅,hz]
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
    · change f.Has u.x (((-1:ℤ):ℂ)*(Complex.I*u.n*(s:ℂ))) 0
      simpa [EndPlace.rate] using h.tilt
  by_cases h₂₁ : i = 21
  · subst i
    change f.Has (u.cosMode 2 2/(u.K*u.k)) (Complex.I*(u.n*(u.n*((1:ℤ):ℂ))*y)) (Complex.I*(u.n*u.n*(t*v)))
    convert h.vcos using 1 <;> ring
  by_cases h₂₂ : i = 22
  · subst i
    change f.Has (u.sinMode 2 2/(u.K*u.k)) (u.n*(u.n*((1:ℤ):ℂ))*y) (u.n*u.n*(t*v))
    convert h.vsin using 1 <;> ring
  rw [change,ite_eq_right h₂₁,ite_eq_right h₂₂,SlowCase.Linear.changeOf,ite_eq_right h₅]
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
      change f.Has _ (Complex.I*u.n*((w.index u.k:ℂ)+((-1:ℤ):ℂ)*(s:ℂ))) _
      rw [show Complex.I*u.n*((w.index u.k:ℂ)+((-1:ℤ):ℂ)*(s:ℂ)) =
          EndPlace.rate u (w.index u.k) + EndPlace.rate u (-s) by
        simp only [EndPlace.rate,Rat.cast_neg,Int.cast_neg,Int.cast_one]; ring]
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
  rcases (show i = 19 ∨ i = 20 by omega) with rfl|rfl
  · change f.Has _ (Complex.I*(u.n*((1:ℤ):ℂ)*0)) (Complex.I*u.n*x)
    rw [mul_zero,mul_zero]
    exact h.hcos
  · change f.Has _ (u.n*((1:ℤ):ℂ)*0) (u.n*x)
    rw [mul_zero]
    exact h.hsin

theorem input : Layer.Input f.window (env f s t a b x v y) pair mid.wt (rapid w s t 0 y).jets := by
  refine ⟨f.pole,rfl,?_⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkedSlots i (List.mem_range.mpr hi))
  erw [embed _ _ h₁,embed _ _ h₂]
  exact h.slot i hi

end Sample

end

end QS.ClockCurve.Curve.Rates.Indicial
