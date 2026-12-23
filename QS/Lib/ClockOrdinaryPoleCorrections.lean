module

public import QS.Lib.ClockOrdinaryPoleIndicialRoots
public import QS.Lib.ClockOrdinaryPoleIndicialCheck
public import QS.Lib.ClockOrdinaryPoleIntegerRows
public import QS.Lib.ClockOrdinaryPoleIntegerCheck
public import QS.Lib.ClockOrdinaryPoleTable
public import QS.Lib.ClockOrdinaryPoleDivergent
public import QS.Lib.ClockOrdinaryPoleDivergentCheck
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite comparisons after the leading balances.
All local residues may be complex. The profile parameters are real. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

variable {u : Curve} {v : Place} {r y a : ℂ}

open Series

theorem near_tilt {x : ℂ} (h : Middle u v x r y) : Near v (u.x/u.k) (x*r) := by
  have hh := Near.mul (Chart.X h) (Chart.R h)
  rw [div_mul_div_cancel₀ (nP u)] at hh
  exact hh

theorem fast_approx (h : Middle u v 0 r 0) (hr : r^2 = -1/4) :
    Nonempty (Approx (Chart.toOrdinaryPole h) 0 r 0 3) := by
  have hn : r ≠ 0 := by intro hz; norm_num [hz] at hr
  have hx := near_tilt h
  rw [zero_mul] at hx
  exact approximate _ hx (Chart.R h) (Chart.Y h) hn (Indicial.fast hr Indicial.fast_verified)

/-- N at orders one and two, Q at two, and Riccati at two. The first equation is read after the N₂
test. In 1/k the quadratic coefficient of x/k is 2 r n². -/
theorem fast_second (h : Middle u v 0 r 0) (hr : r^2 = -1/4) :
    ∃ a : ℂ, FastTerms u v r a ∧
      (12*u.Δ+7-u.d₀)*u.n = 12*a*u.B := by
  obtain ⟨w⟩ := fast_approx h hr
  obtain ⟨hs,he⟩ := Integral.second w hr Integral.fast_verified
  refine ⟨_,w.fast (Integral.first w hr Integral.fast_verified) rfl hs ?_,he⟩
  rw [w.fast_tilt hr,hs]
  ring

/-- Evaluate M₃ with the odd profile entries zero. -/
theorem fast_third (h : Middle u v 0 r 0) (hr : r^2 = -1/4)
    (hb : u.B = 0) (hc : u.C₂₁ = 0) (hd : u.d₀ = 12*u.Δ+7) :
    u.C₀ = -u.d₀^2/120 - u.d₀/10 + 13/40 := by
  obtain ⟨w⟩ := fast_approx h hr
  exact Integral.third w hr Integral.fast_verified hb hc hd

/-- Eliminate both first oscillators directly between M and N.
This uses no information from infinity. -/
theorem linear_first (h : LinearTilt u v r 0) (hs : slope u v = 1)
    (hr : r^2 = 5/583) (hd : u.d₀ = 8+20*(0:ℂ)^2+80*r^2) :
    u.B = 0 ∧ LinearTerms u v r := by
  have hn : r ≠ 0 := by intro hz; norm_num [hz] at hr
  have hx := near_tilt h
  rw [hs,Rat.cast_one,one_mul] at hx
  have hd' : u.d₀ = 8+80*r^2 := by rw [hd]; ring
  have hd'' : u.d₀ = 8+400/583 := by rw [hd',hr]; norm_num
  obtain ⟨w⟩ := approximate (Chart.toOrdinaryPole h) hx (Chart.R h) (Chart.Y h) hn
    (Indicial.linear hr hd'' Indicial.linear_verified)
  exact Integral.bounded w hr hd' h.pi Integral.linear_verified

/-- Use the two extra M coefficients. The logarithmic profile suffices without nonvanishing
assumptions on any amplitude. -/
theorem divergent_false {t L : ℂ} (h : LinearTilt u v r y) (hs : slope u v = 1)
    (hr : r^2 = -3711/57904) (hy : y^2 = 29/16 - 4*r^2)
    (hd : u.d₀ = 177/4) (hf : u.Coeff t L) : False := by
  have hx := near_tilt h
  rw [hs,Rat.cast_one,one_mul] at hx
  have hy' : y^2 = 119795/57904 := by rw [hy,hr]; norm_num
  exact Divergent.exclude (Chart.toOrdinaryPole h) hx (Chart.R h) (Chart.Y h)
    hr hy' hd h.pi hf Divergent.frac_verified Divergent.verified

theorem fast_real (g : FastTerms u v r a)
    (he : (12*u.Δ+7-u.d₀)*u.n = 12*a*u.B) : u.B = 0 ∧ u.d₀ = 12*u.Δ+7 := by
  have hh : (12*u.Δ+7-u.d₀)^2 + 72*u.B^2 = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 u.nn)
    rw [add_mul,← mul_pow,he,zero_mul]
    linear_combination 144*u.B^2*g.sq
  let d : ℝ := 12*(u.d.profiles.b 0 2 - u.d.profiles.b 2 0)+7 -
    (2-4*u.d.profiles.b 2 0+2*u.d.profiles.b 0 2-u.d.profiles.pp)
  have hz : d^2 + 72*(u.d.profiles.b 1 1)^2 = 0 := by
    apply Complex.ofReal_injective
    unfold d
    push_cast
    exact hh
  have hb : u.B = 0 := Complex.ofReal_eq_zero.mpr (by nlinarith [sq_nonneg d])
  rw [hb,mul_zero] at he
  exact ⟨hb,(sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right u.nn)).symm⟩

end

end QS.ClockCurve.Curve.OrdinaryPole
