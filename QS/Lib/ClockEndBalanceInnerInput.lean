module

public import QS.Lib.ClockEndBalanceInnerBase
public import QS.Lib.ClockEndBalanceInnerTest
import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The odd slots are precisely the spin jets and second pair.
Their leading residues are already the data of the interior chart.
The same chart reads the even slots in the k normalization. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Band

open ActiveClock LaurentSeries TaylorField Slice.Lift Cap.Boundary Envelope SlowCase.Linear

noncomputable section

variable {u : Curve} {w : EndPlace u} {f : Grid w} {a x j : ℂ}

def env (f : Grid w) (a x j : ℂ) (i : ℕ) : ℂ :=
  if i = 50 then a else if i = 51 then j else if i = 48 then x else if i = 49 then w.index f.e
  else (interior w 1 0 (1/4)).env i

namespace Fit

variable (h : Fit f a x j)
include h

theorem frame : Parity.Frame f (e u) (env f a x j) := ⟨h.fix.ne,h.early,h.gain⟩

/- Finite case split across the 39 jet variables of a packed row. -/
set_option maxHeartbeats 800000 in
theorem slot (i : ℕ) (hi : i < 39) :
    Parity.Fits f (e u) (env f a x j) (tag i)
      (Cap.scaled u mid.wt (interior w 1 0 (1/4)).jets i) := by
  let z := rapid w 1 0 0 0
  let X := env f a x j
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
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp good i (List.mem_range.mpr hi))
  rw [Parity.Fits]
  split
  · rename_i ho
    have ht : (12 ≤ i ∧ i < 19) ∨ i = 21 ∨ i = 22 := of_decide_eq_true ho
    intro _
    change AtValue w (Slice.scale u _ _/e u)
      (Packed.val X (asPacked (Chart.inner.src i)))
    erw [embed _ _ h₁]
    rw [scaled]
    have hi' := inner_point h.fix.base.sign h.fix.base.ny h.fix.base.pair
    have hr := Point.slots hi' i hi
    have hh (y : Ser) : z.divide i y/e u = (interior w 1 0 (1/4)).divide i y := by
      unfold Point.divide
      have hk := u.nk
      have hy := h.fix.base.ny
      rw [show z.H = u.k from rfl,show (interior w 1 0 (1/4)).H = u.Y from rfl]
      change (if i = 0 then y/u.k else if i = 1 then y*u.k else if i < 12 then y
          else if i < 19 then y/u.k else if i < 21 then y/u.K else if i < 23 then y/(u.K*u.k)
          else if i < 25 then y/(u.k^4*u.k) else y)/e u =
        if i = 0 then y/u.k else if i = 1 then y*u.k else if i < 12 then y
          else if i < 19 then y/u.Y else if i < 21 then y/u.K else if i < 23 then y/(u.K*u.Y)
          else if i < 25 then y/(u.k^4*u.Y) else y
      unfold e
      split_ifs <;> first | omega | field_simp
    rw [hh]
    rcases ht with ht|rfl|rfl
    · have hg : (Chart.inner.src i).val X = (Chart.inner.src i).val (interior w 1 0 (1/4)).env := by
        rw [Chart.src,ite_eq_right (by omega),ite_eq_left ht.2,Chart.spin,Cap.raised_val,Cap.raised_val]
        rfl
      rw [hg]
      exact hr
    · exact hr
    · exact hr
  rename_i ho
  have hno : ¬((12 ≤ i ∧ i < 19) ∨ i = 21 ∨ i = 22) := fun ht => ho (decide_eq_true ht)
  intro _
  change f.Has (Slice.scale u _ _) (Packed.val X (asPacked (Chart.inner.src i)))
    (Packed.val X (asPacked (linear i)))
  erw [embed _ _ h₁,embed _ _ h₂]
  rw [scaled]
  by_cases ht : i = 23 ∨ i = 24
  · have h₀ : f.Has 0 0 0 := by simpa using f.const 0
    rcases ht with rfl|rfl
    · change f.Has (0/(u.k^4*u.k)) (Complex.I*((u.n*(u.n*(u.n*((1:ℤ):ℂ))))*0)) (nilSlot.val X)
      rwa [hz,mul_zero,mul_zero,zero_div]
    · change f.Has (0/(u.k^4*u.k)) (Complex.I*((u.n*(u.n*(u.n*((1:ℤ):ℂ))))*0)) (nilSlot.val X)
      rwa [hz,mul_zero,mul_zero,zero_div]
  rw [Point.jets_eq _ (by omega),show (interior w 1 0 (1/4)).u = u from rfl]
  by_cases h₅ : i < 5
  · rw [linear,ite_eq_left h₅,hz]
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
  rw [linear,ite_eq_right h₅]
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
  by_cases h₂₅ : 25 ≤ i
  · have hh : jetVars u.d u.s i = c (X i) := by interval_cases i <;> exact taylor_const _ _
    have hs : Chart.inner.src i = .v i := by unfold Chart.src; split_ifs <;> first | rfl | omega
    rw [show z.divide i = id by funext y; unfold Point.divide; split_ifs <;> first | rfl | omega,
      id_eq,hh,hs,ite_eq_right (by omega),ite_eq_right (by omega),hz]
    exact f.const _
  rcases (show i = 19 ∨ i = 20 by omega) with rfl | rfl
  · change f.Has _ (Complex.I*(u.n*((1:ℤ):ℂ)*0)) (Complex.I*u.n*x)
    rw [mul_zero,mul_zero]
    exact f.lift h.hcos
  · change f.Has _ (u.n*((1:ℤ):ℂ)*0) (u.n*x)
    rw [mul_zero]
    exact f.lift h.sine

end Fit

end

end QS.ClockCurve.Curve.Rates.Band
