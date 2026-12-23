module

public import QS.Lib.ClockUnitPlaceVariation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The two-term input for the signed rows. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock IntermediateField

noncomputable section

variable {u : Curve} {v : Place} {x y s r : Ser} {a b μ : ℂ}

open Form Pressure PressureRowModel

def point (w : Sample u v) (j U V : ℂ) (m : ℚ) (z : ℕ → ℂ) (i : ℕ) :=
  if i = 5 then U else if i = 6 then V else if i = 7 then (m:ℂ) else
  if 50 ≤ i then z (i-30) else w.base j i

namespace Variation

variable {j U V : ℂ} {m : ℚ} {w : Sample u v} {keep : Bool} (h : Variation w j r m keep)
    (z : ℕ → ℂ)

include h

theorem speed_eq : (Lift.speed keep).val (point w j U V m z) = m := by
  cases keep
  · rfl
  · rw [h.select rfl]
    change ((1:ℤ):ℂ) = ((1:ℚ):ℂ)
    simp

theorem spin_eq (i : ℕ) : (Lift.spin keep i).val (point w j U V m z) = jet 1 (-1-m) V i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Lift.spin,Form.val,ih,jet]
    by_cases he : i = 1
    · simp [he,Form.val,h.speed_eq z]
      ring
    · rw [ite_eq_right he,Form.val,Form.val,Form.val,Form.val,h.speed_eq z]
      push_cast
      ring

theorem pjet (hk : First v r u.k w.k (w.k*U)) (i : ℕ) :
    First v r ((derivative ℂ)^[i] u.p * (S u)^(i+1)) (i.factorial:ℂ)
      ((Lift.tilt keep i).val (point w j U V m z)) := by
  induction i with
  | zero =>
    simp only [Lift.tilt,prod,Form.val,h.speed_eq z,Function.iterate_zero_apply,
      Nat.factorial_zero,Nat.cast_one,zero_add,pow_one,Int.cast_neg,Int.cast_one]
    convert h.p0 hk using 1
    change -1*((m:ℂ)*U) = _
    ring
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    convert h.succ (iter_mem u.state.2.2.2.2.1 i) i ih using 1
    · simp [Nat.factorial_succ]
    · have he : Lift.slope.val (point w j U V m z) = 2*j*u.n*(w.k⁻¹)^2 := by
        simp only [Lift.slope,prod,Form.sq,Form.val]
        push_cast
        change 2*(j*(u.n*(w.k⁻¹*w.k⁻¹))) = _
        ring
      rw [Lift.tilt]
      have hs := h.speed_eq (U:=U) (V:=V) z
      cases keep <;> simp only [Bool.false_eq_true,ite_true,ite_false,prod,Form.val,hs,he,
        Nat.factorial_succ] <;> push_cast <;> ring


theorem modes : ∃ Z : ℕ → ℂ, ∀ i, 19 ≤ i → i < 25 →
    First v r (jetVars u.d u.s i) (w.wave i)
      (if keep then (if i = 19 then u.n*w.wave 20 else Z i) else 0) := by
  have he (i : ℕ) : ∃ B : ℂ, 19 ≤ i → i < 25 →
      First v r (jetVars u.d u.s i) (w.wave i)
        (if keep then (if i = 19 then u.n*w.wave 20 else B) else 0) := by
    by_cases hi : 19 ≤ i ∧ i < 25
    · obtain ⟨hx,_,hd⟩ := osc_info w.hz hi.1 hi.2
      by_cases hj : i = 19
      · subst i
        have hg : At v (derivative ℂ (u.cosMode 1 1)) (-(u.n*w.wave 20)) := by
          rw [cosMode,(oscillator_D u.hr u.hs (by decide : 1 ≤ 4)
            (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)).1,
            Nat.cast_one,one_mul]
          rw [← neg_mul]
          exact (At.fixed v u.n).neg.mul w.se
        refine ⟨0,fun _ _ => ?_⟩
        rw [ite_eq_left rfl,← neg_neg (u.n*w.wave 20)]
        exact h.wave hx w.ce hg
      obtain ⟨a,ha⟩ := w.toChart.residue (u.E_closed _ hx) hd
      exact ⟨-a,fun _ _ => by rw [ite_eq_right hj]; exact h.wave hx (w.mode i hi.1 hi.2) ha⟩
    exact ⟨0,fun h₁ h₂ => (hi ⟨h₁,h₂⟩).elim⟩
  choose Z hZ using he
  exact ⟨Z,hZ⟩

theorem input (hk : First v r u.k w.k (w.k*U)) (hq : At v (component u j / S u / r) V) :
    ∃ Z, Input h.step.window (point w j U V m Z) (Lift.data keep) Face.edge.R
      (values u j (component u j)) := by
  obtain ⟨Z,hZ⟩ := h.modes
  refine ⟨Z,slots_of (Lift.slots keep) ?_ ?_ ?_ ?_⟩
  · change First v r (u.x * (primary h.ns).atG (.plain 1)) ((1:ℤ):ℂ) ((0:ℤ):ℂ)
    rw [once,Int.cast_one,Int.cast_zero]
    change First v r (u.x * u.x⁻¹) 1 0
    simpa only [map_one,mul_inv_cancel₀ h.nx] using First.fixed v r 1
  · intro i _
    change First v r (_ * ((primary h.ns).atG (.plain 1) * (S u)^i))
      ((i.factorial:ℤ):ℂ) _
    rw [once,Int.cast_natCast]
    rw [show (primary h.ns).t = S u from rfl,← pow_succ']
    exact h.pjet Z hk i
  · intro i _
    change First v r (_ * ((primary h.ns).atG (.plain (-1)) * (S u)^i)) ((0:ℤ):ℂ)
      ((Lift.spin keep i).val (point w j U V m Z))
    rw [rev,Int.cast_zero,h.spin_eq Z]
    exact h.qjet hq i
  · intro i hi
    change First v r _ (point w j U V m Z i) ((Lift.param keep i).val (point w j U V m Z))
    rcases hi with hi | ⟨hi,hj⟩
    · interval_cases i
      · exact hk
      · change First v r (jetVars u.d u.s 1) w.k⁻¹ (((-1:ℤ):ℂ)*(w.k⁻¹ * U))
        rw [jet_k_inv u.hr u.hs,Int.cast_neg,Int.cast_one,neg_one_mul,← neg_mul]
        exact h.k_low hk
      · simp [Lift.param]
        change First v r (jetVars u.d u.s 2) u.n ((0:ℤ):ℂ)
        rw [jet_n,Int.cast_zero]
        exact First.fixed _ _ _
      · simp [Lift.param]
        change First v r (jetVars u.d u.s 3) u.n⁻¹ ((0:ℤ):ℂ)
        rw [jet_n_inv,← map_inv₀,Int.cast_zero]
        exact First.fixed _ _ _
    have hb : point w j U V m Z i = w.base j i := by
      unfold point
      split_ifs <;> first | rfl | omega
    rw [hb,values,ite_eq_right (by omega : ¬(12 ≤ i ∧ i < 19)),Lift.param,
      ite_eq_right (by omega : i ≠ 0),ite_eq_right (by omega : i ≠ 1)]
    by_cases hl : i < 25
    · rw [ite_eq_left (by omega : i < 39)]
      have hm : w.base j i = w.wave i := by
        unfold Sample.base
        split_ifs <;> first | rfl | omega
      rw [hm]
      convert hZ i hi hl using 1
      cases keep
      · simp only [Bool.false_eq_true,false_and,ite_false,Form.val,Int.cast_zero]
      by_cases h₁₉ : i = 19
      · rw [ite_eq_left ⟨rfl,h₁₉⟩,ite_eq_left rfl,ite_eq_left h₁₉]
        rfl
      rw [ite_eq_right (fun h => h₁₉ h.2),ite_eq_left ⟨rfl,by omega,hl⟩,ite_eq_left rfl,
        ite_eq_right h₁₉]
      change point w j U V m Z (i+30) = Z i
      unfold point
      split_ifs <;> first | omega | rw [Nat.add_sub_cancel]
    rw [ite_eq_right (by omega : ¬(keep = true ∧ i = 19)),
      ite_eq_right (by omega : ¬(keep = true ∧ 20 ≤ i ∧ i < 25)),Form.val,Int.cast_zero]
    rw [Sample.base,ite_eq_right (by omega : i ≠ 0),ite_eq_right (by omega : i ≠ 1),
      ite_eq_right (by omega : i ≠ 2),ite_eq_right (by omega : i ≠ 3),ite_eq_right hl]
    by_cases h₃₉ : i < 39
    · rw [ite_eq_left h₃₉,ite_eq_left h₃₉,Sample.param (by omega) h₃₉]
      exact First.fixed _ _ _
    rw [ite_eq_right h₃₉,ite_eq_right h₃₉,ite_eq_left (show i = 39 by omega)]
    exact First.fixed _ _ _

end Variation

end

end QS.ClockCurve.Curve.UnitPlace
