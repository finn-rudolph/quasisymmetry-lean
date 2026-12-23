module

public import QS.Lib.ClockOrdinaryPoleSignedCode
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Put the actual signed jets into the weighted comparison. This
uses the substitution q = p − jY before taking the limit. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Signed

open UnitPlace (component component_mem)

structure State (u : Curve) (v : Place) (x y j : ℂ) : Prop where
  chart : Steep u v x y
  root : j^2 = -1
  low : v.small (component u j / u.P)

structure Scale (u : Curve) (v : Place) (x y j : ℂ) (T : Ser) (s k a : ℂ) : Prop extends
    State u v x y j where
  nz : T ≠ 0
  mem : T ∈ u.E
  lowT : v.small (T/u.P)
  ratio : Near v (u.k^2/(u.P*T)) k
  amp : Near v (component u j/T) s
  order : (rate u v T:ℂ) = a

variable {u : Curve} {v : Place} {x y j s k a : ℂ} {T : Ser}

theorem sign (h : Steep u v x y) : ∃ j, State u v x y j := by
  have hn : 1+x ≠ 0 := by
    rcases (Chart.toOrdinaryPole h).residue_x (Chart.X h) with he|he
    · change x = 0 at he
      simp [he]
    change x = _ at he
    rw [he]
    exact_mod_cast (show 1+slope u v ≠ 0 by linarith [Steep.gt h])
  have hy : y ≠ 0 := by
    intro hy
    have hh := Steep.cancelled h
    rw [hy,zero_pow (by decide : 2 ≠ 0),eq_comm,neg_eq_zero] at hh
    exact pow_ne_zero 2 hn hh
  let j := (1+x)/y
  have hj : j^2 = -1 := by
    unfold j
    rw [div_pow,div_eq_iff (pow_ne_zero _ hy),Steep.cancelled h]
    ring
  have hv : Near v (u.p/u.P) (1+x) := Chart.p h
  have ht := hv.sub ((Near.const v j).mul (show Near v (u.Y/u.P) y from Chart.Y h))
  rw [← mul_div_assoc,← sub_div,show j*y = 1+x from div_mul_cancel₀ _ hy,sub_self] at ht
  exact ⟨j,h,hj,Near.zero.mp ht⟩

namespace Scale

variable (h : Scale u v x y j T s k a)

def frame (h : Scale u v x y j T s k a) : Frame := ⟨u.k,u.P,T,u.nk,nP u,h.nz⟩

def env (u : Curve) (v : Place) (x j s k a : ℂ) (Z : ℕ → ℂ) :=
  (Values.mk j k 0 x 1 s a (slope u v)).env u Z

include h

theorem input (Z : ℕ → ℂ) (hz : ∀ i, 19 ≤ i → i < 39 → Near v (jetVars u.d u.s i) (Z i)) :
    Input v h.frame (UnitPlace.values u j (component u j)) (env u v x j s k a Z)
      (slot Row.x Code.a) Row.k := by
  have g : Chart u v u.P u.P (highSpeed (slope u v) x y) := h.chart
  refine ⟨v.small_inv g.pole,Near.zero.mp g.K,h.lowT,h.ratio,?_⟩
  intro i hi
  rw [scaled]
  by_cases h₀ : i < 5
  · rw [UnitPlace.values,ite_eq_right (by omega),ite_eq_left (by omega : i < 39),deg,
      ite_eq_right (by omega)]
    interval_cases i
    · change Near v (u.k/h.frame.unit (1,0,0)) ((1:ℤ):ℂ)
      simpa only [frame,Frame.unit,zpow_one,zpow_zero,mul_one,div_self u.nk,Int.cast_one] using one v
    · rw [jet_k_inv u.hr u.hs]
      change Near v (u.k⁻¹/h.frame.unit (-1,0,0)) ((1:ℤ):ℂ)
      simpa only [frame,Frame.unit,zpow_one,zpow_zero,zpow_neg,mul_one,
        div_self (inv_ne_zero u.nk),Int.cast_one] using one v
    · rw [jet_n,show degree 2 = 0 from rfl,Frame.unit_zero,div_one]
      exact Near.const v u.n
    · have he : jetVars u.d u.s 3 = c u.n⁻¹ := by
        change Pressure.taylorAt (fun _ => u.d.profiles.n⁻¹) _ = _
        rw [taylor_const,Complex.ofReal_inv]
        rfl
      rw [he,show degree 3 = 0 from rfl,Frame.unit_zero,div_one]
      exact Near.const v u.n⁻¹
    · rw [show degree 4 = (0,1,0) from rfl,Frame.unit,zpow_zero,zpow_one,zpow_zero,one_mul,mul_one]
      exact g.X
  by_cases h₁ : i < 12
  · have he := jet_p u.d u.s (i-5) (by omega)
    rw [show 5+(i-5) = i by omega] at he
    have hh := g.iter u.state.2.2.2.2.1 (P_mem u) (nP u) (P_mem u) (nP u)
      (self v (nP u)) (show Near v (u.p/u.P) (1+x) from g.p) (i-5)
    rw [mul_one,mul_comm u.P] at hh
    rw [UnitPlace.values,ite_eq_right (by omega),ite_eq_left (by omega : i < 39),
      he,← Tilt.taylor_iter,show deg i = ((0,((i-5:ℕ):ℤ)+1,0) : Degree) by
        unfold deg degree; split_ifs <;> first | rfl | omega,
      Frame.unit,zpow_zero,zpow_add₀ h.frame.na,zpow_one,zpow_natCast,zpow_zero,one_mul,mul_one,
      slot,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left h₁,Form.val,Form.val,Form.val,Int.cast_one,Code.jump_val]
    exact hh
  have iter (l : ℕ) : Near v ((derivative ℂ)^[l] (component u j)/(u.P^l*T))
      (s*rising a (slope u v) l) := by
    have hh := g.iter (component_mem u j) h.mem h.nz (P_mem u) (nP u)
      (self v (nP u)) h.amp l
    simp only [mul_one,h.order] at hh
    rw [mul_comm _ T]
    exact hh
  by_cases h₂ : i < 19
  · rw [UnitPlace.values,ite_eq_left (by omega : 12 ≤ i ∧ i < 19),
      show deg i = ((0,((i-12:ℕ):ℤ),1) : Degree) by
        unfold deg degree; split_ifs <;> first | rfl | omega,
      Frame.unit,zpow_zero,zpow_natCast,zpow_one,one_mul,slot,
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right h₁,ite_eq_left h₂,Form.val,Code.jump_val]
    exact iter _
  rw [UnitPlace.values,ite_eq_right (by omega : ¬(12 ≤ i ∧ i < 19)),slot,ite_eq_right (by omega : ¬i < 2),
    ite_eq_right (by omega : ¬i < 4),ite_eq_right (by omega : i ≠ 4),ite_eq_right h₁,ite_eq_right h₂]
  by_cases h₃ : i < 40
  · rw [ite_eq_left h₃,show deg i = 0 by unfold deg degree; split_ifs <;> first | rfl | omega,
      Frame.unit_zero,div_one,Form.val]
    by_cases hj : i < 39
    · rw [ite_eq_left hj,env,Values.env,ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_left hj]
      exact hz _ (by omega) hj
    have : i = 39 := by omega
    subst i
    exact Near.const v j
  rw [ite_eq_right h₃,ite_eq_right (by omega : ¬i < 39),ite_eq_right (by omega : i ≠ 39),
    deg,ite_eq_left (by omega),Frame.unit,zpow_zero,zpow_natCast,zpow_one,one_mul,
    Form.val,Code.jump_val]
  exact iter _

end Scale
end Signed
end

end QS.ClockCurve.Curve.OrdinaryPole
