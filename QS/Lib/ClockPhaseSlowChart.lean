module

public import QS.Lib.ClockPhaseSlowBound
public import QS.Lib.ClockPhaseSlowLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The inverse shift t controls every input in the remainders.
The only growing slots are the shift and the logarithmic speed jets. -/

@[expose] public section

namespace QS.ClockCurve.PhaseSlow

open Pressure ActiveClock Packed Cert RowLift LaurentSeries TaylorField MomentField
open Curve Curve.PhaseTest Curve.Ramification

noncomputable section

variable {u : Curve} {j : ℂ} {a : Ser} {p : Packed}

variable {w : Place} {b r L : ℂ} {t : Ser}

theorem auxiliary (ha : At u w b) {i : ℕ} (hi : 19 ≤ i) (hl : i < 39) :
    jetVars u.d u.s i ∈ w.reg := by
  by_cases hh : 25 ≤ i
  · rw [constants u (fun _ => 0) i hh hl]
    exact w.const _
  obtain ⟨⟨_,h₁⟩,_,h₂⟩ := ha.mode (l := 1) (m := 1) (by decide)
    (by unfold TransportPairs.slot; decide)
  obtain ⟨⟨_,h₃⟩,_,h₄⟩ := ha.mode (l := 2) (m := 2) (by decide)
    (by unfold TransportPairs.slot; decide)
  obtain ⟨⟨_,h₅⟩,_⟩ := ha.mode (l := 3) (m := 1) (by decide)
    (by unfold TransportPairs.slot; decide)
  obtain ⟨⟨_,h₆⟩,_⟩ := ha.mode (l := 3) (m := 3) (by decide)
    (by unfold TransportPairs.slot; decide)
  rcases (show i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h₁.reg
  · exact h₂.reg
  · exact h₃.reg
  · exact h₄.reg
  · exact h₅.reg
  · exact h₆.reg

theorem chart (h : PhaseTest.Frame u r L) (hp : Bad u w) (hj : Signed u w j)
    (hz : w.small u.K) (hd : w.small (derivative ℂ u.K)) :
    Bounds w (u.shift j)⁻¹ (env u j) := by
  obtain ⟨b,ha⟩ := h.point hp
  have hh := shift_pole hp hz.regular hj.sq
  have ht := inv_mem (h.shift j)
  have hs := scale_small hh
  have hr := inverse_rate h hp hj
  have hk := scale_k h ha ht ⟨hs,hr.nz (by norm_num)⟩ hz hd
  intro i hi
  simp only [allowed,List.mem_append,List.mem_map,List.mem_range,List.mem_cons,List.not_mem_nil,
    or_false] at hi
  rcases hi with ((rfl|rfl|rfl)|⟨l,hl,rfl⟩)|⟨l,hl,rfl⟩
  · change ((u.shift j)⁻¹)^(-1:ℤ)*u.k ∈ _
    rwa [zpow_neg_one]
  · change ((u.shift j)⁻¹)^(0:ℤ)*jetVars u.d u.s 2 ∈ _
    rw [zpow_zero,one_mul,jet_n]
    exact w.const _
  · change ((u.shift j)⁻¹)^(0:ℤ)*jetVars u.d u.s 3 ∈ _
    rw [zpow_zero,one_mul,jet_n_inv]
    exact w.inv_const _
  · by_cases he : 19+l < 39
    · rw [env,ite_eq_left (by omega),Tilt.env,ite_eq_left he,
        show wt (19+l) = 0 by unfold wt; split_ifs <;> omega,zpow_zero,one_mul]
      exact auxiliary ha (by omega) he
    rcases (show l = 20 ∨ l = 21 by omega) with rfl|rfl
    · change ((u.shift j)⁻¹)^(0:ℤ)*c j ∈ _
      rw [zpow_zero,one_mul]; exact w.const _
    change ((u.shift j)⁻¹)^(1:ℤ)*u.shift j ∈ _
    rw [zpow_one,inv_mul_cancel₀ (scale_ne hh)]
    exact w.reg.one_mem
  by_cases he : 46+l < 52
  · rw [env,ite_eq_left he,Tilt.env,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),Nat.add_sub_cancel_left,
      show wt (46+l) = 1+(l:ℤ) by unfold wt; split_ifs <;> omega]
    exact scale_P h ha ht hs hr l
  rw [env,ite_eq_right he,show wt (46+l) = 0 by unfold wt; split_ifs <;> omega,
    zpow_zero,one_mul]
  exact scale_Z h ha hj _

end
end QS.ClockCurve.PhaseSlow
