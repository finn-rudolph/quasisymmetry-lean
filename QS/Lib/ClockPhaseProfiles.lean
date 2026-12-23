module

public import QS.Lib.ClockPhaseSubstitution
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! All auxiliary slots stay regular when z is a unit. Retain their
actual residues, even though the face checks remove the oscillators. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}
open Pressure

theorem At.mode (ha : At u v a) {l m : ℕ} (hl : l ≤ 4) (hm : TransportPairs.slot l m) :
    (∃ x, Near v (u.cosMode l m) x) ∧ (∃ y, Near v (u.sinMode l m) y) := by
  have hp := v.reg.mul_mem (v.const (2 * u.amp l m)) (v.reg.pow_mem ha.z.reg m)
  have hn := v.reg.mul_mem (v.const (2 * conj (u.amp l m)))
    (v.reg.pow_mem (v.inv_mem ha.ord.le) m)
  rw [← u.plus hl hm] at hp
  rw [← u.minus hl hm] at hn
  obtain ⟨hx,hy⟩ := u.pair_mem hl hm
  constructor
  · apply ha.residue hx
    simpa only [add_add_sub_cancel,map_ofNat,← two_mul,mul_div_cancel_left₀ _ two_ne] using
      v.div_const (v.reg.add_mem hp hn) 2
  apply ha.residue hy
  have he := v.div_const (v.reg.sub_mem hp hn) (2*Complex.I)
  rw [map_mul,map_ofNat,show u.cosMode l m + c Complex.I*u.sinMode l m -
    (u.cosMode l m - c Complex.I*u.sinMode l m) = 2*c Complex.I*u.sinMode l m by ring,
    mul_div_cancel_left₀ _ (mul_ne_zero two_ne ((map_ne_zero c).mpr Complex.I_ne_zero))] at he
  exact he

def profile (u : Curve) (y : ℕ → ℂ) (i : ℕ) : ℂ :=
  if i < 39 then (PressureRowModel.vars u.d i u.s : ℂ) else y i

theorem profile_n (u : Curve) (y : ℕ → ℂ) :
    profile u y 2 * profile u y 3 = 1 := by
  change u.n * ((u.d.profiles.n⁻¹ : ℝ) : ℂ) = _
  rw [Complex.ofReal_inv]
  exact mul_inv_cancel₀ u.nn

theorem constants (u : Curve) (y : ℕ → ℂ) (i : ℕ) (hl : 25 ≤ i) (hh : i < 39) :
    jetVars u.d u.s i = c (profile u y i) := by
  rw [profile,ite_eq_left hh]
  interval_cases i <;> exact taylor_const _ _

theorem profile_limits (ha : At u v a) (j : ℂ) :
    ∃ y, ∀ i, 25 ≤ i → Near v (data u j i) (profile u y i) := by
  have h (i : ℕ) : ∃ x, 39 ≤ i → Near v (data u j i) x := by
    by_cases hh : i < 39
    · exact ⟨0,fun h => (hh.not_ge h).elim⟩
    by_cases hl : i < 45
    · have h₁ := ha.mode (l := 1) (m := 1) (by decide) (by unfold TransportPairs.slot; decide)
      have h₂ := ha.mode (l := 2) (m := 2) (by decide) (by unfold TransportPairs.slot; decide)
      have h₃ := ha.mode (l := 3) (m := 1) (by decide) (by unfold TransportPairs.slot; decide)
      have h₄ := ha.mode (l := 3) (m := 3) (by decide) (by unfold TransportPairs.slot; decide)
      replace hh : 39 ≤ i := by omega
      suffices ∃ x, Near v (data u j i) x by
        obtain ⟨x,hx⟩ := this
        exact ⟨x,fun _ => hx⟩
      interval_cases i
      · exact h₁.1
      · exact h₁.2
      · exact h₂.1
      · exact h₂.2
      · exact h₃.1
      · exact h₄.1
    refine ⟨0,fun _ => ?_⟩
    rw [data,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right hh,ite_eq_right hl]
    obtain ⟨n,he⟩ := Nat.exists_eq_add_of_le (show 39 ≤ i-6 by omega)
    rw [he,Nat.add_comm]
    have hz : jetVars u.d u.s (n+39) = c 0 := by
      simp [jetVars,PressureRowModel.vars,taylor_const]
    rw [hz]
    exact Near.const _ _
  choose y hy using h
  refine ⟨y,fun i hi => ?_⟩
  by_cases hh : i < 39
  · rw [data,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left hh,constants u y i hi hh]
    exact Near.const _ _
  rw [profile,ite_eq_right hh]
  exact hy i (by omega)

end
end QS.ClockCurve.Curve.PhaseTest
