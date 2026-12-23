module

public import QS.Lib.ClockUnitPlaceSigned
public import QS.Lib.ClockCurveExclusionCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Ordinary values of the undifferentiated profiles and transported pairs. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock IntermediateField

noncomputable section

variable {u : Curve} {v : Place} {x y s r : Ser} {a b μ : ℂ}

open Pressure PressureRowModel
open scoped ComplexConjugate

theorem mode_reg (hz : v.o u.z = 0) {l m : ℕ} (hl : l ≤ 4) (hm : TransportPairs.slot l m) :
    u.cosMode l m ∈ v.reg ∧ u.sinMode l m ∈ v.reg := by
  have hh : u.cosMode l m + c Complex.I*u.sinMode l m ∈ v.reg := by
    rw [u.plus hl hm]
    exact v.reg.mul_mem (v.const _) (v.reg.pow_mem (v.mem.mpr (OrdGe.of_eq hz)) _)
  have hg : u.cosMode l m - c Complex.I*u.sinMode l m ∈ v.reg := by
    rw [u.minus hl hm]
    exact v.reg.mul_mem (v.const _) (v.reg.pow_mem (v.inv_mem hz.le) _)
  have hi := two_ne
  have hj : c Complex.I ≠ 0 := (map_ne_zero c).mpr Complex.I_ne_zero
  constructor
  · convert v.div_const (v.reg.add_mem hh hg) 2 using 1
    rw [map_ofNat]
    field_simp
    ring
  · convert v.div_const (v.reg.sub_mem hh hg) (2*Complex.I) using 1
    rw [map_mul,map_ofNat]
    field_simp
    ring

theorem mode_info (hz : v.o u.z = 0) {l m : ℕ} (hl : l ≤ 4) (hm : TransportPairs.slot l m) :
    (u.cosMode l m ∈ u.E ∧ u.cosMode l m ∈ v.reg ∧ derivative ℂ (u.cosMode l m) ∈ v.reg) ∧
    (u.sinMode l m ∈ u.E ∧ u.sinMode l m ∈ v.reg ∧ derivative ℂ (u.sinMode l m) ∈ v.reg) := by
  obtain ⟨hc,hs⟩ := mode_reg hz hl hm
  obtain ⟨ha,hb⟩ := u.modes hl hm
  obtain ⟨hda,hdb⟩ := oscillator_D u.hr u.hs hl hm
  refine ⟨⟨ha,hc,?_⟩,hb,hs,?_⟩
  · rw [cosMode,hda]
    exact v.reg.mul_mem (v.reg.neg_mem (v.const _)) hs
  · rw [sinMode,hdb]
    exact v.reg.mul_mem (v.const _) hc

theorem osc_info (hz : v.o u.z = 0) {i : ℕ} (hi : 19 ≤ i) (hj : i < 25) :
    jetVars u.d u.s i ∈ u.E ∧ jetVars u.d u.s i ∈ v.reg ∧
      derivative ℂ (jetVars u.d u.s i) ∈ v.reg := by
  have h₁ := mode_info hz (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)
  have h₂ := mode_info hz (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)
  interval_cases i
  · exact h₁.1
  · exact h₁.2
  · exact h₂.1
  · exact h₂.2
  · exact (mode_info hz (by decide : 3 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 1)).1
  · exact (mode_info hz (by decide : 3 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 3)).1

structure Sample (u : Curve) (v : Place) extends Chart u v where
  hk : v.o u.k = 0
  k : ℂ
  kv : At v u.k k
  wave : ℕ → ℂ
  mode : ∀ i, 19 ≤ i → i < 25 → At v (jetVars u.d u.s i) (wave i)

theorem sample (w : Chart u v) (hk : v.o u.k = 0) : Nonempty (Sample u v) := by
  obtain ⟨k,hk₀⟩ := w.residue u.state.1 (v.mem.mpr (OrdGe.of_eq hk))
  have he (i : ℕ) : ∃ a : ℂ, 19 ≤ i → i < 25 → At v (jetVars u.d u.s i) a := by
    by_cases h : 19 ≤ i ∧ i < 25
    · obtain ⟨hm,hr,_⟩ := osc_info w.hz h.1 h.2
      obtain ⟨a,ha⟩ := w.residue hm hr
      exact ⟨a,fun _ _ => ha⟩
    exact ⟨0,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose wave hw using he
  exact ⟨⟨w,hk,k,hk₀,wave,hw⟩⟩

namespace Sample

variable (w : Sample u v)

theorem nk : w.k ≠ 0 := w.kv.ne u.nk w.hk
theorem kn : w.k^2 ≠ 0 := pow_ne_zero 2 w.nk
theorem Kv : At v u.K (w.k^2) := w.kv.pow _
theorem ce : At v (u.cosMode 1 1) (w.wave 19) := w.mode 19 le_rfl (by decide)
theorem se : At v (u.sinMode 1 1) (w.wave 20) := w.mode 20 (by decide) (by decide)

theorem active (hc : w.wave 19 ≠ 0) : u.present 1 1 := by
  by_contra ha
  have hh := (inactive_zero u.hr u.hs (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) ha).1
  have he := w.ce
  rw [cosMode,hh] at he
  exact hc (he.eq (At.zero.mpr (Or.inl rfl)))

def base (j : ℂ) (i : ℕ) : ℂ :=
  if i = 0 then w.k else if i = 1 then w.k⁻¹ else if i = 2 then u.n else
  if i = 3 then u.n⁻¹ else if i < 25 then w.wave i else
  if i < 39 then vars u.d i u.s else j

theorem param {i : ℕ} (hi : 25 ≤ i) (hj : i < 39) :
    jetVars u.d u.s i = c (vars u.d i u.s) := by
  interval_cases i <;> exact taylor_const _ _

theorem base_at (j : ℂ) (y : Ser) {i : ℕ} (hi : i < 4 ∨ 19 ≤ i ∧ i < 40) :
    At v (values u j y i) (w.base j i) := by
  rcases hi with h | ⟨h₁,h₂⟩
  · interval_cases i
    · exact w.kv
    · change At v (jetVars u.d u.s 1) w.k⁻¹
      rw [jet_k_inv u.hr u.hs]
      exact w.kv.inv w.nk
    · change At v (jetVars u.d u.s 2) u.n
      rw [jet_n]
      exact At.fixed _ _
    · change At v (jetVars u.d u.s 3) u.n⁻¹
      rw [jet_n_inv,← map_inv₀]
      exact At.fixed _ _
  rw [values,ite_eq_right (by omega : ¬(12 ≤ i ∧ i < 19))]
  unfold base
  split_ifs <;> first | omega | exact w.mode i h₁ (by omega) |
    (rw [param (by omega) (by omega)]; exact At.fixed _ _) |
    (exact At.fixed _ _)

end Sample

end

end QS.ClockCurve.Curve.UnitPlace
