module

public import QS.Lib.ClockUnitPlaceRegular
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Ordinary units with either or both oscillators. A genuine pole forces
the first oscillator to be present, a special profile, and G to vanish. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock IntermediateField

noncomputable section

variable {u : Curve} {v : Place} {x y s r : Ser} {a b μ : ℂ}

theorem alternatives (hc : Face.Checks) (hz : v.o u.z = 0) (hk : v.o u.k = 0) :
    (u.x ∈ v.reg ∧ u.p ∈ v.reg ∧ u.Y ∈ v.reg) ∨ ∃ (w : Sample u v) (j : ℂ), Tuned w j := by
  by_cases h : u.x ∈ v.reg ∧ u.p ∈ v.reg ∧ u.Y ∈ v.reg
  · exact Or.inl h
  have hw : Nonempty (Chart u v) := by
    by_cases hx : u.x ∈ v.reg
    · by_cases hp : u.p ∈ v.reg
      · exact make hz u.state.2.2.2.2.2 (fun hy => h ⟨hx,hp,hy⟩)
      exact make hz u.state.2.2.2.2.1 hp
    exact make hz u.state.2.2.2.1 hx
  obtain ⟨w⟩ := sample hw.some hk
  exact Or.inr ⟨w,(w.classify hc).resolve_left h⟩

theorem absent (hc : Face.Checks) (hz : v.o u.z = 0) (hk : v.o u.k = 0)
    (ha : ¬u.present 1 1) : u.x ∈ v.reg ∧ u.p ∈ v.reg ∧ u.Y ∈ v.reg := by
  rcases alternatives hc hz hk with h | ⟨w,j,e⟩
  · exact h
  exact (ha e.active).elim

theorem F_reg (hk : v.o u.k = 0) (hx : u.x ∈ v.reg) : u.F ∈ v.reg := by
  have hk' : u.K ∈ v.reg := v.reg.pow_mem (v.mem.mpr (OrdGe.of_eq hk)) 2
  have hi : u.K⁻¹ ∈ v.reg := by
    rw [K,← inv_pow]
    exact v.reg.pow_mem (v.inv_mem hk.le) _
  have hx' : u.x^2 / (c u.n)^2 ∈ v.reg := by
    rw [← map_pow]
    exact v.div_const (v.reg.pow_mem hx _) _
  simpa only [F,map_ofNat] using! v.div_const (v.reg.add_mem
    (v.reg.mul_mem hk' (v.reg.add_mem v.reg.one_mem hx')) hi) 2

theorem bounds (hc : Face.Checks) (hl : Lift.Checks) (hz : v.o u.z = 0) (hk : v.o u.k = 0) :
    (u.d₀ = 26/3 → u.p ∈ v.reg ∧ u.Y ∈ v.reg) ∧
      u.G ∈ v.reg ∧ (u.F ∈ v.reg ∨ u.IrregularAt v) := by
  rcases alternatives hc hz hk with ⟨hx,hp,hy⟩ | ⟨w,j,e⟩
  · exact ⟨fun _ => ⟨hp,hy⟩,v.reg.add_mem (v.reg.pow_mem hp 2) (v.reg.pow_mem hy 2),
      Or.inl (F_reg hk hx)⟩
  obtain ⟨hb,hc'⟩ := e.profiles hl
  refine ⟨?_,(At.zero.mpr e.g_small).reg,Or.inr ⟨e.active,hb,Or.inr ⟨hk,e.d,hc'⟩⟩⟩
  rw [e.d]
  norm_num

end

end QS.ClockCurve.Curve.UnitPlace
