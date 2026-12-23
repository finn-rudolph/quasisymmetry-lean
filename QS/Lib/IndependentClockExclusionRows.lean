module

public import QS.Proofs.IndependentClockDimensionFree
public import QS.Lib.ActiveClockFieldReduced
public import QS.Lib.RowLiftRowN
import QS.Lib.PressureInputIdentification

/-! The four reduced rows on the Taylor germ of `IndependentClockExclusion`. As in
ClockCurveExclusionFourth we may correct torsion by half the flat
Riccati residual before invoking the input identification on J.
Here there is no clock curve and the only degree-four input is C₄₃. -/

@[expose] public section

namespace QS.ClockExclusion

open Pressure LaurentSeries PressureRowModel Cert RowLift ActiveClock Filter Topology
  IndependentClock

structure Data (d : PressureData) (J : Set ℝ) (s : ℝ) : Prop extends Chart d J s where
  fourth : taylorAt (Pressure.C d 4 3) s = 0

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

namespace Data

variable (h : Data d J s)
include h

theorem fourth_input : eval (jetVars d s) jet_C43_0 = 0 := by
  have h' := corrected_regular h.regular
  have hR := ratesOn_of_riccatiOn h' (corrected_riccati d J)
  have hp := pilot_of_active h.compatible h.center (by decide) h.active
  have he := PressureInput.c43_input _ _ h' hR hp
  have hev : inputValue (replaceTau d (corrected d)) jet_C43_0 =ᶠ[𝓝 s]
      (fun l => 360 * Pressure.C (replaceTau d (corrected d)) 4 3 l) :=
    eventually_of_mem (h.regular.isOpen.mem_nhds h.center) he
  rw [corrected_vars h.regular h.center h.rows, eval_jetVars h' h.center, taylor_congr hev,
    taylor_const_mul, ← ((corrected_same h.regular h.center h.rows).C_eq 4 3).eq,
    h.fourth, mul_zero]

theorem four_rows : Reduced (jetVars d s) ∧ eval (jetVars d s) jet_N_0 = 0 := by
  have hr := reduced h.regular h.center h.rows (pilot_equations h.regular h.center
    (pilot_of_active h.compatible h.center (by decide) h.active) le_rfl h.rows)
  refine ⟨hr,?_⟩
  have hh := row_N_model _ _ (jet_model h.regular h.center h.rows)
  have ha : eval (jetVars d s) mult_N_28 = -1 := by simp [mult_N_28, mono_zero]
  simp only [h.fourth_input,hr.q,hr.c,hr.m,map_zero,mul_zero,zero_add,ha] at hh
  exact (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr one_ne_zero)

theorem pairs : d.modes.ActiveAt s 1 1 ∨ d.modes.ActiveAt s 2 2 := by
  obtain ⟨j,m,hj,⟨hm,hjm,hpar⟩,ha⟩ := h.active
  have hh : j = 1 ∧ m = 1 ∨ j = 2 ∧ m = 2 := by omega
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ha
  · exact Or.inr ha

theorem k_ne : taylorAt d.k s ≠ 0 := taylor_ne_zero (h.regular.positive s h.center).ne'

theorem n_ne : (d.profiles.n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.regular.transverse

end Data

end QS.ClockExclusion
