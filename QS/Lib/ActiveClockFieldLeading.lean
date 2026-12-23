module

public import QS.Lib.ActiveClockFieldPlace
public import QS.Lib.ActiveClockFieldTilt
public import QS.Lib.ActiveClockFieldOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Order bounds from Riccati and transport at clock infinity. -/

public section

namespace QS.ActiveClock

open Pressure LaurentSeries IntermediateField MomentField

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {r j m : ℕ} {o : ℂ⸨X⸩ → ℚ} {t : ℚ}

noncomputable def stateClosure (d : PressureData) (s : ℝ) : IntermediateField ℂ ℂ⸨X⸩ :=
  (algebraicClosure (d.curvatureClockField s) ℂ⸨X⸩).restrictScalars ℂ

theorem state_closed (d : PressureData) (s : ℝ) :
    ∀ x ∈ stateClosure d s, derivative ℂ x ∈ stateClosure d s :=
  laurentD.closure_mem (curvatureClock_D_mem d s)

theorem clock_le_state (d : PressureData) (s : ℝ) : d.clockField s ≤ stateClosure d s := by
  have hle : d.clockField s ≤ d.curvatureClockField s :=
    adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (subset_adjoin ℂ _ (Set.mem_insert _ _)))
  exact fun _ hx => mem_algebraicClosure_iff.mpr (algebraic_of_mem (hle hx))

theorem base_le_state (d : PressureData) (s : ℝ) : d.curvatureField s ≤ stateClosure d s :=
  fun _ hx => mem_algebraicClosure_iff.mpr (algebraic_of_mem (curvature_le d s hx))

theorem shifted_state (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r)
    (ht : IsAlgebraic (d.curvatureClockField s) (taylorAt d.σ s)) :
    taylorAt d.x s ∈ stateClosure d s ∧ taylorAt d.pD s ∈ stateClosure d s ∧
    taylorAt d.Yc s ∈ stateClosure d s :=
  shifted_mem hr hs (state_closed d s) (base_le_state d s (k_mem d s))
    (mem_algebraicClosure_iff.mpr ht) (mem_algebraicClosure_iff.mpr (tau_algebraic hr hs h ht))

namespace ClockPlace

variable (p : ClockPlace d s o) {x y : ℂ⸨X⸩}

include p

theorem base_ge (hx : x ∈ d.curvatureField s) : OrdGe o x 0 := by
  by_cases hz : x = 0
  · exact Or.inl hz
  exact OrdGe.of_eq (p.base x hx hz)

theorem D_ge (hx : x ∈ stateClosure d s) (h : OrdGe o x t) :
    OrdGe o (derivative ℂ x) t := by
  by_cases hz : x = 0
  · rw [hz, map_zero]; exact OrdGe.zero _
  exact (p.D x (mem_algebraicClosure_iff.mp hx) hz).mono (h.resolve_left hz)

theorem D_gt (hx : x ∈ stateClosure d s) (h : Higher o x t) :
    Higher o (derivative ℂ x) t := by
  by_cases hz : x = 0
  · rw [hz, map_zero]; exact Higher.zero _ _
  exact Higher.of_ge (p.D x (mem_algebraicClosure_iff.mp hx) hz) (h.resolve_left hz)

theorem jet_ge {f : ℝ → ℝ} (hf : taylorAt f s ∈ stateClosure d s)
    (h : OrdGe o (taylorAt f s) t) (a : ℕ) : OrdGe o (taylorAt (deriv^[a] f) s) t := by
  have hh (i : ℕ) : taylorAt (deriv^[i] f) s ∈ stateClosure d s ∧
      OrdGe o (taylorAt (deriv^[i] f) s) t := by
    induction i with
    | zero => exact ⟨hf, h⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply', taylor_deriv]
      exact ⟨state_closed d s _ ih.1, p.D_ge ih.1 ih.2⟩
  exact (hh a).2

theorem ge_cancel (hx : x ∈ d.curvatureField s) (hn : x ≠ 0) (h : OrdGe o (x * y) t) :
    OrdGe o y t := by
  by_cases hz : y = 0
  · exact Or.inl hz
  have h' := h.resolve_left (mul_ne_zero hn hz)
  rw [p.order.mul _ _ hn hz, p.base x hx hn, zero_add] at h'
  exact Or.inr h'

theorem phase_bounds (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (hj : j ≤ 4) (hm : TransportPairs.slot j m) :
    OrdGe o (taylorAt (d.modes.a j m) s) t ↔ OrdGe o (taylorAt (d.modes.b j m) s) t := by
  obtain ⟨ha, hb⟩ := modes_mem hr hc hs hj hm
  obtain ⟨da, db⟩ := oscillator_D hr hs hj hm
  constructor
  · intro h
    have hh := p.D_ge (clock_le_state d s ha) h
    rw [da] at hh
    exact p.ge_cancel (neg_mem (C_mem _ _)) (neg_ne_zero.mpr (frequency_ne hr hm)) hh
  · intro h
    have hh := p.D_ge (clock_le_state d s hb) h
    rw [db] at hh
    exact p.ge_cancel (C_mem _ _) (frequency_ne hr hm) hh

theorem phase_strict (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (hj : j ≤ 4) (hm : TransportPairs.slot j m) (h : Higher o (taylorAt (d.modes.b j m) s) t) :
    Higher o (taylorAt (d.modes.a j m) s) t := by
  have hh := p.D_gt (clock_le_state d s (modes_mem hr hc hs hj hm).2) h
  rw [(oscillator_D hr hs hj hm).2] at hh
  exact Higher.cancel p.order (frequency_ne hr hm) (p.base _ (C_mem _ _) (frequency_ne hr hm)) hh

theorem initial_p (hr : d.RegularOn J) (hs : s ∈ J) (ht : t < 0)
    (hx : OrdGe o (taylorAt d.x s) t) :
    Initial o (taylorAt d.pD s) (taylorAt d.x s) t := by
  have hk := k_mem d s
  have h := Higher.of_ge (p.base_ge ((d.curvatureField s).div_mem
    (curvature_D_mem d s _ hk) hk)) ht
  rw [pD_eq hr hs]
  exact ⟨p.order.ge_add h.ge hx, by rwa [add_sub_cancel_right]⟩

theorem initial_Y (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r)
    (ht : t < 0) (hm : taylorAt d.x s ∈ stateClosure d s) (hx : OrdGe o (taylorAt d.x s) t) :
    Initial o (taylorAt d.Yc s)
      (-(taylorAt d.k s ^ 2 * taylorAt d.x s ^ 2) / (2 * HahnSeries.C (d.profiles.n : ℂ)))
      (2 * t) := by
  let k := taylorAt d.k s
  let n := (HahnSeries.C (d.profiles.n : ℂ) : ℂ⸨X⸩)
  let A := d.curvatureField s
  have hn : n ≠ 0 := HahnSeries.C_ne_zero (Complex.ofReal_ne_zero.mpr hr.transverse)
  have hk : k ≠ 0 := taylor_ne_zero (hr.positive s hs).ne'
  have hc : 2 * n / k ^ 2 ∈ A := A.div_mem (A.mul_mem (ofNat_mem A 2) (C_mem A _)) (pow_mem (k_mem d s) _)
  have hn' := div_ne_zero (mul_ne_zero two_ne hn) (pow_ne_zero 2 hk)
  have he := Higher.of_ge (p.base_ge (A.mul_mem (pow_mem (C_mem A (d.profiles.n : ℂ)) 2)
    (A.sub_mem A.one_mem (A.inv_mem (pow_mem (k_mem d s) 4))))) (by linarith : 2 * t < 0)
  have hd := Higher.of_ge (p.D_ge hm hx) (by linarith : 2 * t < t)
  have h₀ := hd.sub p.order he
  rw [D_x hr hs h, show ∀ a b c : ℂ⸨X⸩, a + b + c - b = a + c by intros; ring] at h₀
  have h₁ : Higher o (taylorAt d.Yc s - -(k ^ 2 * taylorAt d.x s ^ 2) / (2 * n)) (2 * t) := by
    apply Higher.cancel p.order hn' (p.base _ hc hn')
    convert h₀ using 1
    unfold k n at *
    field_simp [two_ne, hn, hk]
    ring
  refine ⟨?_, h₁⟩
  apply p.ge_cancel hc hn'
  have h₂ := p.order.ge_pow hx 2
  have h₃ := p.order.ge_sub h₀.ge (by simpa using h₂ : OrdGe o (taylorAt d.x s ^ 2) (2 * t))
  convert h₃ using 1
  unfold k n
  ring

end ClockPlace

end QS.ActiveClock
