module

public import QS.Lib.ActiveClockFieldSurfaceEnd
public import QS.Lib.ActiveClockFieldActualPole
import QS.Lib.MomentFieldValuationPole
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Take only the first oscillator pair in the base field. If x,Y are
independent, the pole of Y over A(x-Y) has U tending to 1. This is the
place excluded by the two charts of the scaled oscillator argument. -/

public section

namespace QS.ActiveClock.Torsion

open Pressure LaurentSeries IntermediateField MomentField Surface

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {r : ℕ}
  {A : IntermediateField ℂ ℂ⸨X⸩}

theorem Y_of_x (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r)
    (hk : taylorAt d.k s ∈ A) (hd : ∀ a ∈ A, derivative ℂ a ∈ A)
    (hx : IsAlgebraic A (taylorAt d.x s)) : IsAlgebraic A (taylorAt d.Yc s) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  let E := (algebraicClosure A ℂ⸨X⸩).restrictScalars ℂ
  have hx' : taylorAt d.x s ∈ E := mem_algebraicClosure_iff.mpr hx
  have hk' : taylorAt d.k s ∈ E := mem_algebraicClosure_iff.mpr (algebraic_of_mem hk)
  have hdx : derivative ℂ (taylorAt d.x s) ∈ E := laurentD.closure_mem hd _ hx'
  let n := (HahnSeries.C (d.profiles.n : ℂ) : ℂ⸨X⸩)
  have hn : n ∈ E := C_mem _ _
  rw [D_x hr hs h] at hdx
  have he := E.add_mem (pow_mem hx' 2)
    (E.mul_mem (pow_mem hn 2) (E.sub_mem E.one_mem (E.inv_mem (pow_mem hk' 4))))
  have h₁ := E.sub_mem hdx he
  rw [add_sub_cancel_left] at h₁
  have h₂ := E.div_mem (E.mul_mem h₁ (pow_mem hk' 2)) (E.mul_mem (ofNat_mem E 2) hn)
  have hn₀ : n ≠ 0 := HahnSeries.C_ne_zero (Complex.ofReal_ne_zero.mpr hr.transverse)
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (taylor_ne_zero (hr.positive _ hs).ne')),
    mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num : (2 : ℂ⸨X⸩) ≠ 0) hn₀)] at h₂
  exact mem_algebraicClosure_iff.mp h₂

theorem change_axis {x y : ℂ⸨X⸩} (hx : Transcendental A x)
    (hy : Transcendental (over A x) y) : Transcendental (over A (x-y)) y := by
  intro h
  have he : IsAlgebraic (over A (x-y)) x := by
    simpa only [sub_add_cancel] using
      (algebraic_of_mem (mem_over : x-y ∈ over A (x-y))).add h
  have hh := exchange hx he
  exact hy (by simpa only [sub_sub_cancel] using
    (algebraic_of_mem (mem_over : x ∈ over A x)).sub hh)

theorem base_members (hr : d.RegularOn J) (hs : s ∈ J) (hk : taylorAt d.k s ∈ A)
    (hd : ∀ a ∈ A, derivative ℂ a ∈ A)
    (ha : taylorAt (d.modes.a 1 1) s ∈ A) (hb : taylorAt (d.modes.b 1 1) s ∈ A) :
    ∀ i ∈ baseSlots, point (jetVars d s) laurentD.intDeriv 0 i ∈ A := by
  intro i hi
  simp only [baseSlots,List.mem_cons,List.not_mem_nil,or_false] at hi
  by_cases hlt : i < 40
  · rw [point_eq _ _ _ hlt]
    by_cases hq : i = 0 ∨ i = 1 ∨ i = 2 ∨ 25 ≤ i
    · exact q2_params hr hs hk i hq
    rcases (show i = 3 ∨ i = 19 ∨ i = 20 by omega) with rfl | rfl | rfl
    · exact jet_const _ _ _ _ (by decide)
    · exact ha
    · exact hb
  rcases (show i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 by omega) with rfl | rfl | rfl | rfl
  · exact P_mem hr hs hk hd 0
  · exact P_mem hr hs hk hd 1
  · exact P_mem hr hs hk hd 2
  · exact P_mem hr hs hk hd 3

theorem dependence (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r)
    (he : PilotEquations d s)
    (hk : taylorAt d.k s ∈ A) (hd : ∀ a ∈ A, derivative ℂ a ∈ A)
    (ha : taylorAt (d.modes.a 1 1) s ∈ A) (hb : taylorAt (d.modes.b 1 1) s ∈ A) :
    IsAlgebraic (over A (taylorAt d.x s)) (taylorAt d.Yc s) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  by_contra hy
  let x := taylorAt d.x s
  let y := taylorAt d.Yc s
  have hx : Transcendental A x := fun hx => hy (algebraic_mono le_over (Y_of_x hr hs h hk hd hx))
  have ht : Transcendental (over A (x-y)) y := change_axis hx hy
  obtain ⟨o,ho,hb',hp⟩ := exists_isOrder_pole ht
  have htr : ∀ c ∈ over A (x-y), c ≠ 0 → o c = 0 := fun c hc hn =>
    hb' ⟨c,hc⟩ (fun h => hn (congrArg Subtype.val h))
  have hn : y ≠ 0 := fun h => ht (algebraic_of_mem (h.symm ▸ zero_mem _))
  have hh : Higher o y⁻¹ 0 := Or.inr (by rw [ho.inv hn,hp]; norm_num)
  have hxy : OrdGe o (x-y) 0 := or_iff_not_imp_left.mpr fun h => (htr _ mem_over h).ge
  have hu : Higher o (y⁻¹*x - 1) 0 := by
    rw [show y⁻¹*x - 1 = y⁻¹*(x-y) by rw [mul_sub, inv_mul_cancel₀ hn]]
    exact hh.times ho hxy
  have f := frame_point (jet_model hr hs h) (reduced hr hs h he) hn 0
  exact no_independent_place (A := A.toSubfield) f ho hh hu
    (fun c hc => htr c (le_over hc)) hd (base_members hr hs hk hd ha hb)

end QS.ActiveClock.Torsion
