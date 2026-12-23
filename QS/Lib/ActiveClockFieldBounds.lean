module

public import QS.Lib.ActiveClockFieldLeading
public import QS.Lib.ActiveClockFieldDominant
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Bounds on the variables of the P4 equations at a given scale. -/

@[expose] public section

namespace QS.ActiveClock

open Pressure LaurentSeries IntermediateField MomentField Cert

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {r : ℕ} {o : ℂ⸨X⸩ → ℚ} {t : ℚ}

/-- The cubic slots 23 and 24 do not occur in the equations Q₂, C₃₂ and Q₃. -/
noncomputable def masked (d : PressureData) (s : ℝ) (i : ℕ) : ℂ⸨X⸩ :=
  if i = 23 ∨ i = 24 then 0 else jetVars d s i

noncomputable def face (d : PressureData) (s : ℝ) (i : ℕ) : ℂ⸨X⸩ :=
  if i = 5 then taylorAt d.x s
  else if i = 12 then
    -(taylorAt d.k s ^ 2 * taylorAt d.x s ^ 2) / (2 * HahnSeries.C (d.profiles.n : ℂ))
  else if i = 21 then 0 else masked d s i

theorem jet_p (d : PressureData) (s : ℝ) (i : ℕ) (hi : i ≤ 6) :
    jetVars d s (5 + i) = taylorAt (deriv^[i] d.pD) s := by interval_cases i <;> rfl

theorem jet_Y (d : PressureData) (s : ℝ) (i : ℕ) (hi : i ≤ 6) :
    jetVars d s (12 + i) = taylorAt (deriv^[i] d.Yc) s := by interval_cases i <;> rfl

namespace ClockPlace

variable (p : ClockPlace d s o)

include p

theorem form_higher {v : ℕ → ℂ⸨X⸩} (ht : t < 0)
    (h : ∀ i, Initial o (masked d s i) (v i) (wt i * t))
    {q : CPoly} {n : ℕ} {f : Form} (hc : Form.check n q f = true)
    (he : eval (jetVars d s) q = 0) : Higher o (f.val v) (n * t) := by
  obtain ⟨hb, hf, h₂₃, h₂₄⟩ := Form.check_sound hc v
  have h0 : eval (masked d s) q = 0 := by
    refine (eval_match ?_).trans he
    intro i hi
    unfold masked
    rw [ite_eq_right]
    rintro (rfl | rfl)
    · exact hi h₂₃
    · exact hi h₂₄
  rw [← hf]
  exact (initial_eval p.order (fun a => p.base_ge (intCast_mem _ a)) ht h hb).finish p.order h0

theorem pilot_bounds (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (h : TaylorRowsThrough d s r) (hu : IsAlgebraic (d.curvatureClockField s) (taylorAt d.σ s))
    (ht : t < 0) (hx : OrdGe o (taylorAt d.x s) t)
    (ha : OrdGe o (jetVars d s 19) (5 * t)) (hb : OrdGe o (jetVars d s 22) (9 * t)) :
    ∀ i, OrdGe o (masked d s i) (wt i * t) := by
  obtain ⟨hm, hp, hy⟩ := shifted_state hr hs h hu
  have hp' := (p.initial_p hr hs ht hx).bound
  have hy' := (p.initial_Y hr hs h ht hm hx).bound
  intro i
  unfold masked
  split
  · exact OrdGe.zero _
  rename_i hi
  by_cases hl : i < 4 ∨ 25 ≤ i
  · rw [show wt i = 0 by unfold wt; split_ifs <;> omega, Nat.cast_zero, zero_mul]
    apply p.base_ge
    by_cases h₃ : i = 3
    · exact jet_const _ _ _ i (by omega)
    exact q2_params hr hs (k_mem d s) i (by omega)
  by_cases h₄ : i = 4
  · subst i
    rw [show wt 4 = 1 from rfl, Nat.cast_one, one_mul]
    exact hx
  by_cases h₅ : i < 12
  · rw [show wt i = 1 by unfold wt; split_ifs <;> omega, Nat.cast_one, one_mul]
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ i by omega)
    rw [jet_p d s l (by omega)]
    exact p.jet_ge hp hp' l
  by_cases h₆ : i < 19
  · rw [show wt i = 2 by unfold wt; split_ifs <;> omega, Nat.cast_ofNat]
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ i by omega)
    rw [jet_Y d s l (by omega)]
    exact p.jet_ge hy hy' l
  rcases (show i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 by omega) with rfl | rfl | rfl | rfl
  · rw [show wt 19 = 5 from rfl, Nat.cast_ofNat]
    exact ha
  · rw [show wt 20 = 5 from rfl, Nat.cast_ofNat]
    exact (p.phase_bounds hr hc hs (by decide : 1 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)).mp ha
  · rw [show wt 21 = 9 from rfl, Nat.cast_ofNat]
    exact (p.phase_bounds hr hc hs (by decide : 2 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)).mpr hb
  · rw [show wt 22 = 9 from rfl, Nat.cast_ofNat]
    exact hb

theorem face_initial (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (h : TaylorRowsThrough d s r) (hu : IsAlgebraic (d.curvatureClockField s) (taylorAt d.σ s))
    (ht : t < 0) (hx : OrdGe o (taylorAt d.x s) t)
    (hb : Higher o (jetVars d s 22) (9 * t))
    (hm : ∀ i, OrdGe o (masked d s i) (wt i * t)) :
    ∀ i, Initial o (masked d s i) (face d s i) (wt i * t) := by
  intro i
  unfold face
  split_ifs with h₅ h₁₂ h₂₁
  · subst i
    rw [show wt 5 = 1 from rfl, Nat.cast_one, one_mul]
    exact p.initial_p hr hs ht hx
  · subst i
    rw [show wt 12 = 2 from rfl, Nat.cast_ofNat]
    exact p.initial_Y hr hs h ht (shifted_state hr hs h hu).1 hx
  · subst i
    rw [show wt 21 = 9 from rfl, Nat.cast_ofNat]
    exact .zero (p.phase_strict hr hc hs (by decide : 2 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) hb)
  · exact .refl (hm i)

end ClockPlace

end QS.ActiveClock
