module

public import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! No pole in the tilt or the first two pairs at clock infinity. -/

public section

namespace QS.ActiveClock

open Pressure LaurentSeries IntermediateField MomentField

private theorem scale {K : Type*} (o : K → ℚ) (x : K) [Field K] (w : ℚ) (hw : 0 < w) :
    ∃ t, OrdGe o x (w * t) ∧ ∀ s, s < 0 → Higher o x (w * s) → s < t := by
  by_cases hz : x = 0
  · exact ⟨0, Or.inl hz, fun _ h _ => h⟩
  refine ⟨o x / w, Or.inr (by rw [mul_div_cancel₀ _ hw.ne']), ?_⟩
  intro s _ h
  rw [lt_div_iff₀ hw, mul_comm]
  exact h.resolve_left hz

theorem no_poles {K : Type*} [Field K] {o : K → ℚ} {x a b : K}
    (h : ∀ t : ℚ, t < 0 → OrdGe o x t → OrdGe o a (5 * t) → OrdGe o b (9 * t) →
      Higher o x t ∧ Higher o a (5 * t) ∧ Higher o b (9 * t)) :
    OrdGe o x 0 ∧ OrdGe o a 0 ∧ OrdGe o b 0 := by
  obtain ⟨r, hr, hr'⟩ := scale o x 1 (by decide)
  simp only [one_mul] at hr hr'
  obtain ⟨s, hs, hs'⟩ := scale o a 5 (by decide)
  obtain ⟨u, hu, hu'⟩ := scale o b 9 (by decide)
  let t := min r (min s u)
  have hx := hr.mono (min_le_left r (min s u))
  have ha := hs.mono (mul_le_mul_of_nonneg_left
    ((min_le_right r (min s u)).trans (min_le_left s u)) (by decide))
  have hb := hu.mono (mul_le_mul_of_nonneg_left
    ((min_le_right r (min s u)).trans (min_le_right s u)) (by decide))
  have ht : 0 ≤ t := by
    by_contra! ht
    obtain ⟨h₁, h₂, h₃⟩ := h t ht hx ha hb
    exact lt_irrefl t (lt_min (hr' _ ht h₁) (lt_min (hs' _ ht h₂) (hu' _ ht h₃)))
  exact ⟨hx.mono ht, ha.mono (mul_nonneg (by decide) ht), hb.mono (mul_nonneg (by decide) ht)⟩

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {r : ℕ} {o : ℂ⸨X⸩ → ℚ} {t : ℚ}

theorem jet_n_inv (d : PressureData) (s : ℝ) :
    jetVars d s 3 = (HahnSeries.C (d.profiles.n : ℂ))⁻¹ := by
  change taylorAt (fun _ => d.profiles.n⁻¹) s = _
  rw [taylor_const, Complex.ofReal_inv, map_inv₀]

namespace ClockPlace

variable (p : ClockPlace d s o)

include p

theorem early_strict (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (h : TaylorRowsThrough d s r) (he : PilotEquations d s)
    (hu : IsAlgebraic (d.curvatureClockField s) (taylorAt d.σ s))
    (ht : t < 0) (hx : OrdGe o (taylorAt d.x s) t)
    (ha : OrdGe o (jetVars d s 19) (5 * t)) (hb : OrdGe o (jetVars d s 22) (9 * t)) :
    Higher o (taylorAt d.x s) t ∧ Higher o (jetVars d s 19) (5 * t) ∧
      Higher o (jetVars d s 22) (9 * t) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  let A := d.curvatureField s
  let k := taylorAt d.k s
  let n := (HahnSeries.C (d.profiles.n : ℂ) : ℂ⸨X⸩)
  let x := taylorAt d.x s
  let a := jetVars d s 19
  have hn : n ≠ 0 := HahnSeries.C_ne_zero (Complex.ofReal_ne_zero.mpr hr.transverse)
  have hk : k ≠ 0 := taylor_ne_zero (hr.positive s hs).ne'
  have hm := p.pilot_bounds hr hc hs h hu ht hx ha hb
  have h1 : Higher o (jetVars d s 22) (9 * t) := by
    have hC := p.form_higher ht (fun i => Initial.refl (hm i)) Form.check_column he.c32
    rw [Form.column_val, Nat.cast_ofNat] at hC
    have hn' : (-12 : ℂ⸨X⸩) ≠ 0 := by norm_num
    exact Higher.cancel p.order hn' (p.base _ (A.neg_mem (ofNat_mem A 12)) hn') hC
  have hf := p.face_initial hr hc hs h hu ht hx h1 hm
  have h2 := p.form_higher ht hf Form.check_second he.q2
  have h3 := p.form_higher ht hf Form.check_third he.q3
  have h₁ : face d s 1 = k⁻¹ := jet_k_inv hr hs
  have h₃ : face d s 3 = n⁻¹ := jet_n_inv d s
  have h₂ : face d s 2 = n := taylor_const d.profiles.n s
  rw [Form.second_val (x := x) (a := a) hk hn h₁ h₂ rfl rfl rfl rfl, Nat.cast_ofNat] at h2
  rw [Form.third_val (x := x) (a := a) hk hn rfl h₁ h₂ h₃ rfl rfl rfl rfl rfl, Nat.cast_ofNat] at h3
  have hB : k ^ 4 / n ^ 2 ∈ A := A.div_mem (pow_mem (k_mem d s) 4) (pow_mem (C_mem A _) 2)
  have hB0 := div_ne_zero (pow_ne_zero 4 hk) (pow_ne_zero 2 hn)
  have hM : 3 / (2 * k ^ 2) ∈ A :=
    A.div_mem (ofNat_mem A 3) (A.mul_mem (ofNat_mem A 2) (pow_mem (k_mem d s) 2))
  have hM0 : 3 / (2 * k ^ 2) ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero two_ne (pow_ne_zero _ hk))
  obtain ⟨hx', ha'⟩ := dominant_strict p.order two_ne (p.base _ (ofNat_mem A 2) two_ne)
    hB0 (p.base _ hB hB0) hx h2 (Higher.cancel p.order hM0 (p.base _ hM hM0) h3)
  exact ⟨hx', ha', h1⟩

theorem early_bounded (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (h : TaylorRowsThrough d s r) (he : PilotEquations d s)
    (hu : IsAlgebraic (d.curvatureClockField s) (taylorAt d.σ s)) :
    OrdGe o (taylorAt d.x s) 0 ∧ OrdGe o (jetVars d s 19) 0 ∧ OrdGe o (jetVars d s 22) 0 :=
  no_poles (fun _ => p.early_strict hr hc hs h he hu)

end ClockPlace

end QS.ActiveClock
