module

public import QS.Lib.ParticularPlaceFastInput
public import QS.Lib.ParticularPlaceAffine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The four global regular functions on an orbit with only fast poles. -/

public section

namespace QS.PressurePlace.Fast

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {t L N A z W K b : F}
  {s β : ℂ}

theorem regular (m : Motion h n x p Y) (f : FiniteData n k x p Y)
    (hv : IsPlace v)
    (hf : 1 < v k → Lift v n s k x (p - x) Y)
    (ha : k ^ 2 * (Y - algebraMap ℂ F s) = algebraMap ℂ F β * algebraMap ℂ F n) :
    let N := algebraMap ℂ F (n ^ 2)
    let b := algebraMap ℂ F β
    let z := coord (k ^ 2) N x
    let W := p - b * x
    v (z ^ 2 - 2 * N * k ^ 2) ≤ 1 ∧
    v (4 * W ^ 2 + k ^ 2 - 2 * (1 - b) * z) ≤ 1 ∧
    v (k ^ 2 * x - (2 * b * N - z) * W) ≤ 1 ∧
    v (4 * (p ^ 2 + Y ^ 2) + k ^ 2 - 2 * z) ≤ 1 := by
  intro N b z W
  have hb := hv.const_le β
  have hn := hv.const_le (n ^ 2)
  rcases le_or_gt (v k) 1 with hk | hk
  · have hc := f.regular hv hk
    have hz := f.z_reg hv hk m.nn m.nk
    have hw := f.w_reg hv hk m.nk ha
    have h₂ := hv.num 2
    have h₄ := hv.num 4
    have hK := reg_pow hk 2
    exact ⟨v.map_sub_le (reg_pow hz 2) (reg_mul (reg_mul h₂ hn) hK),
      v.map_sub_le (v.map_add_le (reg_mul h₄ (reg_pow hw 2)) hK)
        (reg_mul (reg_mul h₂ (v.map_sub_le (by simp) hb)) hz),
      v.map_sub_le hc.1 (reg_mul (v.map_sub_le (reg_mul (reg_mul h₂ hb) hn) hz) hw),
      v.map_sub_le (v.map_add_le (reg_mul h₄ hc.2.2) hK) (reg_mul h₂ hz)⟩
  obtain ⟨hy, t, A, l, ht⟩ := frame m hv hk (hf hk)
  have he : W = p - x + (1 - b) * x := by unfold W; ring
  refine ⟨l.z_square ht, l.w_square ht hb he, l.mixed ht hb he, ?_⟩
  have hh := l.w_square ht (b := 0) (W := p) (by simp) (by ring)
  convert v.map_add_le hh (reg_mul (hv.num 4) (reg_pow hy 2)) using 2
  unfold z N
  ring

theorem relations (m : Motion h n x p Y) (f : FiniteData n k x p Y)
    (hf : ∀ v : Valuation F ℤᵐ⁰, IsPlace v → 1 < v k → Lift v n s k x (p - x) Y)
    (ha : k ^ 2 * (Y - algebraMap ℂ F s) = algebraMap ℂ F β * algebraMap ℂ F n) :
    let N := algebraMap ℂ F (n ^ 2)
    let b := algebraMap ℂ F β
    let z := coord (k ^ 2) N x
    let W := p - b * x
    ∃ c R e M : ℂ,
    z ^ 2 = 2 * N * k ^ 2 + algebraMap ℂ F c ∧
    4 * W ^ 2 + k ^ 2 - 2 * (1 - b) * z = 4 * algebraMap ℂ F R ∧
    k ^ 2 * x - (2 * b * N - z) * W = algebraMap ℂ F e ∧
    4 * (p ^ 2 + Y ^ 2) + k ^ 2 - 2 * z = 4 * algebraMap ℂ F M := by
  have hr (v) (hv : IsPlace v) := regular m f hv (hf v hv) ha
  obtain ⟨c, hc⟩ := h.constant fun v hv => (hr v hv).1
  obtain ⟨R, hR⟩ := h.constant_four fun v hv => (hr v hv).2.1
  obtain ⟨e, he⟩ := h.constant fun v hv => (hr v hv).2.2.1
  obtain ⟨M, hM⟩ := h.constant_four fun v hv => (hr v hv).2.2.2
  exact ⟨c, R, e, M, sub_eq_iff_eq_add'.mp hc, hR, he, hM⟩

end QS.PressurePlace.Fast
