module

public import QS.Lib.ParticularPlaceFiniteData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two compactness relations for the spin. The first lift identifies
the pole parts up to the common multiples of f. -/

@[expose] public section

namespace QS.PressurePlace.Spin

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {r g l a : ℂ}

noncomputable section

def param (n : ℂ) (k x : F) :=
  Fast.coord (k ^ 2) (algebraMap ℂ F (n ^ 2)) x + algebraMap ℂ F (1 / 2) * k ^ 2 +
    algebraMap ℂ F (n ^ 2)

def mixed (n : ℂ) (k x p Y : F) := k ^ 2 * x * p + algebraMap ℂ F n * Y

def Lift (v : Valuation F ℤᵐ⁰) (n r g l a : ℂ) (k x p Y : F) : Prop :=
  v (p ^ 2 + Y ^ 2 - algebraMap ℂ F g * k ^ 2 - algebraMap ℂ F l * param n k x) ≤ 1 ∧
  v (mixed n k x p Y + algebraMap ℂ F ((1 + r) * n ^ 2) * k ^ 2 -
    algebraMap ℂ F a * param n k x) ≤ 1

theorem mixed_reg (f : FiniteData n k x p Y) (hv : IsPlace v) (hk : v k ≤ 1) (hn : k ≠ 0) :
    v (mixed n k x p Y) ≤ 1 := by
  rcases hk.eq_or_lt with he | he
  · obtain ⟨hx, hp, hy⟩ := f.unit hv he
    exact v.map_add_le (reg_mul (reg_mul (reg_pow hk 2) hx) hp) (reg_mul (hv.const_le _) hy)
  obtain ⟨j, b, hj, _, hs, hq, _⟩ := f.zero hv he
  have hb : v (k ^ 2 * p) ≤ 1 := by
    have h₁ := reg_mul (reg_pow hk 2) hq.le
    rw [mul_sub] at h₁
    have h₂ := reg_mul (hv.const_le j) (f.regular hv hk).2.1
    rw [mul_left_comm (algebraMap ℂ F j)] at h₂
    simpa using v.map_add_le h₁ h₂
  convert v.map_add_le (reg_mul (hv.const_le (j * n)) hq.le) (reg_mul hs hb) using 2
  have hj' : algebraMap ℂ F j ^ 2 = -1 := by rw [← map_pow, hj, map_neg, map_one]
  unfold mixed
  simp only [map_mul]
  field_simp
  linear_combination algebraMap ℂ F n * Y * hj'

theorem relations (f : FiniteData n k x p Y) (m : Motion h n x p Y)
    (hl : ∀ v : Valuation F ℤᵐ⁰, IsPlace v → 1 < v k → Lift v n r g l a k x p Y) :
    ∃ μ β : ℂ,
    p ^ 2 + Y ^ 2 = algebraMap ℂ F g * k ^ 2 + algebraMap ℂ F l * param n k x +
      algebraMap ℂ F μ ∧
    mixed n k x p Y = -algebraMap ℂ F ((1 + r) * n ^ 2) * k ^ 2 +
      algebraMap ℂ F a * param n k x + algebraMap ℂ F β := by
  have hr (v : Valuation F ℤᵐ⁰) (hv : IsPlace v) : Lift v n r g l a k x p Y := by
    rcases le_or_gt (v k) 1 with hk | hk
    · have hf : v (param n k x) ≤ 1 := v.map_add_le
        (v.map_add_le (f.z_reg hv hk m.nn m.nk) (reg_mul (hv.const_le _) (reg_pow hk 2)))
        (hv.const_le _)
      exact ⟨v.map_sub_le (v.map_sub_le (f.regular hv hk).2.2 (reg_mul (hv.const_le _)
        (reg_pow hk 2))) (reg_mul (hv.const_le _) hf), v.map_sub_le
        (v.map_add_le (mixed_reg f hv hk m.nk) (reg_mul (hv.const_le _) (reg_pow hk 2)))
        (reg_mul (hv.const_le _) hf)⟩
    exact hl v hv hk
  obtain ⟨μ, hm⟩ := h.constant fun v hv => (hr v hv).1
  obtain ⟨β, hb⟩ := h.constant fun v hv => (hr v hv).2
  exact ⟨μ, β, by linear_combination hm, by linear_combination hb⟩

end

end QS.PressurePlace.Spin
