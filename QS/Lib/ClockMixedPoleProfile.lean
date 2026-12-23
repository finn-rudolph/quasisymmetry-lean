module

public import QS.Lib.ClockMixedPoleOrder
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Solve the profile and forcing parameters before extracting coefficients.
There is just one variable for each of the paired cosine and sine rows. -/

public section

namespace QS.ClockCurve.Curve.Mixed.Parameters.Valid

open scoped ComplexConjugate

variable {s : Parameters} (h : s.Valid)
include h

theorem nt : s.t ≠ 0 := by
  intro ht
  apply h.ng
  rw [← h.spin, ht, zero_pow (by decide : 2 ≠ 0)]

theorem delta_eq : s.scale.Δ = s.Δ := h.delta.symm

theorem D_eq : s.scale.D₀ = s.D₀ := by
  rw [Scaled.D₀,h.delta_eq]
  change 2 + 4*s.Δ - s.d₀ = s.D₀
  unfold Δ d₀ D₀
  ring

theorem pp_eq : s.scale.pp = s.profile 37 := by
  rw [Scaled.pp,h.D_eq]
  change -(6*(2*s.g-1)*(s.g+1)*s.L+(45*s.g+9)*s.D₀+106*s.g^2-
    34*s.g+4-36*(s.g+1)*s.W)/18 = _
  linear_combination -h.corr/18

theorem b₀₂_eq : s.scale.b₀₂ = s.profile 27 := by
  rw [Scaled.b₀₂,h.pp_eq,h.D_eq,D₀]
  ring

theorem b₂₀_eq : s.scale.b₂₀ = s.profile 25 := by
  rw [Scaled.b₂₀,h.b₀₂_eq,h.delta_eq,Δ]
  ring

theorem c₃₀_eq : s.scale.c₃₀ = s.profile 28 := by
  change s.profile 30+(58*s.g^2+8*s.g+1)/6 = _
  linear_combination -h.cubic/6

theorem profile_eq {i : ℕ} (hi : 25 ≤ i) (hj : i < 39)
    (hu : ¬ (31 ≤ i ∧ i ≤ 34)) (hl : i ≠ 38) : s.scale.profile i = s.profile i := by
  have hn := h.nn
  have hw : s.scale.W / s.scale.n = s.profile 35 := by
    change s.n*s.profile 35/s.n = _
    field_simp
  have hi₄ : s.scale.I₄ / s.scale.n = s.profile 36 := by
    change s.n*s.profile 36/s.n = _
    field_simp
  have hh : i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨
      i = 35 ∨ i = 36 ∨ i = 37 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Scaled.profile,h.b₂₀_eq,h.b₀₂_eq,h.c₃₀_eq,h.pp_eq,hw,hi₄,h.b,h.c]
  rfl

theorem real_D : conj s.D₀ = s.D₀ := by
  rw [D₀,map_add,map_mul,map_ofNat,h.rp 27 (by decide) (by decide),
    h.rp 37 (by decide) (by decide)]

theorem real_A : conj s.scale.A = s.scale.A := by
  rw [Scaled.A,h.D_eq]
  simp only [map_mul,map_add,map_sub,map_one,map_ofNat,show s.scale.g = s.g from rfl,
    show s.scale.L = s.L from rfl,h.real_D,h.rg,h.rL]

theorem real_B : conj s.scale.B = s.scale.B := by
  rw [Scaled.B,h.D_eq]
  simp only [map_mul,map_add,map_sub,map_one,map_ofNat,map_div₀,map_pow,map_neg,
    show s.scale.g = s.g from rfl,h.real_D,h.rg]

theorem real_G : conj s.scale.G = s.scale.G := by
  rw [Scaled.G,map_div₀,map_mul,map_mul,h.real_B,show s.scale.g = s.g from rfl,h.rg,
    map_ofNat,map_ofNat]

theorem amp_A : s.amp 1 1 = Complex.I*s.scale.A/s.n*(-s.r)^1 := by
  rw [Scaled.A,h.D_eq,pow_one]
  change _ = Complex.I*(2*s.g*((2*s.g+1)*s.L-2*s.D₀-9*s.g-1))/s.n*(-s.r)
  have hn := h.nn
  field_simp
  linear_combination h.first

theorem amp_B : s.amp 2 2 = Complex.I*s.scale.B/s.n*(-s.r)^2 := by
  rw [Scaled.B,h.D_eq]
  change _ = Complex.I*(-s.g*((2*s.g-1)*s.D₀+6*s.g^2-4*s.g)/2)/s.n*(-s.r)^2
  have hn := h.nn
  field_simp
  linear_combination h.second

theorem amp_G : s.amp 3 3 = Complex.I*s.scale.G/s.n*(-s.r)^3 := by
  have hh := h.third
  rw [h.amp_B] at hh
  rw [Scaled.G,show s.scale.g = s.g from rfl]
  linear_combination hh/3

theorem zero_A : s.scale.A = 0 ↔ s.amp 1 1 = 0 := by
  rw [h.amp_A]
  simp [Complex.I_ne_zero,h.nn,h.nr]

end QS.ClockCurve.Curve.Mixed.Parameters.Valid
