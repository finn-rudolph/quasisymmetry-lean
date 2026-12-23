module

public import QS.Proofs.PeriodicMomentIdentities
public import QS.Proofs.PeriodicMomentMixedArc
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Two arc lemmas for the drift `m' = 1 + 2y/w` of `BinormalSliceRigidity`.

* `local_wave`: on an open interval where `x ≠ 0` and `S' = 0`, there are constants `v, c` with
  `2y = v + c/w` there. Only `w' = 2wx` and the energy relation `r = E - w/4` are used.
* `conic_coeffs_zero`: on an open interval where `x ≠ 0`, `2y = v + c/w`, `m' = 1 + 2y/w` and
  `r = E - w/4`, a relation `P₁ + 2P₂ m + P₃ (m² + ν²) = 0` (`ν = 1/w`) forces
  `P₁ = P₂ = P₃ = 0`.

The second lemma is uniform in `P₃` (the argument of `PeriodicMomentRigidity`, adapted to the
drift). With `Π = P₁ + 2P₂m + P₃(m² + ν²)`, `A = Π_m`, `B = Π_ν` one has `A² + B² = 4P₃Π + K`,
`K = 4P₂² - 4P₁P₃`, and `A m' + B ν' = 0`, so `K m'² = B² (m'² + ν'²)`. With the drift,
`m' = 1 + vν + cν²` and `m'² + ν'² = 1 + (2v - 1)ν + (2c + 4E)ν²`, which gives a quartic in
`ν` vanishing on the infinite set `ν(J)`. Its coefficients give `K = 0`, then `P₃ = 0`, then
`P₂ = 0`, then `P₁ = 0`. This covers the three cases (cubic: the tangent identity fails at
`ν = 0`; quadratic: `m'` cannot vanish; linear: `Φ ≠ 0`) at once, and also the case `y = 0`
(`v = c = 0`). -/

namespace QS.RankSlice

open scoped ContDiff
open PeriodicMoment

/-- On an open interval with `x ≠ 0` and stationary first moment, `2y - c/w` is constant for a
constant `c`. -/
public theorem local_wave {E : ℝ} {w x y : ℝ → ℝ}
    (hws : ContDiff ℝ ∞ w) (hxs : ContDiff ℝ ∞ x) (hys : ContDiff ℝ ∞ y)
    (hpos : ∀ s, 0 < w s) (hwd : ∀ s, deriv w s = 2 * w s * x s)
    (hen : ∀ s, Moments.r x y s = E - w s / 4) {a b : ℝ} (hab : a < b)
    (hx : ∀ s ∈ Set.Ioo a b, x s ≠ 0)
    (hS' : ∀ s ∈ Set.Ioo a b, deriv (Moments.S E x y) s = 0) :
    ∃ v c : ℝ, ∀ s ∈ Set.Ioo a b, 2 * y s = v + c / w s := by
  set U := Set.Ioo a b with hU
  have hw0 : ∀ s, w s ≠ 0 := fun s => (hpos s).ne'
  have hwd' : Differentiable ℝ w := hws.differentiable (by simp)
  have hxd' : Differentiable ℝ x := hxs.differentiable (by simp)
  have hyd' : Differentiable ℝ y := hys.differentiable (by simp)
  have hSs : ContDiff ℝ ∞ (Moments.S E x y) := smooth_S_of hxs hys
  have hSd : Differentiable ℝ (Moments.S E x y) := hSs.differentiable (by simp)
  have hrs : ContDiff ℝ ∞ (Moments.r x y) := smooth_r_of hxs hys
  have hRd : Differentiable ℝ (Moments.r x y) := hrs.differentiable (by simp)
  have hr0 : ∀ s ∈ U, Moments.r x y s ≠ 0 := fun s hs => (r_pos_of_x_ne (hx s hs)).ne'
  -- `ψ = w (2Ey - S)` has vanishing Wronskian with `r` on `U`
  set ψ : ℝ → ℝ := fun s => w s * (2 * E * y s - Moments.S E x y s) with hψ
  have hψd : Differentiable ℝ ψ := hwd'.mul ((hyd'.const_mul (2 * E)).sub hSd)
  have hW : ∀ s ∈ U, Moments.r x y s * deriv ψ s = deriv (Moments.r x y) s * ψ s := by
    intro s hs
    have hd : HasDerivAt ψ (deriv w s * (2 * E * y s - Moments.S E x y s) +
        w s * (2 * E * deriv y s - deriv (Moments.S E x y) s)) s :=
      (hwd' s).hasDerivAt.mul (((hyd' s).hasDerivAt.const_mul (2 * E)).sub (hSd s).hasDerivAt)
    rw [hd.deriv, hS' s hs, hwd s, deriv_r_of hwd' hwd hen s]
    have hv := r_mul_v_of hxd' hyd' hwd' hwd hen s
    have he := hen s
    simp only [hψ]
    linear_combination (2 * E * w s) * hv +
      (2 * w s * x s * (2 * E * y s - Moments.S E x y s)) * he
  have hmid : (a + b) / 2 ∈ U := ⟨by linarith, by linarith⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ψ ((a + b) / 2) / Moments.r x y ((a + b) / 2) := ⟨_, rfl⟩
  have hψc : ∀ s ∈ U, ψ s = c * Moments.r x y s := by
    intro s hs
    have := div_const_of_wronskian isOpen_Ioo isPreconnected_Ioo hψd hRd hW hr0 hs hmid
    rw [hc, ← this]
    field_simp [hr0 s hs]
  -- `y' = -c x / w` on `U`
  have hy' : ∀ s ∈ U, deriv y s = -(c * x s / w s) := by
    intro s hs
    have hv := r_mul_v_of hxd' hyd' hwd' hwd hen s
    have h1 := hψc s hs
    simp only [hψ] at h1
    have hr := hr0 s hs
    have hws := hw0 s
    field_simp
    have : Moments.r x y s * (deriv y s * w s + c * x s) = 0 := by
      linear_combination (w s) * hv - x s * h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hr
    · linarith
  -- `2y - c/w` is constant on `U`
  have hder : ∀ s, HasDerivAt (fun t => 2 * y t - c / w t)
      (2 * deriv y s - (0 * w s - c * deriv w s) / w s ^ 2) s := fun s =>
    ((hyd' s).hasDerivAt.const_mul 2).sub ((hasDerivAt_const s c).div (hwd' s).hasDerivAt (hw0 s))
  have hconst : ∀ s ∈ U, 2 * y s - c / w s = 2 * y ((a + b) / 2) - c / w ((a + b) / 2) := by
    intro s hs
    refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t _ => (hder t).differentiableAt.differentiableWithinAt) (fun t ht => ?_) hs hmid
    simp only [Pi.zero_apply]
    rw [(hder t).deriv, hy' t ht, hwd t]
    field_simp [hw0 t]
    ring
  refine ⟨2 * y ((a + b) / 2) - c / w ((a + b) / 2), c, fun s hs => ?_⟩
  linarith [hconst s hs]

/-- The quartic identity at one point of the arc. -/
theorem conic_quartic_at {E v c P₁ P₂ P₃ W X Y M M' N ν' : ℝ}
    (hN : N * W = 1) (hrel : P₁ + 2 * P₂ * M + P₃ * (M ^ 2 + N ^ 2) = 0)
    (hD : (2 * P₂ + 2 * P₃ * M) * M' + 2 * P₃ * N * ν' = 0)
    (hν' : ν' = -2 * X * N) (hM' : M' = 1 + 2 * Y * N)
    (hen : X ^ 2 + Y ^ 2 = E - W / 4) (hwave : 2 * Y = v + c * N) :
    (4 * P₂ ^ 2 - 4 * P₁ * P₃) + 2 * (4 * P₂ ^ 2 - 4 * P₁ * P₃) * v * N +
      ((4 * P₂ ^ 2 - 4 * P₁ * P₃) * (v ^ 2 + 2 * c) - 4 * P₃ ^ 2) * N ^ 2 +
      (2 * (4 * P₂ ^ 2 - 4 * P₁ * P₃) * v * c - 4 * P₃ ^ 2 * (2 * v - 1)) * N ^ 3 +
      ((4 * P₂ ^ 2 - 4 * P₁ * P₃) * c ^ 2 - 4 * P₃ ^ 2 * (2 * c + 4 * E)) * N ^ 4 = 0 := by
  set K := 4 * P₂ ^ 2 - 4 * P₁ * P₃ with hK
  set A := 2 * P₂ + 2 * P₃ * M with hA
  set B := 2 * P₃ * N with hB
  have h1 : A ^ 2 + B ^ 2 = K := by
    simp only [hA, hB, hK]
    linear_combination 4 * P₃ * hrel
  have h2 : A * M' + B * ν' = 0 := by
    simp only [hA, hB]
    linear_combination hD
  have h3 : K * M' ^ 2 = B ^ 2 * (M' ^ 2 + ν' ^ 2) := by
    linear_combination (-M' ^ 2) * h1 + (A * M' - B * ν') * h2
  have h4 : M' = 1 + v * N + c * N ^ 2 := by
    rw [hM']
    linear_combination N * hwave
  have h5 : M' ^ 2 + ν' ^ 2 = 1 + (2 * v - 1) * N + (2 * c + 4 * E) * N ^ 2 := by
    rw [hν', hM']
    linear_combination (4 * N ^ 2) * hen + 2 * N * hwave - N * hN
  rw [hK]
  linear_combination h3 - K * (M' + (1 + v * N + c * N ^ 2)) * h4 + B ^ 2 * h5

/-- Along an arc of the drifting travelling wave with `x ≠ 0`, no nontrivial relation
`P₁ + 2P₂m + P₃(m² + ν²) = 0` holds. -/
public theorem conic_coeffs_zero {E v c P₁ P₂ P₃ : ℝ} {w x y m : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : Differentiable ℝ w) (hm : Differentiable ℝ m)
    (hpos : ∀ s ∈ Set.Ioo a b, 0 < w s) (hwd : ∀ s ∈ Set.Ioo a b, deriv w s = 2 * w s * x s)
    (hmd : ∀ s ∈ Set.Ioo a b, deriv m s = 1 + 2 * y s / w s)
    (hen : ∀ s ∈ Set.Ioo a b, x s ^ 2 + y s ^ 2 = E - w s / 4)
    (hwave : ∀ s ∈ Set.Ioo a b, 2 * y s = v + c / w s)
    (hx : ∀ s ∈ Set.Ioo a b, x s ≠ 0)
    (hrel : ∀ s ∈ Set.Ioo a b, P₁ + 2 * P₂ * m s + P₃ * (m s ^ 2 + (w s)⁻¹ ^ 2) = 0) :
    P₁ = 0 ∧ P₂ = 0 ∧ P₃ = 0 := by
  set U := Set.Ioo a b with hU
  set K := 4 * P₂ ^ 2 - 4 * P₁ * P₃ with hK
  -- the derivative of the relation vanishes on `U`
  have hderiv : ∀ s ∈ U, (2 * P₂ + 2 * P₃ * m s) * deriv m s +
      2 * P₃ * (w s)⁻¹ * (-2 * x s * (w s)⁻¹) = 0 := by
    intro s hs
    have hw0 : w s ≠ 0 := (hpos s hs).ne'
    have hinv : HasDerivAt (fun t => (w t)⁻¹) (-deriv w s / w s ^ 2) s :=
      (hw s).hasDerivAt.inv hw0
    have hreld : HasDerivAt (fun t => P₁ + 2 * P₂ * m t + P₃ * (m t ^ 2 + (w t)⁻¹ ^ 2))
        (0 + 2 * P₂ * deriv m s + P₃ * (↑2 * m s ^ (2 - 1) * deriv m s +
          ↑2 * (w s)⁻¹ ^ (2 - 1) * (-deriv w s / w s ^ 2))) s :=
      ((hasDerivAt_const s P₁).add ((hm s).hasDerivAt.const_mul (2 * P₂))).add
        ((((hm s).hasDerivAt.pow 2).add (hinv.pow 2)).const_mul P₃)
    have hev : (fun t => P₁ + 2 * P₂ * m t + P₃ * (m t ^ 2 + (w t)⁻¹ ^ 2)) =ᶠ[nhds s]
        fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => hrel t ht
    have h0 := hreld.deriv
    rw [hev.deriv_eq, deriv_const] at h0
    rw [hwd s hs] at h0
    have : -(2 * w s * x s) / w s ^ 2 = -2 * x s * (w s)⁻¹ := by
      field_simp
    rw [this] at h0
    norm_num at h0
    linear_combination -h0
  -- the quartic in `ν = 1/w` vanishes on `ν(U)`
  have hquart : ∀ t ∈ (fun s => (w s)⁻¹) '' U,
      K + 2 * K * v * t + (K * (v ^ 2 + 2 * c) - 4 * P₃ ^ 2) * t ^ 2 +
        (2 * K * v * c - 4 * P₃ ^ 2 * (2 * v - 1)) * t ^ 3 +
        (K * c ^ 2 - 4 * P₃ ^ 2 * (2 * c + 4 * E)) * t ^ 4 = 0 := by
    rintro _ ⟨s, hs, rfl⟩
    have hw0 : w s ≠ 0 := (hpos s hs).ne'
    refine conic_quartic_at (W := w s) (X := x s) (Y := y s) (M := m s) (M' := deriv m s)
      (ν' := -2 * x s * (w s)⁻¹) (inv_mul_cancel₀ hw0) (hrel s hs) (hderiv s hs) rfl ?_
      (hen s hs) ?_
    · rw [hmd s hs]
      field_simp
    · rw [hwave s hs]
      field_simp
  -- `ν` is injective on `U`
  have hinj : Set.InjOn (fun s => (w s)⁻¹) U := by
    have hwinj : Set.InjOn w U := injOn_of_deriv_ne hw fun s hs => by
      rw [hwd s hs]
      have := hpos s hs
      have := hx s hs
      positivity
    intro s hs t ht hst
    exact hwinj hs ht (inv_injective hst)
  have hinf : ((fun s => (w s)⁻¹) '' U).Infinite :=
    (Set.infinite_image_iff hinj).mpr (Set.Ioo_infinite hab)
  obtain ⟨hK0, _, h2, _, _⟩ := PeriodicMoment.quartic_coeffs_zero hinf hquart
  have hP₃ : P₃ = 0 := by
    rw [hK0, zero_mul, zero_sub, neg_eq_zero] at h2
    have : P₃ ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hP₂ : P₂ = 0 := by
    rw [hK, hP₃, mul_zero, sub_zero] at hK0
    have : P₂ ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hmid : (a + b) / 2 ∈ U := ⟨by linarith, by linarith⟩
  have h := hrel _ hmid
  rw [hP₂, hP₃] at h
  refine ⟨?_, hP₂, hP₃⟩
  linarith

end QS.RankSlice
