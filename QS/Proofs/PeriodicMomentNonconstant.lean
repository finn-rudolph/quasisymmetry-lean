module

public import QS.Proofs.PeriodicMomentIdentities
public import QS.Proofs.PeriodicMomentMixedArc
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! `PeriodicMomentRigidity` for a nonconstant forcing polynomial, `(p₁, p₂, p₃) ≠ 0`.

No open arc carries `x y ≠ 0` (`IsPeriodicMomentSolution.no_mixed_arc`, from
`PeriodicMoment.mixed_arc_S_const`). On an interval with `x ≠ 0` one has `y = 0`, the first
row forces `p₃ = α = 0`, `p₁ + 2p₂m = 0`, and the squared second row is a quartic identity in
`ν = 1/w` forcing `g = p₂ = 0`. Hence `x ≡ 0`, `w` and `y²` are constant, and periodicity of
`m` with `m' = 2y/w` gives `y ≡ 0`. -/

namespace QS

open scoped ContDiff
open PeriodicMoment

variable {L E g lam C α β p₀ p₁ p₂ p₃ : ℝ} {w x y m : ℝ → ℝ}

/-- On an open interval where `x ≠ 0` and `y = 0`, the two rows force `p₁ = p₂ = p₃ = 0`. -/
private theorem const_of_x_arc
    (h : IsPeriodicMomentSolution L E g lam C α β p₀ p₁ p₂ p₃ w x y m) {a b s₀ : ℝ}
    (hs₀ : s₀ ∈ Set.Ioo a b)
    (hxI : ∀ t ∈ Set.Ioo a b, 0 < x t * x s₀) (hyI : ∀ t ∈ Set.Ioo a b, y t = 0) :
    p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0 := by
  set I := Set.Ioo a b with hIdef
  have hab : a < b := hs₀.1.trans hs₀.2
  have hxne : ∀ t ∈ I, x t ≠ 0 := by
    intro t ht hx
    have := hxI t ht
    rw [hx, zero_mul] at this
    exact lt_irrefl _ this
  have hw0 : ∀ t, w t ≠ 0 := fun t => (h.w_pos t).ne'
  have hInhds : ∀ t ∈ I, I ∈ nhds t := fun t ht => isOpen_Ioo.mem_nhds ht
  -- y' = 0, m constant, S ≡ 0 near every point of I
  have hdy : ∀ t ∈ I, deriv y t = 0 := by
    intro t ht
    have he : y =ᶠ[nhds t] fun _ => (0 : ℝ) := Filter.eventuallyEq_of_mem (hInhds t ht) hyI
    rw [he.deriv_eq]
    simp
  have hmI : ∀ t ∈ I, m t = m s₀ := by
    intro t ht
    refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      h.diff_m.differentiableOn ?_ ht hs₀
    intro u hu
    simp [h.m_deriv u, hyI u hu]
  have hdx : ∀ t ∈ I, deriv x t = -(w t / 4) := by
    intro t ht
    have he := h.energy_deriv t
    rw [hyI t ht, zero_mul, add_zero] at he
    rcases mul_eq_zero.mp he with h0 | h0
    · exact absurd h0 (hxne t ht)
    · linarith
  have hS0 : ∀ t ∈ I, Moments.S E x y t = 0 := by
    intro t ht
    simp [Moments.S, hyI t ht, hdy t ht]
  have hSe : ∀ t ∈ I, Moments.S E x y =ᶠ[nhds t] fun _ => (0 : ℝ) := fun t ht =>
    Filter.eventuallyEq_of_mem (hInhds t ht) hS0
  have hdS : ∀ t ∈ I, deriv (Moments.S E x y) t = 0 := by
    intro t ht
    rw [(hSe t ht).deriv_eq]
    simp
  have hddS : ∀ t ∈ I, deriv (deriv (Moments.S E x y)) t = 0 := by
    intro t ht
    rw [(hSe t ht).deriv.deriv_eq]
    simp
  -- T = g / w on I
  have hT : ∀ t ∈ I, Moments.T E g lam C w x y m t = g / w t := by
    intro t ht
    simp only [Moments.T, Moments.G, hyI t ht, hdy t ht, hdx t ht, hS0 t ht, hdS t ht]
    ring
  have hdT : ∀ t ∈ I, deriv (Moments.T E g lam C w x y m) t = -(2 * g * x t / w t) := by
    intro t ht
    have he : Moments.T E g lam C w x y m =ᶠ[nhds t] fun u => g / w u :=
      Filter.eventuallyEq_of_mem (hInhds t ht) hT
    have hd : HasDerivAt (fun u => g / w u) ((0 * w t - g * deriv w t) / w t ^ 2) t :=
      (hasDerivAt_const t g).div (h.diff_w t).hasDerivAt (hw0 t)
    rw [he.deriv_eq, hd.deriv, h.w_deriv t]
    field_simp
    ring
  -- w is injective on I
  have hinj : Set.InjOn (fun t => (w t)⁻¹) I := by
    have hmono : StrictMonoOn (fun t => w t * x s₀) I := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo a b)
      · exact (h.w_smooth.continuous.mul continuous_const).continuousOn
      · intro t ht
        rw [interior_Ioo] at ht
        have hd : HasDerivAt (fun t => w t * x s₀) (deriv w t * x s₀) t :=
          (h.diff_w t).hasDerivAt.mul_const _
        rw [hd.deriv, h.w_deriv t]
        have := hxI t ht
        have := h.w_pos t
        have : 0 < 2 * w t * (x t * x s₀) := by positivity
        linarith
    intro t ht u hu htu
    simp only [inv_inj] at htu
    exact hmono.injOn ht hu (by simp only [htu])
  have hinf : ((fun t => (w t)⁻¹) '' I).Infinite := (Set.Ioo_infinite hab).image hinj
  -- first row: a quadratic in ν = 1/w
  have hfirst := quartic_coeffs_zero (a := p₁ + 2 * p₂ * m s₀ + p₃ * m s₀ ^ 2) (b := -α)
    (c := p₃) (d := 0) (e := 0) hinf (by
      rintro _ ⟨t, ht, rfl⟩
      have h1 := h.first t
      rw [hddS t ht, hmI t ht] at h1
      have hwν : w t * (w t)⁻¹ = 1 := mul_inv_cancel₀ (hw0 t)
      linear_combination (-(w t)⁻¹) * h1 -
        (p₁ + 2 * p₂ * m s₀ + p₃ * m s₀ ^ 2 + p₃ * (w t)⁻¹ ^ 2) * hwν)
  obtain ⟨hA, hα, hp₃, -, -⟩ := hfirst
  -- second row, squared: a quartic in ν
  have hsecond := quartic_coeffs_zero
    (a := (p₀ + 2 * p₁ * m s₀ + p₂ * m s₀ ^ 2) ^ 2)
    (b := -2 * (p₀ + 2 * p₁ * m s₀ + p₂ * m s₀ ^ 2) * β)
    (c := β ^ 2 + 2 * (p₀ + 2 * p₁ * m s₀ + p₂ * m s₀ ^ 2) * p₂)
    (d := -2 * β * p₂ + g ^ 2) (e := p₂ ^ 2 - 4 * E * g ^ 2) hinf (by
      rintro _ ⟨t, ht, rfl⟩
      have h2 := h.second t
      rw [hdT t ht, hmI t ht] at h2
      have hwν : w t * (w t)⁻¹ = 1 := mul_inv_cancel₀ (hw0 t)
      have hen := h.energy t
      simp only [Moments.r, hyI t ht] at hen
      linear_combination (-(w t)⁻¹ * ((w t)⁻¹ * (w t * (p₀ + 2 * p₁ * m s₀ + p₂ *
          (m s₀ ^ 2 + (w t)⁻¹ ^ 2)) - β + 2 * g * x t / w t) - (w t * (w t)⁻¹ - 1) *
          (p₀ + 2 * p₁ * m s₀ + p₂ * (m s₀ ^ 2 + (w t)⁻¹ ^ 2)) -
          4 * g * x t * (w t)⁻¹ ^ 2)) * h2 +
        (-((w t)⁻¹ * (w t * (p₀ + 2 * p₁ * m s₀ + p₂ * (m s₀ ^ 2 + (w t)⁻¹ ^ 2)) - β +
          2 * g * x t / w t) - (w t * (w t)⁻¹ - 1) *
          (p₀ + 2 * p₁ * m s₀ + p₂ * (m s₀ ^ 2 + (w t)⁻¹ ^ 2)) -
          4 * g * x t * (w t)⁻¹ ^ 2) * (p₀ + 2 * p₁ * m s₀ + p₂ * (m s₀ ^ 2 + (w t)⁻¹ ^ 2)) -
          g ^ 2 * (w t)⁻¹ ^ 3) * hwν +
        (4 * g ^ 2 * (w t)⁻¹ ^ 4) * hen)
  obtain ⟨hK, -, hc2, hd2, he2⟩ := hsecond
  have hK0 : p₀ + 2 * p₁ * m s₀ + p₂ * m s₀ ^ 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hK
  rw [hK0] at hc2
  have hβ : β = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
  rw [hβ] at hd2
  have hg : g = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
  rw [hg] at he2
  have hp₂ : p₂ = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
  rw [hp₂, hp₃] at hA
  exact ⟨by linarith, hp₂, hp₃⟩

/-- `PeriodicMomentRigidity` for a nonconstant forcing polynomial, from `no_mixed_arc`. -/
public theorem IsPeriodicMomentSolution.rigid_of_nonconst
    (h : IsPeriodicMomentSolution L E g lam C α β p₀ p₁ p₂ p₃ w x y m)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) : ∀ s, x s = 0 ∧ y s = 0 := by
  have hmixed : ∀ a b, a < b → ¬ ∀ s ∈ Set.Ioo a b, x s ≠ 0 ∧ y s ≠ 0 := fun _ _ hab hxy =>
    h.no_mixed_arc hp hab hxy
  -- x vanishes identically
  have hx : ∀ s, x s = 0 := by
    intro s₀
    by_contra hx0
    have hc : Continuous (fun t => x t * x s₀) := h.x_smooth.continuous.mul continuous_const
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hc) s₀
      (show (0 : ℝ) < x s₀ * x s₀ from mul_self_pos.mpr hx0)
    have hxI : ∀ t ∈ Set.Ioo (s₀ - ε) (s₀ + ε), 0 < x t * x s₀ := fun t ht =>
      hsub (by rw [Real.ball_eq_Ioo]; exact ht)
    have hxne : ∀ t ∈ Set.Ioo (s₀ - ε) (s₀ + ε), x t ≠ 0 := by
      intro t ht hxt
      have := hxI t ht
      rw [hxt, zero_mul] at this
      exact lt_irrefl _ this
    have hyI : ∀ t ∈ Set.Ioo (s₀ - ε) (s₀ + ε), y t = 0 := by
      intro t ht
      by_contra hyt
      obtain ⟨δ, hδ, hyb⟩ := Metric.isOpen_iff.mp
        (isOpen_ne_fun h.y_smooth.continuous continuous_const) t hyt
      obtain ⟨δ', hδ', hIb⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
      apply hmixed (t - min δ δ') (t + min δ δ') (by have := lt_min hδ hδ'; linarith)
      intro u hu
      have hub : u ∈ Metric.ball t (min δ δ') := by rw [Real.ball_eq_Ioo]; exact hu
      exact ⟨hxne u (hIb (Metric.ball_subset_ball (min_le_right _ _) hub)),
        hyb (Metric.ball_subset_ball (min_le_left _ _) hub)⟩
    exact hp (const_of_x_arc h ⟨by linarith, by linarith⟩ hxI hyI)
  -- then `w` and `y` are constant, and the periodic shear forces `y = 0`
  intro s
  refine ⟨hx s, ?_⟩
  have hdw : ∀ t, deriv w t = 0 := fun t => by rw [h.w_deriv t, hx t, mul_zero]
  have hwc : ∀ t, w t = w 0 := fun t => is_const_of_deriv_eq_zero h.diff_w hdw t 0
  by_contra hys
  have hy2 : ∀ t, y t ^ 2 = y s ^ 2 := by
    intro t
    have h1 := h.energy t
    have h2 := h.energy s
    simp only [Moments.r, hx t, hx s, hwc t, hwc s] at h1 h2
    linarith
  have hyne : ∀ t, y t ≠ 0 := by
    intro t hyt
    have := hy2 t
    rw [hyt] at this
    exact hys (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith))
  have hdy : ∀ t, deriv y t = 0 := by
    intro t
    have he := h.energy_deriv t
    rw [hx t, zero_mul, zero_add] at he
    rcases mul_eq_zero.mp he with h0 | h0
    · exact absurd h0 (hyne t)
    · exact h0
  have hyc : ∀ t, y t = y s := fun t => is_const_of_deriv_eq_zero h.diff_y hdy t s
  have hm' : ∀ t, deriv m t = 2 * y s / w 0 := fun t => by rw [h.m_deriv t, hyc t, hwc t]
  have h0 := periodic_const_deriv_eq_zero h.period_pos h.m_periodic h.diff_m hm'
  rcases div_eq_zero_iff.mp h0 with h0 | h0
  · exact hys (by linarith)
  · exact (h.w_pos 0).ne' h0

end QS
