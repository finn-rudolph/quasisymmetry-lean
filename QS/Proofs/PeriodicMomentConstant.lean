module

public import QS.Proofs.PeriodicMomentIdentities
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! `PeriodicMomentRigidity` for a constant forcing polynomial, `p₁ = p₂ = p₃ = 0`. Periodicity
gives `S' ≡ 0` (`deriv_S_eq_zero_of_const`). The rest holds for every forcing polynomial once
`S' ≡ 0`. With `Q = 2Ey - S`, `F = wQ` has vanishing Wronskian with `r`. For a point `s₁` with
`r > 0` and `c = F(s₁)/r(s₁)`, the functions `ψ = F - c r`, `φ = x' + w/4 - c y/w`,
`χ = y' + c x/w` satisfy `r φ w = y ψ`, `r χ w = -x ψ`. Gluing across stops gives `φ = χ ≡ 0`
(`PeriodicMoment.stationary_S_moving`, which does not involve `m`). Then `x - c m/2` has
derivative `-w/4 < 0` and cannot be periodic (`rigid_of_stationary_S`). -/

namespace QS

open scoped ContDiff
open PeriodicMoment

variable {L E g lam C α β p₀ p₁ p₂ p₃ : ℝ} {w x y m : ℝ → ℝ}

/-- With constant forcing polynomial the first moment is stationary: `S' ≡ 0`. -/
public theorem IsPeriodicMomentSolution.deriv_S_eq_zero_of_const
    (h : IsPeriodicMomentSolution L E g lam C α β p₀ 0 0 0 w x y m) (s : ℝ) :
    deriv (Moments.S E x y) s = 0 := by
  have hS := h.smooth_S
  have hS1 : ContDiff ℝ ∞ (deriv (Moments.S E x y)) := hS.deriv'
  have hd1 : Differentiable ℝ (deriv (Moments.S E x y)) := hS1.differentiable (by simp)
  have hd0 : Differentiable ℝ (Moments.S E x y) := hS.differentiable (by simp)
  have h2 : ∀ s, deriv (deriv (Moments.S E x y)) s = -α := by
    intro s
    rw [h.first s]
    ring
  have hα : -α = 0 :=
    periodic_const_deriv_eq_zero h.period_pos (periodic_deriv h.periodic_S) hd1 h2
  have hc : ∀ s, deriv (Moments.S E x y) s = deriv (Moments.S E x y) 0 := by
    intro s
    exact is_const_of_deriv_eq_zero hd1 (fun t => by rw [h2 t, hα]) s 0
  have h0 : deriv (Moments.S E x y) 0 = 0 :=
    periodic_const_deriv_eq_zero h.period_pos h.periodic_S hd0 hc
  rw [hc s, h0]

/-- Period closure without `m`: if the first moment is stationary and
`r(s₁) ≠ 0` somewhere, a single pair of moving equations `x' = -w/4 + c y/w`, `y' = -c x/w`
holds on the whole line, across every stop `r = 0`, and `2y = v + c/w` with constant `v`.
Only smoothness, `w > 0`, `w' = 2wx` and the energy relation are used, so this also serves
drifts other than `m' = 2y/w` (as in `BinormalSliceRigidity`). -/
public theorem PeriodicMoment.stationary_S_moving {E : ℝ} {w x y : ℝ → ℝ}
    (hws : ContDiff ℝ ∞ w) (hxs : ContDiff ℝ ∞ x) (hys : ContDiff ℝ ∞ y)
    (hpos : ∀ s, 0 < w s) (hwd : ∀ s, deriv w s = 2 * w s * x s)
    (hen : ∀ s, Moments.r x y s = E - w s / 4)
    (hS' : ∀ s, deriv (Moments.S E x y) s = 0) {s₁ : ℝ} (hR₁ : Moments.r x y s₁ ≠ 0) :
    ∃ c v : ℝ, ∀ s, deriv x s = -(w s / 4) + c * y s / w s ∧
      deriv y s = -(c * x s / w s) ∧ 2 * y s = v + c / w s := by
  have hw0 : ∀ s, w s ≠ 0 := fun s => (hpos s).ne'
  have hwd' : Differentiable ℝ w := hws.differentiable (by simp)
  have hxd' : Differentiable ℝ x := hxs.differentiable (by simp)
  have hyd' : Differentiable ℝ y := hys.differentiable (by simp)
  have hSs : ContDiff ℝ ∞ (Moments.S E x y) := smooth_S_of hxs hys
  have hxs1 : ContDiff ℝ ∞ (deriv x) := hxs.deriv'
  have hys1 : ContDiff ℝ ∞ (deriv y) := hys.deriv'
  have hrs : ContDiff ℝ ∞ (Moments.r x y) := smooth_r_of hxs hys
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = w s₁ * (2 * E * y s₁ - Moments.S E x y s₁) / Moments.r x y s₁ :=
    ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ,
      ψ = fun s => w s * (2 * E * y s - Moments.S E x y s) - c * Moments.r x y s := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun s => deriv x s + w s / 4 - c * y s / w s := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ → ℝ, χ = fun s => deriv y s + c * x s / w s := ⟨_, rfl⟩
  have hψs : ContDiff ℝ ∞ ψ := by
    rw [hψ]
    fun_prop
  have hψd : Differentiable ℝ ψ := hψs.differentiable (by simp)
  have hψ2 : Continuous (deriv (deriv ψ)) := (hψs.iterate_deriv 2).continuous
  have hRd : Differentiable ℝ (Moments.r x y) := hrs.differentiable (by simp)
  have hR2 : Continuous (deriv (deriv (Moments.r x y))) := (hrs.iterate_deriv 2).continuous
  have hwc : Continuous w := hws.continuous
  have hφc : Continuous φ := by
    rw [hφ]
    exact (hxs1.continuous.add (hwc.div_const 4)).sub
      ((continuous_const.mul hys.continuous).div hwc hw0)
  have hχc : Continuous χ := by
    rw [hχ]
    exact hys1.continuous.add
      ((continuous_const.mul hxs.continuous).div hwc hw0)
  -- the Wronskian of `r` and `ψ` vanishes
  have hW : ∀ s, Moments.r x y s * deriv ψ s = deriv (Moments.r x y) s * ψ s := by
    intro s
    have hd : HasDerivAt ψ (deriv w s * (2 * E * y s - Moments.S E x y s) +
        w s * (2 * E * deriv y s - deriv (Moments.S E x y) s) -
        c * deriv (Moments.r x y) s) s := by
      rw [hψ]
      exact ((hwd' s).hasDerivAt.mul (((hyd' s).hasDerivAt.const_mul (2 * E)).sub
        (hSs.differentiable (by simp) s).hasDerivAt)).sub ((hRd s).hasDerivAt.const_mul c)
    rw [hd.deriv, hψ, hS' s, hwd s, deriv_r_of hwd' hwd hen s]
    have hv := r_mul_v_of hxd' hyd' hwd' hwd hen s
    have hen := hen s
    linear_combination (2 * E * w s) * hv +
      (2 * w s * x s * (2 * E * y s - Moments.S E x y s)) * hen
  -- `r φ w = y ψ` and `r χ w = -x ψ`
  have hφid : ∀ s, Moments.r x y s * φ s * w s = y s * ψ s := by
    intro s
    have hu := r_mul_u_of hxd' hyd' hwd' hwd hen s
    rw [hφ, hψ]
    simp only
    have : c * y s / w s * w s = c * y s := div_mul_cancel₀ _ (hw0 s)
    linear_combination (w s) * hu - Moments.r x y s * this
  have hχid : ∀ s, Moments.r x y s * χ s * w s = -(x s * ψ s) := by
    intro s
    have hv := r_mul_v_of hxd' hyd' hwd' hwd hen s
    rw [hχ, hψ]
    simp only
    have : c * x s / w s * w s = c * x s := div_mul_cancel₀ _ (hw0 s)
    linear_combination (w s) * hv + Moments.r x y s * this
  have hiff : ∀ s, Moments.r x y s ≠ 0 → (ψ s = 0 ↔ φ s = 0 ∧ χ s = 0) := by
    intro s hR
    constructor
    · intro h0
      have h1 := hφid s
      have h2 := hχid s
      rw [h0, mul_zero] at h1
      rw [h0, mul_zero, neg_zero] at h2
      constructor
      · rcases mul_eq_zero.mp h1 with h3 | h3
        · rcases mul_eq_zero.mp h3 with h4 | h4
          · exact absurd h4 hR
          · exact h4
        · exact absurd h3 (hw0 s)
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · rcases mul_eq_zero.mp h3 with h4 | h4
          · exact absurd h4 hR
          · exact h4
        · exact absurd h3 (hw0 s)
    · rintro ⟨h0, h1⟩
      have h2 := hφid s
      have h3 := hχid s
      rw [h0, mul_zero, zero_mul] at h2
      rw [h1, mul_zero, zero_mul] at h3
      by_contra hψ0
      have hy0 : y s = 0 := by
        rcases mul_eq_zero.mp h2.symm with h4 | h4
        · exact h4
        · exact absurd h4 hψ0
      have hx0 : x s = 0 := by
        have h5 : x s * ψ s = 0 := by linarith
        rcases mul_eq_zero.mp h5 with h4 | h4
        · exact h4
        · exact absurd h4 hψ0
      exact hR (by simp [Moments.r, hx0, hy0])
  -- at a stop where `φ` vanishes: `x' = -w/4 ≠ 0` and `r'' = w²/8`
  have hstop : ∀ s, Moments.r x y s = 0 → φ s = 0 →
      (∀ᶠ t in nhdsWithin s {s}ᶜ, Moments.r x y t ≠ 0) ∧
        deriv (deriv (Moments.r x y)) s ≠ 0 := by
    intro s hR hφs
    obtain ⟨hx0, hy0⟩ := xy_zero_of_r_zero hR
    have hdx : deriv x s = -(w s / 4) := by
      rw [hφ] at hφs
      simp only [hy0, mul_zero, zero_div, sub_zero] at hφs
      linarith
    have hdx0 : deriv x s ≠ 0 := by
      rw [hdx]
      have := hpos s
      intro h0
      linarith
    constructor
    · exact ((hxd' s).hasDerivAt.eventually_ne (c := 0) hdx0).mono
        fun t ht => (r_pos_of_x_ne ht).ne'
    · have hdr : deriv (Moments.r x y) = fun t => -(w t * x t) / 2 := funext (deriv_r_of hwd' hwd hen)
      have hd : HasDerivAt (fun t => -(w t * x t) / 2)
          (-(deriv w s * x s + w s * deriv x s) / 2) s :=
        ((hwd' s).hasDerivAt.mul (hxd' s).hasDerivAt).neg.div_const 2
      rw [hdr, hd.deriv, hx0, hdx]
      have := hpos s
      intro h0
      nlinarith
  have hψ₁ : ψ s₁ = 0 := by
    rw [hψ, hc]
    simp only
    field_simp
    ring
  have hall := clopen_glue hRd hψd hR2 hψ2 hφc hχc hW hiff hstop hR₁ hψ₁
  have hmov : ∀ s, deriv x s = -(w s / 4) + c * y s / w s ∧ deriv y s = -(c * x s / w s) := by
    intro s
    obtain ⟨h0, h1⟩ := hall s
    rw [hφ] at h0
    rw [hχ] at h1
    simp only at h0 h1
    constructor <;> linarith
  -- `2y - c/w` is constant
  have hk : ∀ s, 2 * y s - c / w s = 2 * y 0 - c / w 0 := by
    have hd : ∀ t, HasDerivAt (fun t => 2 * y t - c / w t)
        (2 * deriv y t - (0 * w t - c * deriv w t) / w t ^ 2) t := fun t =>
      ((hyd' t).hasDerivAt.const_mul 2).sub ((hasDerivAt_const t c).div (hwd' t).hasDerivAt (hw0 t))
    intro s
    refine is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => ?_) s 0
    rw [(hd t).deriv, (hmov t).2, hwd t]
    field_simp
    ring
  refine ⟨c, 2 * y 0 - c / w 0, fun s => ⟨(hmov s).1, (hmov s).2, ?_⟩⟩
  linarith [hk s]

/-- Period closure for every forcing polynomial: periodic data with a
stationary first moment `S' ≡ 0` have `x = y = 0`. Neither row of the system is used, only
smoothness, positivity, `w' = 2wx`, `m' = 2y/w`, the energy relation and periodicity of `x`
and `m`. -/
public theorem IsPeriodicMomentSolution.rigid_of_stationary_S
    (h : IsPeriodicMomentSolution L E g lam C α β p₀ p₁ p₂ p₃ w x y m)
    (hS' : ∀ s, deriv (Moments.S E x y) s = 0) :
    ∀ s, x s = 0 ∧ y s = 0 := by
  by_contra hne
  simp only [not_forall] at hne
  obtain ⟨s₁, hs₁⟩ := hne
  obtain ⟨c, _, hmov⟩ := stationary_S_moving h.w_smooth h.x_smooth h.y_smooth h.w_pos h.w_deriv
    h.energy hS' (r_pos_of_ne hs₁).ne'
  -- `x - c m / 2` is strictly decreasing and periodic
  have hG : ∀ s, HasDerivAt (fun t => x t - c / 2 * m t) (-(w s / 4)) s := by
    intro s
    have hd := (h.diff_x s).hasDerivAt.sub ((h.diff_m s).hasDerivAt.const_mul (c / 2))
    convert hd using 1
    rw [h.m_deriv s, (hmov s).1]
    ring
  have hanti : StrictAnti (fun t => x t - c / 2 * m t) := by
    apply strictAnti_of_deriv_neg
    intro s
    rw [(hG s).deriv]
    have := h.w_pos s
    linarith
  have hlt := hanti h.period_pos
  have hx := h.x_periodic 0
  have hm := h.m_periodic 0
  rw [zero_add] at hx hm
  simp only [hx, hm] at hlt
  exact lt_irrefl _ hlt

/-- `PeriodicMomentRigidity` for a constant forcing polynomial. -/
public theorem IsPeriodicMomentSolution.rigid_of_const
    (h : IsPeriodicMomentSolution L E g lam C α β p₀ 0 0 0 w x y m) :
    ∀ s, x s = 0 ∧ y s = 0 :=
  h.rigid_of_stationary_S h.deriv_S_eq_zero_of_const

end QS
