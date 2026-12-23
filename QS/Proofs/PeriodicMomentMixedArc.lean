module

public import QS.Proofs.PeriodicMomentIdentities
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
import QS.Proofs.TaylorFieldMixedArc
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A mixed arc in `PeriodicMomentRigidity` is an open interval on which `x y ≠ 0`.

With a nonconstant forcing polynomial the first moment `S` is constant on a mixed arc
(`mixed_arc_S_const`). The proof uses `mixed_arc_S_const_of_formal` in
`QS/Proofs/TaylorFieldMixedArc.lean`, which computes `S'` at every center of the arc from one
formal lemma in `ℝ⟦X⟧`. Once `S` is constant, the following argument excludes the arc
uniformly in `p₃`. `F = w(2Ey - S)` has vanishing Wronskian with `r`, so `F = c r` and
`x' = -w/4 + c y/w`, `y' = -c x/w`; then `h = 2y - c/w` is constant, `m' = ν(h + cν)` with
`ν = 1/w`, and `m'² + ν'² = 4Eν² - ν`. The first row gives
`Π = p₁ + 2p₂m + p₃(m² + ν²) - αν = 0`. With `A = Π_m`, `B = Π_ν` one has
`A² + B² = 4p₃Π + K`, `K = 4p₂² - 4p₁p₃ + α²`, and `A m' + B ν' = 0`, hence the quartic
identity `K ν²(h + cν)² = B²(4Eν² - ν)` along the arc. Its coefficients force `α = p₃ = 0`,
then `p₂ = 0` or `h = c = 0`, contradicting `(p₁,p₂,p₃) ≠ 0` or `y ≠ 0`. -/

namespace QS

open scoped ContDiff

namespace PeriodicMoment

/-- With a nonconstant forcing polynomial the first moment `S` is constant
on any open arc where the system holds and `x y ≠ 0`. -/
public theorem mixed_arc_S_const (E g lam C α β p₀ p₁ p₂ p₃ : ℝ) (w x y m : ℝ → ℝ) (a b : ℝ)
    (hw : ContDiff ℝ ∞ w) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hm : ContDiff ℝ ∞ m)
    (hE : 0 < E) (hpos : ∀ s ∈ Set.Ioo a b, 0 < w s)
    (hwd : ∀ s ∈ Set.Ioo a b, deriv w s = 2 * w s * x s)
    (hmd : ∀ s ∈ Set.Ioo a b, deriv m s = 2 * y s / w s)
    (hen : ∀ s ∈ Set.Ioo a b, Moments.r x y s = E - w s / 4)
    (h1 : ∀ s ∈ Set.Ioo a b, deriv (deriv (Moments.S E x y)) s =
      w s * (p₁ + 2 * p₂ * m s + p₃ * (m s ^ 2 + (w s)⁻¹ ^ 2)) - α)
    (h2 : ∀ s ∈ Set.Ioo a b, deriv (Moments.T E g lam C w x y m) s =
      w s * (p₀ + 2 * p₁ * m s + p₂ * (m s ^ 2 + (w s)⁻¹ ^ 2)) - β)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) (hab : a < b)
    (hxy : ∀ s ∈ Set.Ioo a b, x s ≠ 0 ∧ y s ≠ 0) :
    ∀ s ∈ Set.Ioo a b, deriv (Moments.S E x y) s = 0 :=
  mixed_arc_S_const_of_formal E g lam C α β p₀ p₁ p₂ p₃ w x y m a b hw hx hy hm hE hpos hwd hmd
    hen h1 h2 hp hab hxy

/-- A real polynomial of degree at most four vanishing on an infinite set is zero. -/
public theorem quartic_coeffs_zero {a b c d e : ℝ} {T : Set ℝ} (hT : T.Infinite)
    (h : ∀ t ∈ T, a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  open Polynomial in
  let p : ℝ[X] := C a + C b * X + C c * X ^ 2 + C d * X ^ 3 + C e * X ^ 4
  have hroot : T ⊆ {t | p.IsRoot t} := by
    intro t ht
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, p]
    simpa using h t ht
  have hp : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p (hT.mono hroot)
  have hc : ∀ n, p.coeff n = 0 := fun n => by rw [hp, Polynomial.coeff_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [p, Polynomial.coeff_X_pow, Polynomial.coeff_X] using hc 0
  · simpa [p, Polynomial.coeff_X_pow, Polynomial.coeff_X] using hc 1
  · simpa [p, Polynomial.coeff_X_pow, Polynomial.coeff_X] using hc 2
  · simpa [p, Polynomial.coeff_X_pow, Polynomial.coeff_X] using hc 3
  · simpa [p, Polynomial.coeff_X_pow, Polynomial.coeff_X] using hc 4

/-- A differentiable function whose derivative has no zero on an open interval is injective
there (Rolle). -/
public theorem injOn_of_deriv_ne {f : ℝ → ℝ} {a b : ℝ} (hf : Differentiable ℝ f)
    (hd : ∀ s ∈ Set.Ioo a b, deriv f s ≠ 0) : Set.InjOn f (Set.Ioo a b) := by
  have key : ∀ t ∈ Set.Ioo a b, ∀ u ∈ Set.Ioo a b, t < u → f t ≠ f u := by
    intro t ht u hu htu hfe
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero htu hf.continuous.continuousOn hfe
    exact hd c ⟨ht.1.trans hc.1, hc.2.trans hu.2⟩ hc0
  intro t ht u hu hfe
  rcases lt_trichotomy t u with h | h | h
  · exact absurd hfe (key t ht u hu h)
  · exact h
  · exact absurd hfe.symm (key u hu t ht h)

end PeriodicMoment

open PeriodicMoment

variable {L E g lam C α β p₀ p₁ p₂ p₃ : ℝ} {w x y m : ℝ → ℝ}

/-- From `mixed_arc_S_const`: with a nonconstant forcing polynomial no
open interval carries `x y ≠ 0`. -/
public theorem IsPeriodicMomentSolution.no_mixed_arc
    (h : IsPeriodicMomentSolution L E g lam C α β p₀ p₁ p₂ p₃ w x y m)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) {a b : ℝ} (hab : a < b)
    (hxy : ∀ s ∈ Set.Ioo a b, x s ≠ 0 ∧ y s ≠ 0) : False := by
  set J := Set.Ioo a b with hJ
  have hS1 : ∀ s ∈ J, deriv (Moments.S E x y) s = 0 :=
    mixed_arc_S_const E g lam C α β p₀ p₁ p₂ p₃ w x y m a b h.w_smooth h.x_smooth h.y_smooth
      h.m_smooth h.energy_pos (fun s _ => h.w_pos s) (fun s _ => h.w_deriv s)
      (fun s _ => h.m_deriv s) (fun s _ => h.energy s) (fun s _ => h.first s)
      (fun s _ => h.second s) hp hab hxy
  have hJn : ∀ s ∈ J, J ∈ nhds s := fun s hs => isOpen_Ioo.mem_nhds hs
  have hS2 : ∀ s ∈ J, deriv (deriv (Moments.S E x y)) s = 0 := by
    intro s hs
    have he : deriv (Moments.S E x y) =ᶠ[nhds s] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hJn s hs) hS1
    rw [he.deriv_eq]
    simp
  have hw0 : ∀ s, w s ≠ 0 := fun s => (h.w_pos s).ne'
  have hr0 : ∀ s ∈ J, Moments.r x y s ≠ 0 := fun s hs => (r_pos_of_x_ne (hxy s hs).1).ne'
  have hSs := h.smooth_S
  have hrs := h.smooth_r
  have hRd : Differentiable ℝ (Moments.r x y) := hrs.differentiable (by simp)
  -- the Wronskian of `r` and `F = w (2Ey - S)` vanishes on the arc
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun s => w s * (2 * E * y s - Moments.S E x y s) :=
    ⟨_, rfl⟩
  have hFd : ∀ s, HasDerivAt F (deriv w s * (2 * E * y s - Moments.S E x y s) +
      w s * (2 * E * deriv y s - deriv (Moments.S E x y) s)) s := by
    intro s
    rw [hF]
    exact (h.diff_w s).hasDerivAt.mul (((h.diff_y s).hasDerivAt.const_mul (2 * E)).sub
      (hSs.differentiable (by simp) s).hasDerivAt)
  have hW : ∀ s ∈ J, Moments.r x y s * deriv F s = deriv (Moments.r x y) s * F s := by
    intro s hs
    rw [(hFd s).deriv, hF, hS1 s hs, h.w_deriv s, h.deriv_r s]
    have hv := h.r_mul_v s
    have hen := h.energy s
    linear_combination (2 * E * w s) * hv +
      (2 * w s * x s * (2 * E * y s - Moments.S E x y s)) * hen
  obtain ⟨s₀, hs₀def⟩ : ∃ s₀ : ℝ, s₀ = (a + b) / 2 := ⟨_, rfl⟩
  have hs₀ : s₀ ∈ J := ⟨by linarith, by linarith⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = F s₀ / Moments.r x y s₀ := ⟨_, rfl⟩
  have hFc : ∀ s ∈ J, F s = c * Moments.r x y s := by
    intro s hs
    have := div_const_of_wronskian isOpen_Ioo isPreconnected_Ioo
      (fun t => (hFd t).differentiableAt) hRd hW hr0 hs hs₀
    rw [← hcdef, div_eq_iff (hr0 s hs)] at this
    exact this
  -- the moving equations on the arc
  have hxd : ∀ s ∈ J, deriv x s = -(w s / 4) + c * y s / w s := by
    intro s hs
    have hu := h.r_mul_u s
    have hFs := hFc s hs
    rw [hF] at hFs
    simp only at hFs
    have hq : c * Moments.r x y s * y s / w s = y s * (2 * E * y s - Moments.S E x y s) := by
      rw [← hFs]
      field_simp [hw0 s]
    have key : Moments.r x y s * (deriv x s - (-(w s / 4) + c * y s / w s)) = 0 := by
      linear_combination hu - hq
    rcases mul_eq_zero.mp key with h0 | h0
    · exact absurd h0 (hr0 s hs)
    · linarith
  have hyd : ∀ s ∈ J, deriv y s = -(c * x s / w s) := by
    intro s hs
    have hv := h.r_mul_v s
    have hFs := hFc s hs
    rw [hF] at hFs
    simp only at hFs
    have hq : c * Moments.r x y s * x s / w s = x s * (2 * E * y s - Moments.S E x y s) := by
      rw [← hFs]
      field_simp [hw0 s]
    have key : Moments.r x y s * (deriv y s + c * x s / w s) = 0 := by
      linear_combination hv + hq
    rcases mul_eq_zero.mp key with h0 | h0
    · exact absurd h0 (hr0 s hs)
    · linarith
  -- `2y - c/w` is constant on the arc
  have hk : ∀ s ∈ J, 2 * y s - c * (w s)⁻¹ = 2 * y s₀ - c * (w s₀)⁻¹ := by
    intro s hs
    have hd : ∀ t, HasDerivAt (fun t => 2 * y t - c * (w t)⁻¹)
        (2 * deriv y t - c * (-deriv w t / w t ^ 2)) t := fun t =>
      ((h.diff_y t).hasDerivAt.const_mul 2).sub
        (((h.diff_w t).hasDerivAt.inv (hw0 t)).const_mul c)
    refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_ hs hs₀
    intro t ht
    rw [(hd t).deriv, hyd t ht, h.w_deriv t]
    simp only [Pi.zero_apply]
    field_simp
    ring
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = 2 * y s₀ - c * (w s₀)⁻¹ := ⟨_, rfl⟩
  -- the first row on the arc: `Π = 0`, and its derivative
  have hPi : ∀ s ∈ J, p₁ + 2 * p₂ * m s + p₃ * (m s ^ 2 + (w s)⁻¹ ^ 2) - α * (w s)⁻¹ = 0 := by
    intro s hs
    have h1 := h.first s
    rw [hS2 s hs] at h1
    have hwν : w s * (w s)⁻¹ = 1 := mul_inv_cancel₀ (hw0 s)
    linear_combination (-(w s)⁻¹) * h1 -
      (p₁ + 2 * p₂ * m s + p₃ * (m s ^ 2 + (w s)⁻¹ ^ 2)) * hwν
  have hPid : ∀ s ∈ J, (2 * p₂ + 2 * p₃ * m s) * deriv m s +
      (2 * p₃ * (w s)⁻¹ - α) * (-(2 * x s * (w s)⁻¹)) = 0 := by
    intro s hs
    have hd : HasDerivAt
        (fun t => p₁ + 2 * p₂ * m t + p₃ * (m t ^ 2 + (w t)⁻¹ ^ 2) - α * (w t)⁻¹)
        (0 + 2 * p₂ * deriv m s + p₃ * (↑2 * m s ^ (2 - 1) * deriv m s +
          ↑2 * (w s)⁻¹ ^ (2 - 1) * (-deriv w s / w s ^ 2)) - α * (-deriv w s / w s ^ 2)) s :=
      (((hasDerivAt_const s p₁).add ((h.diff_m s).hasDerivAt.const_mul (2 * p₂))).add
        ((((h.diff_m s).hasDerivAt.pow 2).add
          (((h.diff_w s).hasDerivAt.inv (hw0 s)).pow 2)).const_mul p₃)).sub
        (((h.diff_w s).hasDerivAt.inv (hw0 s)).const_mul α)
    have he : (fun t => p₁ + 2 * p₂ * m t + p₃ * (m t ^ 2 + (w t)⁻¹ ^ 2) - α * (w t)⁻¹) =ᶠ[nhds s]
        fun _ => (0 : ℝ) := Filter.eventuallyEq_of_mem (hJn s hs) hPi
    have h0 := hd.deriv
    rw [he.deriv_eq, h.w_deriv s] at h0
    simp only [deriv_const, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h0
    have hwν : w s * (w s)⁻¹ = 1 := mul_inv_cancel₀ (hw0 s)
    linear_combination (-1 : ℝ) * h0 +
      (4 * p₃ * x s * (w s)⁻¹ ^ 2 - 2 * α * x s * (w s)⁻¹) * hwν
  -- the quartic identity along the arc
  have hquart : ∀ s ∈ J, α ^ 2 * (w s)⁻¹ +
      ((4 * p₂ ^ 2 - 4 * p₁ * p₃ + α ^ 2) * k ^ 2 - 4 * α * p₃ - 4 * E * α ^ 2) * (w s)⁻¹ ^ 2 +
      (2 * (4 * p₂ ^ 2 - 4 * p₁ * p₃ + α ^ 2) * k * c + 4 * p₃ ^ 2 + 16 * E * α * p₃) *
        (w s)⁻¹ ^ 3 +
      ((4 * p₂ ^ 2 - 4 * p₁ * p₃ + α ^ 2) * c ^ 2 - 16 * E * p₃ ^ 2) * (w s)⁻¹ ^ 4 = 0 := by
    intro s hs
    have hwν : w s * (w s)⁻¹ = 1 := mul_inv_cancel₀ (hw0 s)
    have e5 : deriv m s = (w s)⁻¹ * (k + c * (w s)⁻¹) := by
      rw [h.m_deriv s, hkdef, ← hk s hs]
      ring
    have e6 : deriv m s ^ 2 + (2 * x s * (w s)⁻¹) ^ 2 = 4 * E * (w s)⁻¹ ^ 2 - (w s)⁻¹ := by
      have hen := h.energy s
      simp only [Moments.r] at hen
      rw [h.m_deriv s]
      linear_combination (4 * (w s)⁻¹ ^ 2) * hen - (w s)⁻¹ * hwν
    have e7 := hPi s hs
    have e8 := hPid s hs
    linear_combination (2 * p₃ * (w s)⁻¹ - α) ^ 2 * e6 +
      ((2 * p₂ + 2 * p₃ * m s) * deriv m s - (2 * p₃ * (w s)⁻¹ - α) *
        (-(2 * x s * (w s)⁻¹))) * e8 -
      4 * p₃ * deriv m s ^ 2 * e7 -
      (4 * p₂ ^ 2 - 4 * p₁ * p₃ + α ^ 2) * (deriv m s + (w s)⁻¹ * (k + c * (w s)⁻¹)) * e5
  -- `1/w` is injective on the arc
  have hinj : Set.InjOn (fun t => (w t)⁻¹) J := by
    have hi := injOn_of_deriv_ne h.diff_w (a := a) (b := b) (fun s hs => by
      rw [h.w_deriv s]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (hw0 s)) (hxy s hs).1)
    intro t ht u hu htu
    simp only [inv_inj] at htu
    exact hi ht hu htu
  have hinf : ((fun t => (w t)⁻¹) '' J).Infinite := (Set.Ioo_infinite hab).image hinj
  obtain ⟨-, hα2, hc2, hd2, he2⟩ := quartic_coeffs_zero (a := 0) (b := α ^ 2)
    (c := (4 * p₂ ^ 2 - 4 * p₁ * p₃ + α ^ 2) * k ^ 2 - 4 * α * p₃ - 4 * E * α ^ 2)
    (d := 2 * (4 * p₂ ^ 2 - 4 * p₁ * p₃ + α ^ 2) * k * c + 4 * p₃ ^ 2 + 16 * E * α * p₃)
    (e := (4 * p₂ ^ 2 - 4 * p₁ * p₃ + α ^ 2) * c ^ 2 - 16 * E * p₃ ^ 2) hinf (by
    rintro _ ⟨t, ht, rfl⟩
    have := hquart t ht
    linear_combination this)
  have hα : α = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hα2
  rw [hα] at hc2 hd2 he2
  -- `K k² = 0`, hence `K k = 0`, hence `p₃ = 0`
  have hKk : (4 * p₂ ^ 2 - 4 * p₁ * p₃ + 0 ^ 2) * k = 0 := by
    have : ((4 * p₂ ^ 2 - 4 * p₁ * p₃ + 0 ^ 2) * k) ^ 2 = 0 := by
      linear_combination (4 * p₂ ^ 2 - 4 * p₁ * p₃ + 0 ^ 2) * hc2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have hp₃ : p₃ = 0 := by
    have : p₃ ^ 2 = 0 := by linear_combination hd2 / 4 - c / 2 * hKk
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  rw [hp₃] at hc2 he2
  by_cases hp₂ : p₂ = 0
  · -- then `Π = p₁`, so `p₁ = 0`
    have := hPi s₀ hs₀
    rw [hp₂, hp₃, hα] at this
    exact hp ⟨by linarith, hp₂, hp₃⟩
  · have hc0 : c = 0 := by
      have : (p₂ * c) ^ 2 = 0 := by linear_combination he2 / 4
      rcases mul_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this) with h0 | h0
      · exact absurd h0 hp₂
      · exact h0
    have hk0 : k = 0 := by
      have : (p₂ * k) ^ 2 = 0 := by linear_combination hc2 / 4
      rcases mul_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this) with h0 | h0
      · exact absurd h0 hp₂
      · exact h0
    have : 2 * y s₀ = 0 := by
      have := hkdef
      rw [hk0, hc0, zero_mul, sub_zero] at this
      linarith
    exact (hxy s₀ hs₀).2 (by linarith)

end QS
