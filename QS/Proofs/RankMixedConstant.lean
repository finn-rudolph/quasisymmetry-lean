module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The constant-curvature step of `BinormalMixedRigidity`.

At constant `w = k²` (so `x = Dk/k = 0`) the undivided equations reduce to `y y' = -e w m / 4`
(from `R₂₁`), `m' = 1 + 2y/w` (tilt) and `(w/4) y'' = φ(m, y)` (from `R₃₂`), where `φ` is
quadratic in `m` with `m²` coefficient `γ = 3 v w ≠ 0`. Then `F = m² + 4y²/(ew) + 16y³/(3ew²)`
is a first integral, and eliminating `m` gives a polynomial `P` of degree twelve in `y`, with
leading coefficient `(1024 γ / (3 e w³))² ≠ 0`, vanishing on `y(J)`. On a preconnected set `y`
is therefore constant.

The top term `3 v w m²` of `φ` gives the unique degree-six term of `Λ`. Only `v ≠ 0` (including
the equality case `v = e²/8`) is used; no division by `y`, `y'` or `G` occurs. -/

@[expose] public section

namespace QS.RankMixed

open Polynomial
open scoped ContDiff

noncomputable section

/-- `m²` as a polynomial in `y` on the first integral `F = c₀`. -/
def msq (c₀ e w : ℝ) : ℝ[X] :=
  C c₀ - C (4 / (e * w)) * X ^ 2 - C (16 / (3 * e * w ^ 2)) * X ^ 3

/-- `Λ(y) = (64 β y³ / w) m`, expanded in monomials. -/
def lam (c₀ e w α₀ α₁ α₂ γ : ℝ) : ℝ[X] :=
  C (-e ^ 2 * w ^ 2 * c₀) + C (-4 * e * w + e ^ 2 * w ^ 2 * (4 / (e * w))) * X ^ 2 +
    C (-8 * e - 64 / w * (α₀ + γ * c₀) + e ^ 2 * w ^ 2 * (16 / (3 * e * w ^ 2))) * X ^ 3 +
    C (-(64 / w) * α₁) * X ^ 4 + C (-(64 / w) * (α₂ - γ * (4 / (e * w)))) * X ^ 5 +
    C (64 / w * γ * (16 / (3 * e * w ^ 2))) * X ^ 6

/-- The eliminant `Λ² - (64β/w)² y⁶ m²`. -/
def elim (c₀ e w α₀ α₁ α₂ β γ : ℝ) : ℝ[X] :=
  lam c₀ e w α₀ α₁ α₂ γ ^ 2 - C ((64 * β / w) ^ 2) * (X ^ 6 * msq c₀ e w)

theorem lam_natDegree (c₀ e w α₀ α₁ α₂ γ : ℝ) : (lam c₀ e w α₀ α₁ α₂ γ).natDegree ≤ 6 := by
  unfold lam
  compute_degree

theorem lam_coeff_six (c₀ e w α₀ α₁ α₂ γ : ℝ) :
    (lam c₀ e w α₀ α₁ α₂ γ).coeff 6 = 64 / w * γ * (16 / (3 * e * w ^ 2)) := by
  simp only [lam, coeff_add, coeff_C_mul_X_pow, coeff_C]
  norm_num

theorem elim_coeff_twelve (c₀ e w α₀ α₁ α₂ β γ : ℝ) :
    (elim c₀ e w α₀ α₁ α₂ β γ).coeff 12 = (64 / w * γ * (16 / (3 * e * w ^ 2))) ^ 2 := by
  have h := coeff_pow_of_natDegree_le (m := 2) (lam_natDegree c₀ e w α₀ α₁ α₂ γ)
  norm_num at h
  rw [elim, coeff_sub, h, lam_coeff_six, coeff_C_mul, coeff_X_pow_mul']
  simp only [msq, coeff_sub, coeff_C_mul_X_pow, coeff_C]
  norm_num

theorem elim_ne_zero {c₀ e w α₀ α₁ α₂ β γ : ℝ} (he : e ≠ 0) (hw : w ≠ 0) (hγ : γ ≠ 0) :
    elim c₀ e w α₀ α₁ α₂ β γ ≠ 0 := by
  intro h
  have h12 := elim_coeff_twelve c₀ e w α₀ α₁ α₂ β γ
  rw [h, coeff_zero] at h12
  have : 64 / w * γ * (16 / (3 * e * w ^ 2)) ≠ 0 := by
    have : (3 : ℝ) ≠ 0 := by norm_num
    positivity
  exact this (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h12.symm)

theorem eval_msq (c₀ e w t : ℝ) :
    (msq c₀ e w).eval t = c₀ - 4 / (e * w) * t ^ 2 - 16 / (3 * e * w ^ 2) * t ^ 3 := by
  simp [msq]

theorem eval_lam (c₀ e w α₀ α₁ α₂ γ t : ℝ) :
    (lam c₀ e w α₀ α₁ α₂ γ).eval t =
      -4 * e * t ^ 2 * (w + 2 * t) -
        64 / w * t ^ 3 * (α₀ + α₁ * t + α₂ * t ^ 2 + γ * (msq c₀ e w).eval t) -
        e ^ 2 * w ^ 2 * (msq c₀ e w).eval t := by
  simp [lam, msq]
  ring

/-- The pointwise elimination: the values of `y, y', y'', m, m'` at one point satisfying the undivided
equations and the first integral `F = c₀` give a root of the eliminant. -/
theorem elim_eval_eq_zero {c₀ e w α₀ α₁ α₂ β γ t t' t'' μ μ' : ℝ} (hw : w ≠ 0)
    (h1 : t * t' = -e * w * μ / 4)
    (hb : t' * t' + t * t'' = -e * w * μ' / 4)
    (h2 : μ' = 1 + 2 * t / w)
    (h3 : w / 4 * t'' = α₀ + α₁ * t + α₂ * t ^ 2 + β * μ + γ * μ ^ 2)
    (hF : μ ^ 2 + 4 * t ^ 2 / (e * w) + 16 * t ^ 3 / (3 * e * w ^ 2) = c₀) :
    (elim c₀ e w α₀ α₁ α₂ β γ).eval t = 0 := by
  have hp : μ ^ 2 = (msq c₀ e w).eval t := by
    rw [eval_msq]
    linear_combination hF
  have key : 64 * β / w * t ^ 3 * μ = (lam c₀ e w α₀ α₁ α₂ γ).eval t := by
    rw [eval_lam, ← hp]
    linear_combination (norm := skip) (-64 * t ^ 3 / w) * h3 + (16 * t ^ 2) * hb +
      (-16 * (t * t' - e * w * μ / 4)) * h1 + (-4 * e * w * t ^ 2) * h2
    field_simp
    ring
  rw [elim, eval_sub, eval_pow, eval_mul, eval_C, eval_mul, eval_pow, eval_X, ← key, ← hp]
  ring

/-- The constant-curvature step: on a preconnected open set, the undivided equations at constant
`w` force `y` to be constant. Here `γ ≠ 0` is the coefficient of `m²` in `φ`, `3 v w` in
`BinormalMixedRigidity`. -/
theorem const_of_ode {J : Set ℝ} (hJ : IsOpen J) (hc : IsPreconnected J)
    {y m : ℝ → ℝ} {e w α₀ α₁ α₂ β γ : ℝ} (he : e ≠ 0) (hw : w ≠ 0) (hγ : γ ≠ 0)
    (hy : ContDiffOn ℝ 2 y J) (hm : DifferentiableOn ℝ m J)
    (h1 : ∀ l ∈ J, y l * deriv y l = -e * w * m l / 4)
    (h2 : ∀ l ∈ J, deriv m l = 1 + 2 * y l / w)
    (h3 : ∀ l ∈ J, w / 4 * deriv (deriv y) l =
      α₀ + α₁ * y l + α₂ * y l ^ 2 + β * m l + γ * m l ^ 2) :
    ∀ l ∈ J, ∀ l' ∈ J, y l = y l' := by
  intro l₀ hl₀ l' hl'
  have hyd : ∀ l ∈ J, DifferentiableAt ℝ y l := fun l hl =>
    (hy.differentiableOn (by norm_num)).differentiableAt (hJ.mem_nhds hl)
  have hy'd : ∀ l ∈ J, DifferentiableAt ℝ (deriv y) l := fun l hl =>
    ((hy.deriv_of_isOpen hJ (m := 1) (by norm_num)).differentiableOn (by norm_num)).differentiableAt
      (hJ.mem_nhds hl)
  have hmd : ∀ l ∈ J, DifferentiableAt ℝ m l := fun l hl => hm.differentiableAt (hJ.mem_nhds hl)
  -- the first integral
  set F : ℝ → ℝ := fun l => m l ^ 2 + 4 * y l ^ 2 / (e * w) + 16 * y l ^ 3 / (3 * e * w ^ 2) with hFdef
  have hFd : ∀ l ∈ J, HasDerivAt F (2 * m l * deriv m l + 4 * (2 * y l * deriv y l) / (e * w) +
      16 * (3 * y l ^ 2 * deriv y l) / (3 * e * w ^ 2)) l := by
    intro l hl
    have a := (hmd l hl).hasDerivAt.pow 2
    have b := (((hyd l hl).hasDerivAt.pow 2).const_mul 4).div_const (e * w)
    have c := (((hyd l hl).hasDerivAt.pow 3).const_mul 16).div_const (3 * e * w ^ 2)
    convert (a.add b).add c using 1
    push_cast
    ring
  have hF0 : ∀ l ∈ J, deriv F l = 0 := by
    intro l hl
    rw [(hFd l hl).deriv, h2 l hl]
    have := h1 l hl
    linear_combination (norm := skip) (8 / (e * w) + 16 * y l / (e * w ^ 2)) * this
    field_simp
    ring
  have hFc : ∀ l ∈ J, F l = F l₀ := fun l hl =>
    hJ.is_const_of_deriv_eq_zero hc (fun t ht => (hFd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => hF0 t ht) hl hl₀
  -- every value of y on J is a root of the eliminant
  have hroot : ∀ l ∈ J, (elim (F l₀) e w α₀ α₁ α₂ β γ).IsRoot (y l) := by
    intro l hl
    have hb : deriv y l * deriv y l + y l * deriv (deriv y) l = -e * w * deriv m l / 4 := by
      have heq : (fun t => y t * deriv y t) =ᶠ[nhds l] (fun t => -e * w * m t / 4) :=
        Filter.eventuallyEq_of_mem (hJ.mem_nhds hl) fun t ht => h1 t ht
      have := heq.deriv_eq
      rw [deriv_fun_mul (hyd l hl) (hy'd l hl)] at this
      rw [this, deriv_div_const, deriv_const_mul _ (hmd l hl)]
    exact elim_eval_eq_zero hw (h1 l hl) hb (h2 l hl) (h3 l hl) (hFc l hl)
  by_contra hne
  apply elim_ne_zero (c₀ := F l₀) (α₀ := α₀) (α₁ := α₁) (α₂ := α₂) (β := β) he hw hγ
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hcont : ContinuousOn y J := hy.continuousOn
  have hsub : ∀ a ∈ J, ∀ b ∈ J, Set.Icc (y a) (y b) ⊆ {r | (elim (F l₀) e w α₀ α₁ α₂ β γ).IsRoot r} := by
    intro a ha b hb r hr
    obtain ⟨t, ht, rfl⟩ := hc.intermediate_value ha hb hcont hr
    exact hroot t ht
  rcases lt_or_gt_of_ne hne with h | h
  · exact (Set.Icc_infinite h).mono (hsub l₀ hl₀ l' hl')
  · exact (Set.Icc_infinite h).mono (hsub l' hl' l₀ hl₀)

end

end QS.RankMixed

end
