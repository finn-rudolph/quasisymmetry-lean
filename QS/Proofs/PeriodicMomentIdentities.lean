module

public import QS.Defs.Moments
public import QS.Proofs.PeriodicMomentCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Identities for the data of `QS.IsPeriodicMomentSolution` that use only
smoothness, `w' = 2wx` and the energy relation `r = E - w/4`. With `u = x' + w/4`, `v = y'` and
`Q = 2Ey - S` one has `xu + yv = 0`, `xv - yu = -Q`, hence the global relations
`r u = y Q`, `r v = -x Q` without any division by `r`. -/

namespace QS

open scoped ContDiff

namespace PeriodicMoment

public theorem r_nonneg (x y : ℝ → ℝ) (s : ℝ) : 0 ≤ Moments.r x y s := by
  simp only [Moments.r]
  positivity

public theorem xy_zero_of_r_zero {x y : ℝ → ℝ} {s : ℝ} (hs : Moments.r x y s = 0) :
    x s = 0 ∧ y s = 0 := by
  simp only [Moments.r] at hs
  constructor <;> nlinarith [sq_nonneg (x s), sq_nonneg (y s)]

public theorem r_pos_of_x_ne {x y : ℝ → ℝ} {s : ℝ} (hs : x s ≠ 0) :
    0 < Moments.r x y s := by
  simp only [Moments.r]
  have := mul_self_pos.mpr hs
  nlinarith [sq_nonneg (y s)]

public theorem r_pos_of_ne {x y : ℝ → ℝ} {s : ℝ} (hs : ¬ (x s = 0 ∧ y s = 0)) :
    0 < Moments.r x y s := by
  rcases (r_nonneg x y s).lt_or_eq with h | h
  · exact h
  · exact absurd (xy_zero_of_r_zero h.symm) hs

public theorem S_eq_zero_of_r_zero (E : ℝ) {x y : ℝ → ℝ} {s : ℝ}
    (hs : Moments.r x y s = 0) : Moments.S E x y s = 0 := by
  obtain ⟨hx, hy⟩ := xy_zero_of_r_zero hs
  simp [Moments.S, hx, hy]

/-! Minimal hypotheses: these identities do not involve `m`, the two rows or periodicity, so
they also serve variants with a different drift of `m` (as in `BinormalSliceRigidity`). -/

section Minimal

variable {E : ℝ} {w x y : ℝ → ℝ}

public theorem smooth_r_of (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (Moments.r x y) := by
  show ContDiff ℝ ∞ (fun s => x s ^ 2 + y s ^ 2)
  fun_prop

public theorem smooth_S_of (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (Moments.S E x y) := by
  have hx1 : ContDiff ℝ ∞ (deriv x) := hx.deriv'
  have hy1 : ContDiff ℝ ∞ (deriv y) := hy.deriv'
  show ContDiff ℝ ∞
    (fun s => x s * deriv y s - y s * deriv x s + (E + (x s ^ 2 + y s ^ 2)) * y s)
  fun_prop

public theorem deriv_r_of (hw : Differentiable ℝ w) (hwd : ∀ s, deriv w s = 2 * w s * x s)
    (hen : ∀ s, Moments.r x y s = E - w s / 4) (s : ℝ) :
    deriv (Moments.r x y) s = -(w s * x s) / 2 := by
  rw [show Moments.r x y = fun s => E - w s / 4 from funext hen]
  have h1 : HasDerivAt (fun s => E - w s / 4) (0 - deriv w s / 4) s :=
    (hasDerivAt_const s E).sub ((hw s).hasDerivAt.div_const 4)
  rw [h1.deriv, hwd s]
  ring

/-- Derivative of the energy relation: `x (x' + w/4) + y y' = 0`. -/
public theorem energy_deriv_of (hx : Differentiable ℝ x) (hy : Differentiable ℝ y)
    (hw : Differentiable ℝ w) (hwd : ∀ s, deriv w s = 2 * w s * x s)
    (hen : ∀ s, Moments.r x y s = E - w s / 4) (s : ℝ) :
    x s * (deriv x s + w s / 4) + y s * deriv y s = 0 := by
  have h1 : HasDerivAt (fun t => x t ^ 2 + y t ^ 2)
      (↑2 * x s ^ (2 - 1) * deriv x s + ↑2 * y s ^ (2 - 1) * deriv y s) s :=
    ((hx s).hasDerivAt.pow 2).add ((hy s).hasDerivAt.pow 2)
  have h2 := deriv_r_of hw hwd hen s
  change deriv (fun t => x t ^ 2 + y t ^ 2) s = _ at h2
  rw [h1.deriv] at h2
  norm_num at h2
  linear_combination h2 / 2

/-- `x y' - y (x' + w/4) = -(2Ey - S)`, from the definition of `S` and the energy. -/
public theorem twist_of (hen : ∀ s, Moments.r x y s = E - w s / 4) (s : ℝ) :
    x s * deriv y s - y s * (deriv x s + w s / 4) = -(2 * E * y s - Moments.S E x y s) := by
  have he := hen s
  simp only [Moments.S]
  linear_combination (-y s) * he

public theorem r_mul_u_of (hx : Differentiable ℝ x) (hy : Differentiable ℝ y)
    (hw : Differentiable ℝ w) (hwd : ∀ s, deriv w s = 2 * w s * x s)
    (hen : ∀ s, Moments.r x y s = E - w s / 4) (s : ℝ) :
    Moments.r x y s * (deriv x s + w s / 4) = y s * (2 * E * y s - Moments.S E x y s) := by
  have h1 := energy_deriv_of hx hy hw hwd hen s
  have h2 := twist_of hen s
  simp only [Moments.r]
  linear_combination x s * h1 - y s * h2

public theorem r_mul_v_of (hx : Differentiable ℝ x) (hy : Differentiable ℝ y)
    (hw : Differentiable ℝ w) (hwd : ∀ s, deriv w s = 2 * w s * x s)
    (hen : ∀ s, Moments.r x y s = E - w s / 4) (s : ℝ) :
    Moments.r x y s * deriv y s = -(x s * (2 * E * y s - Moments.S E x y s)) := by
  have h1 := energy_deriv_of hx hy hw hwd hen s
  have h2 := twist_of hen s
  simp only [Moments.r]
  linear_combination y s * h1 + x s * h2

end Minimal

end PeriodicMoment

open PeriodicMoment

variable {L E g lam C α β p₀ p₁ p₂ p₃ : ℝ} {w x y m : ℝ → ℝ}

section
variable (h : IsPeriodicMomentSolution L E g lam C α β p₀ p₁ p₂ p₃ w x y m)
include h

public theorem IsPeriodicMomentSolution.diff_w : Differentiable ℝ w :=
  h.w_smooth.differentiable (by simp)

public theorem IsPeriodicMomentSolution.diff_x : Differentiable ℝ x :=
  h.x_smooth.differentiable (by simp)

public theorem IsPeriodicMomentSolution.diff_y : Differentiable ℝ y :=
  h.y_smooth.differentiable (by simp)

public theorem IsPeriodicMomentSolution.diff_m : Differentiable ℝ m :=
  h.m_smooth.differentiable (by simp)

public theorem IsPeriodicMomentSolution.smooth_dx : ContDiff ℝ ∞ (deriv x) :=
  h.x_smooth.deriv'

public theorem IsPeriodicMomentSolution.smooth_r : ContDiff ℝ ∞ (Moments.r x y) :=
  smooth_r_of h.x_smooth h.y_smooth

public theorem IsPeriodicMomentSolution.smooth_S : ContDiff ℝ ∞ (Moments.S E x y) :=
  smooth_S_of h.x_smooth h.y_smooth

public theorem IsPeriodicMomentSolution.periodic_S : Function.Periodic (Moments.S E x y) L := by
  intro s
  simp only [Moments.S, Moments.r, h.x_periodic s, h.y_periodic s,
    periodic_deriv h.x_periodic s, periodic_deriv h.y_periodic s]

public theorem IsPeriodicMomentSolution.deriv_r (s : ℝ) :
    deriv (Moments.r x y) s = -(w s * x s) / 2 :=
  deriv_r_of h.diff_w h.w_deriv h.energy s

/-- Derivative of the energy relation: `x (x' + w/4) + y y' = 0`. -/
public theorem IsPeriodicMomentSolution.energy_deriv (s : ℝ) :
    x s * (deriv x s + w s / 4) + y s * deriv y s = 0 :=
  energy_deriv_of h.diff_x h.diff_y h.diff_w h.w_deriv h.energy s

public theorem IsPeriodicMomentSolution.r_mul_u (s : ℝ) :
    Moments.r x y s * (deriv x s + w s / 4) = y s * (2 * E * y s - Moments.S E x y s) :=
  r_mul_u_of h.diff_x h.diff_y h.diff_w h.w_deriv h.energy s

public theorem IsPeriodicMomentSolution.r_mul_v (s : ℝ) :
    Moments.r x y s * deriv y s = -(x s * (2 * E * y s - Moments.S E x y s)) :=
  r_mul_v_of h.diff_x h.diff_y h.diff_w h.w_deriv h.energy s

end

end QS
