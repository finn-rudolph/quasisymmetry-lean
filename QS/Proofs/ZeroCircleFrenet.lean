module

public import QS.Defs.PhysicalMoments
public import QS.Statements.PeriodicMomentRigidity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! From the periodic moments of `ZeroHessianMoments` to constant Frenet data
(`statements/ZeroHessianCircle.md`).

The solution field in `HasPhysicalMoments` meets the hypotheses of `PeriodicMomentRigidity`.
Therefore `x = k'/k` and `y = τ - λ/2` vanish, so `w = k²` has zero derivative and is
constant, `k > 0` is constant and the torsion is `λ/2`. -/

public section

namespace QS.ZeroCircle

open scoped ContDiff

/-- **Constant Frenet data from the periodic moments via `PeriodicMomentRigidity`.** -/
theorem hasConstantFrenetData_of_moments (h10 : PeriodicMomentRigidity) {B : E3 → E3}
    {Ψ : E3 → ℝ} {η : ℝ → E3} {P A₀ E lam γ : ℝ} {m : ℝ → ℝ} {α β a₄ b₄ c₄ d₄ e₄ : ℝ}
    (hη : IsClosedCurve η P) (h : HasPhysicalMoments B Ψ η P A₀ E lam γ m α β a₄ b₄ c₄ d₄ e₄) :
    HasConstantFrenetData η P (Frenet.curvature η 0) (lam / 2) := by
  have hsol := h.solution
  have hxy := fun l => h10 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsol l
  have hw : ∀ l, Frenet.curvature η l ^ 2 = Frenet.curvature η 0 ^ 2 := by
    have hd : Differentiable ℝ (fun l => Frenet.curvature η l ^ 2) :=
      hsol.w_smooth.differentiable (by simp)
    have h0 : ∀ l, deriv (fun l => Frenet.curvature η l ^ 2) l = 0 := fun l => by
      rw [hsol.w_deriv l, (hxy l).1, mul_zero]
    exact fun l => is_const_of_deriv_eq_zero hd h0 l 0
  have hk : ∀ l, Frenet.curvature η l = Frenet.curvature η 0 := fun l =>
    (pow_left_inj₀ (h.curvature_pos l).le (h.curvature_pos 0).le two_ne_zero).1 (hw l)
  exact {
    period_pos := hη.period_pos
    periodic := hη.periodic
    regularity := h.smooth.of_le (by simp)
    unit_speed := h.unit_speed
    curvature_pos := h.curvature_pos 0
    curvature_eq := hk
    torsion_eq := fun l => by
      have := (hxy l).2
      linarith }

end QS.ZeroCircle
