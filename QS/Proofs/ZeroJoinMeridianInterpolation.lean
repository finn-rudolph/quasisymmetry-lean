module

public import QS.Proofs.ZeroJoinMeridianScale
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Uniform interpolation on the closed slabs. A first difference with a second derivative error
works for any normed target. If the first derivative retains a fraction r of the input
exponent, using that result twice bounds the second derivative with fraction r². A new
difference quotient then retains (1+r²)/2. This tends to one and avoids both extensions beyond
the slab and Taylor grids in product charts. -/

@[expose] public section

namespace QS.Meridian

open Set Filter Topology
open JoinInterpolation.Single (bound_iff order_iff)
open scoped ContDiff

variable {S C U : Set E3} {D : ℝ → Set E3} {F : ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E3 → E}
/-- Uniform order-zero estimate on one family of slabs. -/
abbrev Bound (D : ℝ → Set E3) (F : ℝ → ℝ) (a : ℝ) {E : Type} [NormedAddCommGroup E]
    (g : E3 → E) : Prop :=
  JoinInterpolation.Single.Bound D F a g

/-- Estimate up to any positive loss of exponent. -/
def Order (D : ℝ → Set E3) (F : ℝ → ℝ) (a : ℝ) {E : Type} [NormedAddCommGroup E]
    (g : E3 → E) : Prop :=
  ∀ b : ℝ, 0 < b → b < a → Bound D F b g

variable {a b c : ℝ}

omit [NormedSpace ℝ E] in
theorem Bound.weaken (h : Bound D F a g) (hf : Rapid F) (hb : 0 ≤ b) (hab : b ≤ a) :
    Bound D F b g :=
  bound_iff.mpr ((bound_iff.mp h).weaken hf.toInterpolation hb hab)

omit [NormedSpace ℝ E] in
theorem Bound.order (h : Bound D F a g) (hf : Rapid F) : Order D F a g :=
  fun _ hb hba => h.weaken hf hb.le hba.le

namespace Slabs

variable (h : Slabs S C U D)
include h

private theorem smooth_family (hg : ContDiffOn ℝ ∞ g U) :
    JoinInterpolation.Smooth D (fun _ : Unit => g) := by
  refine ⟨Eventually.of_forall fun ε _ _ hx => hg.contDiffAt
    (h.isOpen.mem_nhds (h.inside (h.subset ε hx))), fun j => ?_⟩
  obtain ⟨L, hL⟩ := h.compact.exists_bound_of_continuousOn
    ((ContinuousOn.continuousOn_iteratedFDeriv hg h.isOpen (by simp) (k := j)).mono h.inside)
  exact ⟨L, Eventually.of_forall fun ε _ _ hx => hL _ (h.subset ε hx)⟩

theorem fderiv_order (hf : Rapid F) (hg : ContDiffOn ℝ ∞ g U)
    (hg' : Order D F a g) : Order D F a (fderiv ℝ g) :=
  order_iff.mpr (JoinInterpolation.fderiv_order h.cone hf.toInterpolation
    (h.smooth_family hg) (order_iff.mp hg'))

theorem jets (hf : Rapid F) (j : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E3 → E} (hg : ContDiffOn ℝ ∞ g U) (hg' : Order D F a g) :
    Order D F a (iteratedFDeriv ℝ j g) :=
  order_iff.mpr (JoinInterpolation.jets h.cone hf.toInterpolation j
    (h.smooth_family hg) (order_iff.mp hg'))

end Slabs
end QS.Meridian
