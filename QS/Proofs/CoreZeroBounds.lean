module

public import QS.Proofs.CoreZeroOrbit
import QS.Proofs.PrimitiveRankZero
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Basic

/-! Uniform estimates on the selected critical orbits. -/

public section

namespace QS.CoreZero

open Asymptotics Filter Set Topology
open scoped ContDiff

theorem norm_direction (x : E3) : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [h]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem norm_normal (B : E3 → E3) (x : E3) : ‖normal B x‖ ≤ 1 := norm_direction _

theorem norm_binormal (B : E3 → E3) (x : E3) : ‖binormal B x‖ ≤ 1 :=
  (PrimitiveRank.norm_cross_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (norm_normal B x)).trans (norm_direction (B x)))

theorem first_bound (f : E3 → ℝ) (x u : E3) (hu : ‖u‖ ≤ 1) :
    ‖(fderiv ℝ f x u : ℂ)‖ ≤ ‖fderiv ℝ f x‖ := by
  rw [Complex.norm_real]
  exact ((fderiv ℝ f x).le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)

theorem second_bound (f : E3 → ℝ) (x u v : E3) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖(hess f x u v : ℂ)‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  let D := fderiv ℝ (fderiv ℝ f) x
  rw [Complex.norm_real]
  exact ((D u).le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans
    ((D.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)))

theorem size_nonneg (Ψ : E3 → ℝ) (x : E3) : 0 ≤ size Ψ x := add_nonneg (norm_nonneg _) (norm_nonneg (fderiv ℝ (fderiv ℝ Ψ) x))

namespace Background

variable {b : Background} {W : Set E3} {p : ℕ → E3}

theorem Critical.memU (h : b.Critical W p) (hw : b.Ready W) (j : ℕ) :
    p j ∈ b.U \ b.Γ := ⟨(hw.within (h.mem j).1).1, (h.mem j).2⟩

theorem Critical.generator (h : b.Critical W p) (hw : b.Ready W) (j : ℕ) :
    DifferentiableAt ℝ b.K (p j) :=
  ((b.core.extended.action.generator_smooth.contDiffAt
    (b.fill.equilibrium.isOpen.mem_nhds (h.memU hw j).1))).differentiableAt (by simp)

theorem Critical.bound {E : Type} [NormedAddCommGroup E] {f : E3 → E}
    (h : b.Critical W p) (hc : ContinuousOn f b.U) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ‖f (p j)‖ ≤ C := by
  obtain ⟨t, ht⟩ := b.fill.label.interval_nonempty
  obtain ⟨comp, sub⟩ := b.fill.enclosed t ht
  have inc : inside b.U b.Γ b.s t ⊆ b.U := by
    rintro y (hΓ | hy)
    · exact b.fill.axis.1 hΓ
    · exact hy.1.1
  obtain ⟨C, hC⟩ := comp.exists_bound_of_continuousOn (hc.mono inc)
  exact ⟨C, (h.close _ isOpen_interior sub).mono fun _ hj => hC _ (interior_subset hj)⟩

theorem norm_sizes (b : Background) (p : ℕ → E3) (j : ℕ) :
    ‖b.sizes p j‖ = size b.Ψ (p j) := by
  rw [sizes, Complex.norm_real, Real.norm_of_nonneg (size_nonneg _ _)]

theorem Critical.bounded (h : b.Critical W p) : b.sizes p =O[atTop] (1 : Scalar) := by
  have hh := b.core.extended.primitive.smooth
  have op := b.fill.equilibrium.isOpen
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ b.Ψ) b.U := hh.fderiv_of_isOpen op (by simp)
  obtain ⟨C, hC⟩ := h.bound (hd.continuousOn.norm.add
    (hd.continuousOn_fderiv_of_isOpen op (by simp)).norm)
  refine IsBigO.of_bound C ?_
  filter_upwards [hC] with j hj
  rw [norm_sizes, Pi.one_apply, norm_one, mul_one]
  exact (le_abs_self _).trans hj

theorem Critical.contact (h : b.Critical W p) (hw : b.Ready W) (v : Amplitudes) :
    (b.trial p v).Contact (b.U \ b.Γ) b.a b.s b.Ψ (invF b.B) (current b.B b.Φ)
      (CoreZero.slope b.A b.a b.p b.s) (b.sizes p) := by
  have hu : ∀ u, (b.trial p v).transverse u → ∀ j, ‖u j‖ ≤ 1 := by
    rintro _ (rfl | rfl) j
    · exact norm_normal _ _
    · exact norm_binormal _ _
  have op := b.fill.equilibrium.isOpen
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ (invF b.B)) b.U :=
    (smooth_invF b.fill).fderiv_of_isOpen op (by simp)
  refine ⟨h.memU hw, h.speed, h.level, h.strength, ?_, h.steep, h.nonzero, h.slope, ?_, ?_, ?_⟩
  · refine IsBigO.of_bound 1 (Eventually.of_forall fun j => ?_)
    rw [one_mul, norm_sizes]
    exact (first_bound b.Ψ _ _ (norm_normal _ _)).trans (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ b.Ψ) (p j))))
  · obtain ⟨C, hC⟩ := h.bound hd.continuousOn
    refine IsBigO.of_bound C ?_
    filter_upwards [hC] with j hj
    rw [Pi.one_apply, norm_one, mul_one]
    exact (first_bound _ _ _ (norm_normal _ _)).trans hj
  · intro u hut
    obtain ⟨C, hC⟩ := h.bound (hd.continuousOn_fderiv_of_isOpen op (by simp))
    refine IsBigO.of_bound C ?_
    filter_upwards [hC] with j hj
    rw [Pi.one_apply, norm_one, mul_one]
    exact (second_bound _ _ _ _ (hu u hut j) (norm_binormal _ _)).trans hj
  · intro u hut
    refine IsBigO.of_bound 1 (Eventually.of_forall fun j => ?_)
    rw [one_mul, norm_sizes]
    exact (second_bound b.Ψ _ _ _ (hu u hut j) (norm_binormal _ _)).trans
      (le_add_of_nonneg_left (norm_nonneg _))

end Background

end QS.CoreZero
