module

public import QS.Proofs.FillingExampleResonant
public import QS.Lib.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The resonant meridian reparametrization is jointly smooth in the radius
and the angle (input to the witness of `JointBoozerAtlas`).

Route: `prim w α = α ∫₀¹ w (α τ) dτ` is a parametric integral of a smooth kernel
(`QS.contDiffOn_paramIntegral_infty`), so `Θ (r, α) = (r, thetaOf (resWeight r) α)` is smooth
with invertible differential (`∂_α thetaOf = 2π w / P > 0`); the inverse function theorem gives
a smooth local inverse, which agrees with `(r, y) ↦ (r, reparam (resWeight r) y)`. -/

@[expose] public section

namespace QS.JointBoozer

open FillingExample Real
open scoped ContDiff Topology

/-- The parameter region: radius in `(0, 1)`, any angle. -/
def resDom : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.univ

theorem isOpen_resDom : IsOpen resDom := isOpen_Ioo.prod isOpen_univ

/-- The kernel of the scaled primitive. -/
noncomputable def resKer (x : (ℝ × ℝ) × ℝ) : ℝ := resWeight x.1.1 (x.1.2 * x.2)

theorem contDiffOn_resKer : ContDiffOn ℝ ∞ resKer (resDom ×ˢ Set.univ) := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  obtain ⟨hr0, hr1⟩ := hx.1.1
  have hpos : 0 < 1 + x.1.1 * cos (x.1.2 * x.2) := one_add_pos hr0.le hr1 _
  have harg : ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ => 1 + y.1.1 * cos (y.1.2 * y.2)) x :=
    contDiffAt_const.add (contDiffAt_fst.fst.mul (contDiffAt_fst.snd.mul contDiffAt_snd).cos)
  have h3 : ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ => √(1 + y.1.1 * cos (y.1.2 * y.2)) ^ 3) x :=
    (harg.sqrt hpos.ne').pow 3
  have h4 : ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ => (√(1 + y.1.1 * cos (y.1.2 * y.2)) ^ 3)⁻¹) x :=
    h3.inv (pow_pos (Real.sqrt_pos.2 hpos) 3).ne'
  exact h4

theorem prim_eq_scaled (w : ℝ → ℝ) (α : ℝ) : prim w α = α * ∫ τ in (0 : ℝ)..1, w (α * τ) := by
  have := intervalIntegral.smul_integral_comp_mul_left (f := w) (a := 0) (b := 1) α
  simp only [mul_zero, mul_one, smul_eq_mul] at this
  rw [prim, this]

theorem contDiffOn_resPrim :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => prim (resWeight p.1) p.2) resDom := by
  have h := contDiffOn_paramIntegral_infty isOpen_resDom contDiffOn_resKer
  refine (contDiffOn_snd.mul h).congr fun p _ => ?_
  rw [prim_eq_scaled]
  rfl

theorem resPeriod_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < prim (resWeight r) (2 * π) :=
  prim_period_pos (continuous_resWeight hr0.le hr1) (resWeight_pos hr0.le hr1)

/-- The normalized meridian angle as a function of radius and geometric angle. -/
noncomputable def resTheta (p : ℝ × ℝ) : ℝ := thetaOf (resWeight p.1) p.2

theorem contDiffOn_resTheta : ContDiffOn ℝ ∞ resTheta resDom := by
  have hm : Set.MapsTo (fun p : ℝ × ℝ => (p.1, 2 * π)) resDom resDom := fun p hp => ⟨hp.1, trivial⟩
  have hin : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (p.1, 2 * π)) resDom := by fun_prop
  have hP : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => prim (resWeight p.1) (2 * π)) resDom :=
    contDiffOn_resPrim.comp hin hm
  have hq : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => 2 * π / prim (resWeight p.1) (2 * π)) resDom :=
    contDiffOn_const.div hP fun p hp => (resPeriod_pos hp.1.1 hp.1.2).ne'
  exact hq.mul contDiffOn_resPrim

/-- The map `(r, α) ↦ (r, θ)`. -/
noncomputable def resStraight (p : ℝ × ℝ) : ℝ × ℝ := (p.1, resTheta p)

theorem contDiffAt_resTheta {p : ℝ × ℝ} (hp : p ∈ resDom) : ContDiffAt ℝ ∞ resTheta p :=
  contDiffOn_resTheta.contDiffAt (isOpen_resDom.mem_nhds hp)

theorem contDiffAt_resStraight {p : ℝ × ℝ} (hp : p ∈ resDom) : ContDiffAt ℝ ∞ resStraight p :=
  contDiffAt_fst.prodMk (contDiffAt_resTheta hp)

theorem fderiv_resTheta_snd {p : ℝ × ℝ} (hp : p ∈ resDom) (v : ℝ) :
    fderiv ℝ resTheta p (0, v) =
      v * (2 * π / prim (resWeight p.1) (2 * π) * resWeight p.1 p.2) := by
  have hd : DifferentiableAt ℝ resTheta p := (contDiffAt_resTheta hp).differentiableAt (by simp)
  have hin : HasFDerivAt (fun a : ℝ => (p.1, a)) ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))
      p.2 := (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have h1 := hd.hasFDerivAt.comp p.2 hin
  have h2 := (hasDerivAt_thetaOf (continuous_resWeight hp.1.1.le hp.1.2) resWeight_periodic
    (resWeight_pos hp.1.1.le hp.1.2) p.2).hasFDerivAt
  have e : resTheta ∘ (fun a : ℝ => (p.1, a)) = thetaOf (resWeight p.1) := rfl
  rw [e] at h1
  have := congrArg (fun L : ℝ →L[ℝ] ℝ => L v) (h1.unique h2)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at this
  rw [this]

theorem injective_fderiv_resStraight {p : ℝ × ℝ} (hp : p ∈ resDom) :
    Function.Injective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ resTheta p)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk_eq_zero] at hv
  obtain ⟨h1, h2⟩ := hv
  have hv' : v = (0, v.2) := by ext <;> simp [h1]
  rw [hv', fderiv_resTheta_snd hp] at h2
  have hpos : 0 < 2 * π / prim (resWeight p.1) (2 * π) * resWeight p.1 p.2 :=
    mul_pos (div_pos (by positivity) (resPeriod_pos hp.1.1 hp.1.2))
      (resWeight_pos hp.1.1.le hp.1.2 _)
  have : v.2 = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd h hpos.ne'
  rw [hv', this]; rfl

/-- The differential of `resStraight` as an equivalence. -/
noncomputable def resStraightEquiv {p : ℝ × ℝ} (hp : p ∈ resDom) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (LinearEquiv.ofBijective
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ resTheta p)) : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)
    ⟨injective_fderiv_resStraight hp,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1
        (injective_fderiv_resStraight hp)⟩).toContinuousLinearEquiv

theorem hasFDerivAt_resStraight {p : ℝ × ℝ} (hp : p ∈ resDom) :
    HasFDerivAt resStraight ((resStraightEquiv hp : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)
      p := by
  have h : ((resStraightEquiv hp : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ resTheta p) := by
    ext <;> rfl
  rw [h]
  exact hasFDerivAt_fst.prodMk ((contDiffAt_resTheta hp).differentiableAt (by simp)).hasFDerivAt

/-- The resonant reparametrization of the meridian is jointly smooth. -/
theorem contDiffOn_reparam_resDom :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => reparam (resWeight q.1) q.2) resDom := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  obtain ⟨hr0, hr1⟩ := hq.1
  set p : ℝ × ℝ := (q.1, reparam (resWeight q.1) q.2)
  have hp : p ∈ resDom := ⟨⟨hr0, hr1⟩, trivial⟩
  have hpq : resStraight p = q := by
    ext
    · rfl
    · exact thetaOf_reparam (continuous_resWeight hr0.le hr1) resWeight_periodic
        (resWeight_pos hr0.le hr1) q.2
  have hc := contDiffAt_resStraight hp
  set Φ := hc.toOpenPartialHomeomorph resStraight (hasFDerivAt_resStraight hp) (by simp)
  have hsrc : p ∈ Φ.source := hc.mem_toOpenPartialHomeomorph_source _ _
  have htgt : q ∈ Φ.target := by
    have := hc.image_mem_toOpenPartialHomeomorph_target (hasFDerivAt_resStraight hp) (by simp)
    rw [hpq] at this
    exact this
  have hsymm : Φ.symm q = p := by
    rw [← hpq]; exact Φ.left_inv hsrc
  have hcd : ContDiffAt ℝ ∞ Φ.symm q := by
    apply Φ.contDiffAt_symm htgt (f₀' := resStraightEquiv hp)
    · rw [hsymm]; exact hasFDerivAt_resStraight hp
    · rw [hsymm]; exact hc
  have h1 := Φ.eventually_right_inverse htgt
  have h2 : ∀ᶠ y in 𝓝 q, y.1 ∈ Set.Ioo (0 : ℝ) 1 :=
    continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨hr0, hr1⟩)
  have hev : (fun y : ℝ × ℝ => reparam (resWeight y.1) y.2) =ᶠ[𝓝 q] fun y => (Φ.symm y).2 := by
    filter_upwards [h1, h2] with y hy hy1
    have hΦ : (Φ : ℝ × ℝ → ℝ × ℝ) = resStraight := rfl
    rw [hΦ] at hy
    have e1 : (Φ.symm y).1 = y.1 := by simpa [resStraight] using congrArg Prod.fst hy
    have e2 : thetaOf (resWeight (Φ.symm y).1) (Φ.symm y).2 = y.2 := by
      simpa [resStraight, resTheta] using congrArg Prod.snd hy
    rw [e1] at e2
    rw [← e2, reparam_thetaOf (continuous_resWeight hy1.1.le hy1.2) resWeight_periodic
      (resWeight_pos hy1.1.le hy1.2)]
  exact hcd.snd.congr_of_eventuallyEq hev

end QS.JointBoozer
