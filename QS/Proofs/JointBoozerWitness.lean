module

public import QS.Proofs.JointBoozerCompose
public import QS.Proofs.FillingExampleFillings
public import QS.Proofs.FillingExampleResonantChart
public import QS.Proofs.JointBoozerReparam
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! The resonant witness of `JointBoozerAtlas` (`statements/JointBoozerAtlas.md`, Witness).

The family uses the resonant chart on the level `t`, `X t = resChart (√t)`. Its joint smoothness
follows from the smoothness of the meridian reparametrization in the radius
(`contDiffOn_reparam_res`, proved in `JointBoozerReparam`), the inverse in `α` of
`(2π / ∫₀^{2π} ρ⁻³) ∫₀^α ρ⁻³`, `ρ = √(1 + r cos α)`. -/

@[expose] public section

namespace QS.JointBoozer

open FillingExample
open scoped ContDiff

/-- The resonant reparametrization of the meridian is jointly smooth in the radius and the
angle. -/
theorem contDiffOn_reparam_res :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => reparam (resWeight p.1) p.2) (Set.Ioo 0 1 ×ˢ Set.univ) :=
  contDiffOn_reparam_resDom

theorem contDiffAt_resFamily {t : ℝ} (ht : t ∈ I) (u : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry fun t => resChart (√t)) (t, u) := by
  obtain ⟨h0, h1⟩ := sqrt_bounds ht
  have hsq : ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => √p.1) (t, u) :=
    contDiffAt_fst.sqrt (ne_of_gt ht.1)
  set A : ℝ × (ℝ × ℝ) → ℝ := fun p => reparam (resWeight √p.1) p.2.1 with hAdef
  have hA : ContDiffAt ℝ ∞ A (t, u) := by
    have hout : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => reparam (resWeight q.1) q.2) (√t, u.1) :=
      contDiffOn_reparam_res.contDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨h0, by linarith⟩, trivial⟩)
    have hin : ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (√p.1, p.2.1)) (t, u) :=
      hsq.prodMk contDiffAt_snd.fst
    exact hout.comp (t, u) hin
  have hpos : 0 < 1 + √t * Real.cos (A (t, u)) := one_add_pos h0.le (by linarith) _
  have harg : ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => 1 + √p.1 * Real.cos (A p)) (t, u) :=
    contDiffAt_const.add (hsq.mul hA.cos)
  have hρ : ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => rho √p.1 (A p)) (t, u) :=
    harg.sqrt hpos.ne'
  have hρne : rho √t (A (t, u)) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hζ : ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => zeta √p.1 (A p)) (t, u) :=
    ((hsq.mul hA.sin).neg).div hρ hρne
  have hψ : ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => p.2.2 + 0) (t, u) :=
    contDiffAt_snd.snd.add contDiffAt_const
  refine (contDiffAt_piLp 2).2 fun i => ?_
  have e : ∀ p : ℝ × (ℝ × ℝ), (Function.uncurry fun t => resChart (√t)) p =
      frame (p.2.2 + 0) (rho √p.1 (A p)) 0 (zeta √p.1 (A p)) := fun p => rfl
  fin_cases i
  · have : (fun p => ((Function.uncurry fun t => resChart (√t)) p).ofLp 0) =
        fun p : ℝ × (ℝ × ℝ) => rho √p.1 (A p) * Real.cos (p.2.2 + 0) - 0 * Real.sin (p.2.2 + 0) :=
      funext fun p => by rw [e]; exact frame_apply0 _ _ _ _
    simp only [Fin.zero_eta, Fin.isValue]
    rw [this]
    exact (hρ.mul hψ.cos).sub (contDiffAt_const.mul hψ.sin)
  · have : (fun p => ((Function.uncurry fun t => resChart (√t)) p).ofLp 1) =
        fun p : ℝ × (ℝ × ℝ) => rho √p.1 (A p) * Real.sin (p.2.2 + 0) + 0 * Real.cos (p.2.2 + 0) :=
      funext fun p => by rw [e]; exact frame_apply1 _ _ _ _
    simp only [Fin.mk_one, Fin.isValue]
    rw [this]
    exact (hρ.mul hψ.sin).add (contDiffAt_const.mul hψ.cos)
  · have : (fun p => ((Function.uncurry fun t => resChart (√t)) p).ofLp 2) =
        fun p : ℝ × (ℝ × ℝ) => zeta √p.1 (A p) :=
      funext fun p => by rw [e]; exact frame_apply2 _ _ _ _
    simp only [Fin.reduceFinMk, Fin.isValue]
    rw [this]
    exact hζ

/-- The resonant charts form a smooth joint family on the whole label interval. -/
theorem isJointFamily_res :
    IsJointFamily (U \ Γ) resonant s I fun t => resChart (√t) where
  smooth := fun p hp => (contDiffAt_resFamily hp.1 p.2).contDiffWithinAt
  chart := fun t ht => by
    rw [leaf_sqrt ht]
    exact isJointChart_res (sqrt_bounds ht).1 (sqrt_bounds ht).2

/-- The regular band of the resonant filling. -/
theorem isRegularBand_res (p₀ : ℝ) : IsRegularBand (U \ Γ) resonant (fun _ => p₀) s I := by
  have h := isAngularFilling_resonant p₀
  exact ⟨⟨h.label.isOpen, h.equilibrium.field_smooth.mono Set.sdiff_subset,
    h.equilibrium.pressure_smooth.mono Set.sdiff_subset, fun x hx => h.equilibrium.nonzero x hx.1,
    fun x hx => h.equilibrium.solenoidal x hx.1, fun x hx => h.equilibrium.balance x hx.1⟩,
    h.label⟩

/-- The shear `(θ, φ) ↦ (θ - m φ, φ)` as an integral change of angles. -/
def shear (m : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -m; 0, 1]

theorem shear_det (m : ℤ) : IsUnit (shear m).det := by
  rw [Matrix.det_fin_two]; simp [shear]

theorem changeAngles_shear (m : ℤ) (u : ℝ × ℝ) :
    changeAngles (shear m) 0 u = (u.1 - (m : ℝ) * u.2, u.2) := by
  simp only [changeAngles, shear]
  ext
  · simp; ring
  · simp

end QS.JointBoozer
