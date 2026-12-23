module

public import QS.Proofs.ResonantBandTwist
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import QS.Proofs.ResonantBandEndgame
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The scalars of the moment argument along the field lines in `ResonantAzimuthal`.

For a unit divergence-free field `T` with `∇_T T = κ = ∇f`, `T ⊥ κ ≠ 0` (`FrenetHyp`):
`w = k² = |κ|²`, `x = frenetRate`, `y = τ - λ/2`, `E = x² + y² + w/4` and the first moment
`S = 2(y x' - x y') - (4E - w/2) y`, primes along `T`. All are smooth on the open set.

`FrenetHyp.orbit_rigid`: on a closed smooth orbit `γ' = T ∘ γ` of period `P`, if `E` and `S` have
zero derivative along `T` and `∫₀^P y/w = 0`, then `x = y = 0` on the orbit. The scalar argument
is `endgame_of_moments`. -/

public section

namespace QS.ResonantBand

open Filter Topology InnerProductSpace
open scoped ContDiff

noncomputable section

/-- `w = k² = |∇f|²`. -/
def curvSq (f : E3 → ℝ) (z : E3) : ℝ := ‖gradient f z‖ ^ 2

/-- `y = τ - λ/2`. -/
def driftY (T : E3 → E3) (f : E3 → ℝ) (z : E3) : ℝ :=
  frenetTorsion T f z - frenetTwist T z / 2

/-- `E = x² + y² + w/4`. -/
def energyF (T : E3 → E3) (f : E3 → ℝ) (z : E3) : ℝ :=
  frenetRate T f z ^ 2 + driftY T f z ^ 2 + curvSq f z / 4

/-- The first moment `S = 2(y x' - x y') - (4E - w/2) y`, primes along `T`. -/
def momentF (T : E3 → E3) (f : E3 → ℝ) (z : E3) : ℝ :=
  2 * (driftY T f z * fderiv ℝ (frenetRate T f) z (T z) -
      frenetRate T f z * fderiv ℝ (driftY T f) z (T z)) -
    (4 * energyF T f z - curvSq f z / 2) * driftY T f z

theorem curvSq_apply (f : E3 → ℝ) (z : E3) : curvSq f z = ‖gradient f z‖ ^ 2 := by
  rw [curvSq]

theorem driftY_apply (T : E3 → E3) (f : E3 → ℝ) (z : E3) :
    driftY T f z = frenetTorsion T f z - frenetTwist T z / 2 := by
  rw [driftY]

theorem energyF_apply (T : E3 → E3) (f : E3 → ℝ) (z : E3) :
    energyF T f z = frenetRate T f z ^ 2 + driftY T f z ^ 2 + curvSq f z / 4 := by
  rw [energyF]

theorem momentF_apply (T : E3 → E3) (f : E3 → ℝ) (z : E3) :
    momentF T f z = 2 * (driftY T f z * fderiv ℝ (frenetRate T f) z (T z) -
      frenetRate T f z * fderiv ℝ (driftY T f) z (T z)) -
        (4 * energyF T f z - curvSq f z / 2) * driftY T f z := by
  rw [momentF]

namespace FrenetHyp

variable {W : Set E3} {T : E3 → E3} {f : E3 → ℝ} (h : FrenetHyp W T f)

include h

theorem contDiffOn_κ : ContDiffOn ℝ ∞ (gradient f) W := contDiffOn_gradient h.f_smooth h.isOpen

theorem contDiffOn_Dκ : ContDiffOn ℝ ∞ (fderiv ℝ (gradient f)) W :=
  h.contDiffOn_κ.fderiv_of_isOpen h.isOpen (by simp)

theorem contDiffOn_DκT : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (gradient f) z (T z)) W :=
  h.contDiffOn_Dκ.clm_apply h.T_smooth

theorem contDiffOn_normκ : ContDiffOn ℝ ∞ (fun z => ‖gradient f z‖) W :=
  h.contDiffOn_κ.norm ℝ fun z hz => h.curved z hz

theorem normκ_ne_zero {z : E3} (hz : z ∈ W) : ‖gradient f z‖ ≠ 0 :=
  norm_ne_zero_iff.mpr (h.curved z hz)

theorem contDiffOn_curvSq : ContDiffOn ℝ ∞ (curvSq f) W := by
  have e : curvSq f = fun z => ‖gradient f z‖ ^ 2 := funext fun z => curvSq_apply f z
  rw [e]
  exact h.contDiffOn_κ.norm_sq ℝ

theorem contDiffOn_rate : ContDiffOn ℝ ∞ (frenetRate T f) W := by
  have e : frenetRate T f = fun z =>
      inner ℝ (gradient f z) (fderiv ℝ (gradient f) z (T z)) / ‖gradient f z‖ ^ 2 :=
    funext fun z => frenetRate_apply T f z
  rw [e]
  exact (h.contDiffOn_κ.inner ℝ h.contDiffOn_DκT).div (h.contDiffOn_κ.norm_sq ℝ)
    fun z hz => pow_ne_zero 2 (h.normκ_ne_zero hz)

theorem contDiffOn_torsion : ContDiffOn ℝ ∞ (frenetTorsion T f) W := by
  have e : frenetTorsion T f = fun z =>
      inner ℝ (fderiv ℝ (gradient f) z (T z)) (‖gradient f z‖⁻¹ • cross (T z) (gradient f z)) /
        ‖gradient f z‖ :=
    funext fun z => frenetTorsion_apply T f z
  rw [e]
  exact (h.contDiffOn_DκT.inner ℝ ((h.contDiffOn_normκ.inv fun z hz => h.normκ_ne_zero hz).smul
    (contDiffOn_cross h.T_smooth h.contDiffOn_κ))).div h.contDiffOn_normκ
    fun z hz => h.normκ_ne_zero hz

theorem contDiffOn_twist : ContDiffOn ℝ ∞ (frenetTwist T) W := by
  have e : frenetTwist T = fun z => inner ℝ (curl T z) (T z) :=
    funext fun z => frenetTwist_apply T z
  rw [e]
  exact (contDiffOn_curl h.T_smooth h.isOpen).inner ℝ h.T_smooth

theorem contDiffOn_driftY : ContDiffOn ℝ ∞ (driftY T f) W := by
  have e : driftY T f = fun z => frenetTorsion T f z - frenetTwist T z / 2 :=
    funext fun z => driftY_apply T f z
  rw [e]
  exact h.contDiffOn_torsion.sub (h.contDiffOn_twist.div_const 2)

theorem contDiffOn_energyF : ContDiffOn ℝ ∞ (energyF T f) W := by
  have e : energyF T f = fun z => frenetRate T f z ^ 2 + driftY T f z ^ 2 + curvSq f z / 4 :=
    funext fun z => energyF_apply T f z
  rw [e]
  exact ((h.contDiffOn_rate.pow 2).add (h.contDiffOn_driftY.pow 2)).add
    (h.contDiffOn_curvSq.div_const 4)

theorem contDiffOn_along {g : E3 → ℝ} (hg : ContDiffOn ℝ ∞ g W) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ g z (T z)) W :=
  (hg.fderiv_of_isOpen h.isOpen (by simp)).clm_apply h.T_smooth

theorem contDiffOn_momentF : ContDiffOn ℝ ∞ (momentF T f) W := by
  have e : momentF T f = fun z => 2 * (driftY T f z * fderiv ℝ (frenetRate T f) z (T z) -
      frenetRate T f z * fderiv ℝ (driftY T f) z (T z)) -
        (4 * energyF T f z - curvSq f z / 2) * driftY T f z :=
    funext fun z => momentF_apply T f z
  rw [e]
  exact (contDiffOn_const.mul ((h.contDiffOn_driftY.mul (h.contDiffOn_along h.contDiffOn_rate)).sub
    (h.contDiffOn_rate.mul (h.contDiffOn_along h.contDiffOn_driftY)))).sub
    (((contDiffOn_const.mul h.contDiffOn_energyF).sub (h.contDiffOn_curvSq.div_const 2)).mul
      h.contDiffOn_driftY)

theorem differentiableAt_of {g : E3 → ℝ} (hg : ContDiffOn ℝ ∞ g W) {z : E3} (hz : z ∈ W) :
    DifferentiableAt ℝ g z :=
  (hg.contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt (by simp)

/-- **Rigidity on one closed orbit.** If `E` and `S` are constant along the field lines and
`∮ y/w = 0` on a closed orbit, then `x = y = 0` on it. -/
theorem orbit_rigid {γ : ℝ → E3} {P : ℝ} (hP : 0 < P) (hper : Function.Periodic γ P)
    (hγs : ContDiff ℝ ∞ γ) (hγW : ∀ u, γ u ∈ W) (hγd : ∀ u, HasDerivAt γ (T (γ u)) u)
    (hE : ∀ z ∈ W, fderiv ℝ (energyF T f) z (T z) = 0)
    (hS : ∀ z ∈ W, fderiv ℝ (momentF T f) z (T z) = 0)
    (hint : ∫ u in (0 : ℝ)..P, driftY T f (γ u) / curvSq f (γ u) = 0) (u₀ : ℝ) :
    frenetRate T f (γ u₀) = 0 ∧ driftY T f (γ u₀) = 0 := by
  set w : ℝ → ℝ := fun u => curvSq f (γ u) with hw
  set x : ℝ → ℝ := fun u => frenetRate T f (γ u) with hx
  set y : ℝ → ℝ := fun u => driftY T f (γ u) with hy
  have hws : ContDiff ℝ ∞ w := h.contDiffOn_curvSq.comp_contDiff hγs hγW
  have hxs : ContDiff ℝ ∞ x := h.contDiffOn_rate.comp_contDiff hγs hγW
  have hys : ContDiff ℝ ∞ y := h.contDiffOn_driftY.comp_contDiff hγs hγW
  have hxper : Function.Periodic x P := fun u => by simp only [hx, hper u]
  have hpos : ∀ u, 0 < w u := fun u => by
    simp only [hw, curvSq_apply]
    exact pow_pos (norm_pos_iff.mpr (h.curved _ (hγW u))) 2
  -- derivatives along the orbit
  have halong : ∀ {g : E3 → ℝ}, ContDiffOn ℝ ∞ g W → ∀ u,
      HasDerivAt (fun u => g (γ u)) (fderiv ℝ g (γ u) (T (γ u))) u := fun hg u =>
    (h.differentiableAt_of hg (hγW u)).hasFDerivAt.comp_hasDerivAt u (hγd u)
  have hwd : ∀ u, deriv w u = 2 * w u * x u := by
    intro u
    have h1 : HasDerivAt (fun u => gradient f (γ u)) (fderiv ℝ (gradient f) (γ u) (T (γ u))) u :=
      (h.hasFDerivAt_κ' (hγW u)).comp_hasDerivAt u (hγd u)
    have h2 := h1.norm_sq
    have e : w = fun u => ‖gradient f (γ u)‖ ^ 2 := funext fun u => curvSq_apply f (γ u)
    rw [e, h2.deriv]
    simp only [hx, frenetRate_apply]
    have hk := pow_ne_zero 2 (h.normκ_ne_zero (hγW u))
    have hk1 := h.normκ_ne_zero (hγW u)
    field_simp
  -- `E` is constant along the orbit
  have hEc : ∀ u, energyF T f (γ u) = energyF T f (γ 0) := fun u =>
    is_const_of_deriv_eq_zero (fun v => (halong h.contDiffOn_energyF v).differentiableAt)
      (fun v => by rw [(halong h.contDiffOn_energyF v).deriv, hE _ (hγW v)]) u 0
  set E := energyF T f (γ 0) with hEdef
  have hen : ∀ u, Moments.r x y u = E - w u / 4 := fun u => by
    have h1 := hEc u
    rw [energyF_apply] at h1
    simp only [Moments.r, hx, hy, hw]
    linarith
  -- `Moments.S` in `PeriodicMomentRigidity` equals `-momentF/2` on this orbit.
  have hSeq : Moments.S E x y = fun u => -(1 / 2 : ℝ) * momentF T f (γ u) := by
    funext u
    rw [momentF_apply]
    have hdx : deriv x u = fderiv ℝ (frenetRate T f) (γ u) (T (γ u)) :=
      (halong h.contDiffOn_rate u).deriv
    have hdy : deriv y u = fderiv ℝ (driftY T f) (γ u) (T (γ u)) :=
      (halong h.contDiffOn_driftY u).deriv
    have hE' := energyF_apply T f (γ u)
    have hEu := hEc u
    simp only [Moments.S, Moments.r]
    rw [hdx, hdy]
    simp only [hx, hy]
    linear_combination (-(driftY T f (γ u))) * hE' + (-(driftY T f (γ u))) * hEu
  have hS' : ∀ u, deriv (Moments.S E x y) u = 0 := fun u => by
    rw [hSeq, ((halong h.contDiffOn_momentF u).const_mul (-(1 / 2 : ℝ))).deriv, hS _ (hγW u),
      mul_zero]
  exact endgame_of_moments hP hxper hws hxs hys hpos hwd hen hS' hint u₀

end FrenetHyp

end

end QS.ResonantBand
