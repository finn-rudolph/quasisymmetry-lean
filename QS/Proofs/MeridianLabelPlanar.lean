module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The planar form of the meridian label.

The equation with `A = 1` and `G = 8 (1 + x)²` in the planar coordinates `x = R - 1`, `y = z`
around the unit core, for `Ψ = v²`:
`Δ* Ψ = Ψ_xx - Ψ_x / (1 + x) + Ψ_yy = 16 (1 + x)² v`. Cleared of the denominator this is
`(1 + x) (Ψ_xx + Ψ_yy) - Ψ_x = 16 (1 + x)³ v` (`IsPlanarLabel.pde`), with the normalization
`v = x² + y² + O₃`.

`IsPlanarLabel.meridian` proves that `f (t, z) = v (√t - 1, z)` solves the meridian problem
`4 t ∂ₜₜ(f²) + ∂zz(f²) = 16 t f` of `QS.ZeroMomentExample.IsMeridianLabel` with
`f = (t - 1)²/4 + z² + O₃`: since `∂ₜ = ∂ₓ / (2√t)`, `4 t ∂ₜₜ = ∂ₓₓ - ∂ₓ / √t` and `√t = 1 + x`.
The conclusion is `IsMeridianLabel` unfolded, as that structure is defined in the importing file. -/

public section

namespace QS.MeridianLabel

open scoped ContDiff
open Filter Topology

/-- **The planar label equation** in the planar coordinates `(x, y) = (R - 1, z)`, `Ψ = v²`:
`(1 + x) (Ψ_xx + Ψ_yy) - Ψ_x = 16 (1 + x)³ v` on an open neighborhood `U` of the core `(0, 0)`
in `x > -1`, with `v = x² + y² + O₃`. -/
structure IsPlanarLabel (U : Set (ℝ × ℝ)) (v : ℝ × ℝ → ℝ) : Prop where
  isOpen : IsOpen U
  core : ((0 : ℝ), (0 : ℝ)) ∈ U
  gt : ∀ p ∈ U, -1 < p.1
  smooth : ContDiffOn ℝ ∞ v U
  pde : ∀ p ∈ U, (1 + p.1) * (fderiv ℝ (fderiv ℝ fun r => v r ^ 2) p (1, 0) (1, 0) +
      fderiv ℝ (fderiv ℝ fun r => v r ^ 2) p (0, 1) (0, 1)) -
      fderiv ℝ (fun r => v r ^ 2) p (1, 0) = 16 * (1 + p.1) ^ 3 * v p
  value : v (0, 0) = 0
  critical : fderiv ℝ v (0, 0) = 0
  hessian : ∀ a b : ℝ × ℝ, fderiv ℝ (fderiv ℝ v) (0, 0) a b = 2 * (a.1 * b.1 + a.2 * b.2)

/-- The planar coordinates of a meridian point: `(t, z) ↦ (√t - 1, z)`. -/
noncomputable def toPlanar (p : ℝ × ℝ) : ℝ × ℝ := (√p.1 - 1, p.2)

/-- The derivative of `toPlanar` at `q`, `q.1 > 0`: `h ↦ (h.1 / (2√q.1), h.2)`. -/
noncomputable def dPlanar (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((1 / (2 * √q.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem dPlanar_apply (q h : ℝ × ℝ) : dPlanar q h = (h.1 / (2 * √q.1), h.2) := by
  simp [dPlanar, div_eq_inv_mul]

theorem hasFDerivAt_toPlanar {q : ℝ × ℝ} (hq : 0 < q.1) :
    HasFDerivAt toPlanar (dPlanar q) q := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => √p.1)
      ((1 / (2 * √q.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).sqrt hq.ne'
  exact (h1.sub_const 1).prodMk hasFDerivAt_snd

theorem continuous_toPlanar : Continuous toPlanar :=
  ((Real.continuous_sqrt.comp continuous_fst).sub continuous_const).prodMk continuous_snd

theorem contDiffOn_toPlanar : ContDiffOn ℝ ∞ toPlanar {q : ℝ × ℝ | 0 < q.1} := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => √p.1) q :=
    (Real.contDiffAt_sqrt (ne_of_gt hq)).comp q contDiffAt_fst
  exact (hs.sub contDiffAt_const).prodMk contDiffAt_snd

theorem toPlanar_one : toPlanar ((1 : ℝ), (0 : ℝ)) = ((0 : ℝ), (0 : ℝ)) := by
  simp [toPlanar]

variable {U : Set (ℝ × ℝ)}

/-- The open set of meridian points whose planar coordinates lie in `U`. -/
def merSet (U : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ toPlanar q ∈ U}

theorem isOpen_merSet (hU : IsOpen U) : IsOpen (merSet U) :=
  (isOpen_lt continuous_const continuous_fst).inter (hU.preimage continuous_toPlanar)

/-- `∂ₓ` and `∂ᵧ` as functions. -/
noncomputable def d1 (g : ℝ × ℝ → ℝ) (r : ℝ × ℝ) : ℝ := fderiv ℝ g r (1, 0)

noncomputable def d2 (g : ℝ × ℝ → ℝ) (r : ℝ × ℝ) : ℝ := fderiv ℝ g r (0, 1)

private theorem apply_pair (L : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) :
    L (a, b) = a * L (1, 0) + b * L (0, 1) := by
  have : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private theorem apply_pair' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ × ℝ →L[ℝ] F) (a b : ℝ) : L (a, b) = a • L (1, 0) + b • L (0, 1) := by
  have : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [this, map_add, map_smul, map_smul]

section Smooth

variable {g : ℝ × ℝ → ℝ} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
include hU hg

private theorem diffAt {r : ℝ × ℝ} (hr : r ∈ U) : DifferentiableAt ℝ g r :=
  (hg.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)

private theorem diffAt_fderiv {r : ℝ × ℝ} (hr : r ∈ U) : DifferentiableAt ℝ (fderiv ℝ g) r :=
  ((hg.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt (hU.mem_nhds hr)).differentiableAt
    (by simp)

private theorem smooth_d (w : ℝ × ℝ) : ContDiffOn ℝ ∞ (fun r => fderiv ℝ g r w) U :=
  (hg.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem fderiv_d {r : ℝ × ℝ} (hr : r ∈ U) (w u : ℝ × ℝ) :
    fderiv ℝ (fun r => fderiv ℝ g r w) r u = fderiv ℝ (fderiv ℝ g) r u w := by
  rw [fderiv_clm_apply (diffAt_fderiv hU hg hr) (differentiableAt_const _)]
  simp

/-- First derivatives of `g ∘ toPlanar`. -/
theorem fderiv_comp_toPlanar {q : ℝ × ℝ} (hq : q ∈ merSet U) (w : ℝ × ℝ) :
    fderiv ℝ (fun r => g (toPlanar r)) q w =
      w.1 / (2 * √q.1) * d1 g (toPlanar q) + w.2 * d2 g (toPlanar q) := by
  have h := (diffAt hU hg hq.2).hasFDerivAt.comp q (hasFDerivAt_toPlanar hq.1)
  rw [show (fun r => g (toPlanar r)) = g ∘ toPlanar from rfl, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, dPlanar_apply, d1, d2]
  exact apply_pair _ _ _

/-- Second derivatives of `g ∘ toPlanar`, in the frame `(1, 0)`, `(0, 1)`. -/
theorem hess_comp_toPlanar {p : ℝ × ℝ} (hp : p ∈ merSet U) (u w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ fun r => g (toPlanar r)) p u w =
      w.1 * (-(u.1 / (4 * p.1 * √p.1)) * d1 g (toPlanar p) +
        1 / (2 * √p.1) * (u.1 / (2 * √p.1) * fderiv ℝ (fderiv ℝ g) (toPlanar p) (1, 0) (1, 0) +
          u.2 * fderiv ℝ (fderiv ℝ g) (toPlanar p) (0, 1) (1, 0))) +
      w.2 * (u.1 / (2 * √p.1) * fderiv ℝ (fderiv ℝ g) (toPlanar p) (1, 0) (0, 1) +
        u.2 * fderiv ℝ (fderiv ℝ g) (toPlanar p) (0, 1) (0, 1)) := by
  have ht : 0 < p.1 := hp.1
  have hs : 0 < √p.1 := Real.sqrt_pos.mpr ht
  have hW : merSet U ∈ 𝓝 p := (isOpen_merSet hU).mem_nhds hp
  -- the smooth composite
  have hcomp : ContDiffOn ℝ ∞ (fun r => g (toPlanar r)) (merSet U) :=
    hg.comp (contDiffOn_toPlanar.mono fun q hq => hq.1) fun q hq => hq.2
  have hD : DifferentiableAt ℝ (fderiv ℝ fun r => g (toPlanar r)) p :=
    ((hcomp.fderiv_of_isOpen (isOpen_merSet hU) (m := ∞) (by simp)).contDiffAt
      hW).differentiableAt (by simp)
  -- `q ↦ D(g ∘ toPlanar)(q) w` near `p`
  have heq : (fun q => fderiv ℝ (fun r => g (toPlanar r)) q w) =ᶠ[𝓝 p] fun q =>
      w.1 * ((2 * √q.1)⁻¹ * d1 g (toPlanar q)) + w.2 * d2 g (toPlanar q) := by
    refine Filter.eventually_of_mem hW fun q hq => ?_
    beta_reduce
    rw [fderiv_comp_toPlanar hU hg hq]
    ring
  -- derivative of `(2 √t)⁻¹`
  have hA1 : HasDerivAt (fun s : ℝ => (2 * √s)⁻¹) (-(2 * (1 / (2 * √p.1))) / (2 * √p.1) ^ 2) p.1 :=
    ((Real.hasDerivAt_sqrt ht.ne').const_mul 2).inv (by positivity)
  have hA : HasFDerivAt (fun q : ℝ × ℝ => (2 * √q.1)⁻¹)
      ((-(2 * (1 / (2 * √p.1))) / (2 * √p.1) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hA1.comp_hasFDerivAt p hasFDerivAt_fst
  have hP := hasFDerivAt_toPlanar ht
  have h1 : HasFDerivAt (fun q => d1 g (toPlanar q))
      ((fderiv ℝ (d1 g) (toPlanar p)).comp (dPlanar p)) p :=
    (((smooth_d hU hg (1, 0)).contDiffAt (hU.mem_nhds hp.2)).differentiableAt
      (by simp)).hasFDerivAt.comp p hP
  have h2 : HasFDerivAt (fun q => d2 g (toPlanar q))
      ((fderiv ℝ (d2 g) (toPlanar p)).comp (dPlanar p)) p :=
    (((smooth_d hU hg (0, 1)).contDiffAt (hU.mem_nhds hp.2)).differentiableAt
      (by simp)).hasFDerivAt.comp p hP
  have hall : HasFDerivAt (fun q => w.1 * ((2 * √q.1)⁻¹ * d1 g (toPlanar q)) +
      w.2 * d2 g (toPlanar q)) _ p := ((hA.mul h1).const_mul w.1).add (h2.const_mul w.2)
  have hsw : fderiv ℝ (fderiv ℝ fun r => g (toPlanar r)) p u w =
      fderiv ℝ (fun q => fderiv ℝ (fun r => g (toPlanar r)) q w) p u := by
    rw [fderiv_clm_apply hD (differentiableAt_const w)]; simp
  rw [hsw, heq.fderiv_eq, hall.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, dPlanar_apply, smul_eq_mul, ContinuousLinearMap.coe_fst',
    FunLike.coe_smul, Pi.smul_apply]
  rw [show d1 g = fun r => fderiv ℝ g r (1, 0) from rfl,
    show d2 g = fun r => fderiv ℝ g r (0, 1) from rfl,
    fderiv_d hU hg hp.2, fderiv_d hU hg hp.2,
    apply_pair' (fderiv ℝ (fderiv ℝ g) (toPlanar p)) (u.1 / (2 * √p.1)) u.2]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hsq : √p.1 ^ 2 = p.1 := Real.sq_sqrt ht.le
  generalize √p.1 = r at hs hsq ⊢
  generalize p.1 = t at hsq ht ⊢
  subst hsq
  field_simp
  ring

/-- `∂ₜₜ (g ∘ toPlanar) = (g_xx - g_x / √t) / (4 t)`. -/
theorem hess11_comp_toPlanar {p : ℝ × ℝ} (hp : p ∈ merSet U) :
    fderiv ℝ (fderiv ℝ fun r => g (toPlanar r)) p (1, 0) (1, 0) =
      (fderiv ℝ (fderiv ℝ g) (toPlanar p) (1, 0) (1, 0) - d1 g (toPlanar p) / √p.1) /
        (4 * p.1) := by
  rw [hess_comp_toPlanar hU hg hp]
  have hs : 0 < √p.1 := Real.sqrt_pos.mpr hp.1
  have hsq : √p.1 ^ 2 = p.1 := Real.sq_sqrt hp.1.le
  generalize √p.1 = r at hs hsq ⊢
  generalize p.1 = t at hsq ⊢
  subst hsq
  field_simp
  ring

/-- `∂zz (g ∘ toPlanar) = g_yy`. -/
theorem hess22_comp_toPlanar {p : ℝ × ℝ} (hp : p ∈ merSet U) :
    fderiv ℝ (fderiv ℝ fun r => g (toPlanar r)) p (0, 1) (0, 1) =
      fderiv ℝ (fderiv ℝ g) (toPlanar p) (0, 1) (0, 1) := by
  rw [hess_comp_toPlanar hU hg hp]
  simp

end Smooth

namespace IsPlanarLabel

variable {v : ℝ × ℝ → ℝ} (h : IsPlanarLabel U v)
include h

/-- **The meridian label from the planar one**: `f (t, z) = v (√t - 1, z)` satisfies every field
of `QS.ZeroMomentExample.IsMeridianLabel` on `merSet U`. -/
theorem meridian :
    IsOpen (merSet U) ∧ ((1 : ℝ), (0 : ℝ)) ∈ merSet U ∧ (∀ p ∈ merSet U, 0 < p.1) ∧
    ContDiffOn ℝ ∞ (fun p => v (toPlanar p)) (merSet U) ∧
    (∀ p ∈ merSet U, 4 * p.1 * fderiv ℝ (fderiv ℝ fun r => v (toPlanar r) ^ 2) p (1, 0) (1, 0) +
      fderiv ℝ (fderiv ℝ fun r => v (toPlanar r) ^ 2) p (0, 1) (0, 1) =
        16 * p.1 * v (toPlanar p)) ∧
    v (toPlanar (1, 0)) = 0 ∧ fderiv ℝ (fun p => v (toPlanar p)) (1, 0) = 0 ∧
    (∀ a b : ℝ × ℝ, fderiv ℝ (fderiv ℝ fun p => v (toPlanar p)) (1, 0) a b =
      a.1 * b.1 / 2 + 2 * (a.2 * b.2)) := by
  have hU := h.isOpen
  have hcore : ((1 : ℝ), (0 : ℝ)) ∈ merSet U := ⟨by norm_num, by rw [toPlanar_one]; exact h.core⟩
  refine ⟨isOpen_merSet hU, hcore, fun p hp => hp.1,
    h.smooth.comp (contDiffOn_toPlanar.mono fun q hq => hq.1) fun q hq => hq.2, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hΨ : ContDiffOn ℝ ∞ (fun r => v r ^ 2) U := h.smooth.pow 2
    have ht : 0 < p.1 := hp.1
    have hs : 0 < √p.1 := Real.sqrt_pos.mpr ht
    have hsq : √p.1 ^ 2 = p.1 := Real.sq_sqrt ht.le
    have hx : 1 + (toPlanar p).1 = √p.1 := by simp [toPlanar]
    have hpde := h.pde _ hp.2
    rw [hx] at hpde
    rw [hess11_comp_toPlanar (g := fun r => v r ^ 2) hU hΨ hp,
      hess22_comp_toPlanar (g := fun r => v r ^ 2) hU hΨ hp]
    simp only [d1]
    generalize fderiv ℝ (fderiv ℝ fun r => v r ^ 2) (toPlanar p) (1, 0) (1, 0) = a at hpde ⊢
    generalize fderiv ℝ (fderiv ℝ fun r => v r ^ 2) (toPlanar p) (0, 1) (0, 1) = b at hpde ⊢
    generalize fderiv ℝ (fun r => v r ^ 2) (toPlanar p) (1, 0) = c at hpde ⊢
    generalize √p.1 = r at hs hsq hpde ⊢
    generalize p.1 = t at hsq ht ⊢
    subst hsq
    field_simp
    linear_combination hpde
  · rw [toPlanar_one]; exact h.value
  · have hd := ((h.smooth.contDiffAt (hU.mem_nhds h.core)).differentiableAt (by simp)).hasFDerivAt
    have hc := (show ((0 : ℝ), (0 : ℝ)) = toPlanar (1, 0) from toPlanar_one.symm) ▸ hd
    rw [show (fun p => v (toPlanar p)) = v ∘ toPlanar from rfl,
      (hc.comp ((1 : ℝ), (0 : ℝ)) (hasFDerivAt_toPlanar (by norm_num))).fderiv, toPlanar_one,
      h.critical, ContinuousLinearMap.zero_comp]
  · intro a b
    rw [hess_comp_toPlanar hU h.smooth hcore]
    simp only [d1, toPlanar_one, h.critical, h.hessian, zero_apply]
    norm_num
    ring

end IsPlanarLabel

end QS.MeridianLabel
