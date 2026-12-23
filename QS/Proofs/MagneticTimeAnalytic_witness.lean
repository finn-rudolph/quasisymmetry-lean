module

public import QS.Statements.MagneticTimeAnalytic_witness
import QS.Proofs.FillingExampleCalculus
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The shear flows of `statements/MagneticTimeAnalytic.md`.

For smooth profiles `f, g` the field `B = (f(y), 0, g(y))` with pressure `p₀ - (f(y)² + g(y)²)/2`
is a scalar MHD equilibrium on `ℝ³`, the shear `Φₜ(x, y, z) = (x + t f(y), y, z + t g(y))` is its
global flow, and `DΦₜ (0, 1, 0) = (t f'(y), 1, t g'(y))`. The coordinate calculus is that of
`QS/Proofs/FillingExampleCalculus.lean`.

The two examples of the English statement follow: `(f, g) = (y, 1)` with varying pressure and
`(f, g) = (cos y, sin y)` with constant pressure, each with a first variation that takes distinct
values at distinct times. -/

namespace QS.MagneticShear

open QS.FillingExample
open scoped ContDiff

variable {f g : ℝ → ℝ}

/-! ### Smoothness -/

private theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ (fun x : E3 => x i) :=
  contDiff_piLp_apply (p := 2)

private theorem contDiff_vec3 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f0 f1 f2 : H → ℝ} (h0 : ContDiff ℝ ∞ f0) (h1 : ContDiff ℝ ∞ f1) (h2 : ContDiff ℝ ∞ f2) :
    ContDiff ℝ ∞ (fun y => (!₂[f0 y, f1 y, f2 y] : E3)) := by
  rw [contDiff_piLp 2]
  intro i; fin_cases i <;> simpa

private theorem field_contDiff (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x : E3 => (!₂[f (x 1), 0, g (x 1)] : E3)) :=
  contDiff_vec3 (hf.comp (contDiff_coord 1)) contDiff_const (hg.comp (contDiff_coord 1))

private theorem pressure_contDiff (p₀ : ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x : E3 => p₀ - (f (x 1) ^ 2 + g (x 1) ^ 2) / 2) := by
  have hf1 := hf.comp (contDiff_coord 1)
  have hg1 := hg.comp (contDiff_coord 1)
  exact contDiff_const.sub (((hf1.pow 2).add (hg1.pow 2)).div_const 2)

private theorem flow_contDiff (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun u : ℝ × E3 =>
      (!₂[u.2 0 + u.1 * f (u.2 1), u.2 1, u.2 2 + u.1 * g (u.2 1)] : E3)) := by
  have c : ∀ i : Fin 3, ContDiff ℝ ∞ (fun u : ℝ × E3 => u.2 i) := fun i =>
    (contDiff_coord i).comp contDiff_snd
  have hf1 : ContDiff ℝ ∞ (fun u : ℝ × E3 => f (u.2 1)) := hf.comp (c 1)
  have hg1 : ContDiff ℝ ∞ (fun u : ℝ × E3 => g (u.2 1)) := hg.comp (c 1)
  exact contDiff_vec3 ((c 0).add (contDiff_fst.mul hf1)) (c 1) ((c 2).add (contDiff_fst.mul hg1))

/-! ### Derivatives in coordinates -/

private theorem hasFDerivAt_prof (hf : ContDiff ℝ ∞ f) (x : E3) :
    HasFDerivAt (fun y : E3 => f (y 1)) (lin3 0 (deriv f (x 1)) 0) x := by
  have hd : HasDerivAt f (deriv f (x 1)) (x 1) :=
    ((hf.differentiable (by simp)) (x 1)).hasDerivAt
  exact d3_congr (d3_comp hd (hasFDerivAt_coord1 x)) (by ring) (by ring) (by ring)

/-- The divergence of the shear field vanishes. -/
private theorem divergence_field (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E3) :
    divergence (fun x : E3 => (!₂[f (x 1), 0, g (x 1)] : E3)) x = 0 := by
  rw [divergence_vec3 (hasFDerivAt_prof hf x) (hasFDerivAt_lin3_const 0 x)
    (hasFDerivAt_prof hg x)]
  ring

/-- The curl of the shear field is `(g'(y), 0, -f'(y))`. -/
private theorem curl_field (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E3) :
    curl (fun x : E3 => (!₂[f (x 1), 0, g (x 1)] : E3)) x =
      !₂[deriv g (x 1), 0, -deriv f (x 1)] := by
  rw [curl_vec3 (hasFDerivAt_prof hf x) (hasFDerivAt_lin3_const 0 x) (hasFDerivAt_prof hg x)]
  refine ext3 ?_ ?_ ?_ <;> simp

/-- The pressure gradient is `(0, -(f f' + g g')(y), 0)`. -/
private theorem gradient_pressure (p₀ : ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : E3) :
    gradient (fun x : E3 => p₀ - (f (x 1) ^ 2 + g (x 1) ^ 2) / 2) x =
      !₂[0, -(f (x 1) * deriv f (x 1) + g (x 1) * deriv g (x 1)), 0] := by
  have h := d3_sub (hasFDerivAt_lin3_const p₀ x)
    (d3_mul (d3_add (d3_sq (hasFDerivAt_prof hf x)) (d3_sq (hasFDerivAt_prof hg x)))
      (hasFDerivAt_lin3_const (1 / 2) x))
  rw [gradient_of_lin3 (f := fun x : E3 => p₀ - (f (x 1) ^ 2 + g (x 1) ^ 2) / 2)
    (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp; ring))]
  refine ext3 ?_ ?_ ?_ <;> simp; ring

theorem isScalarMHD (p₀ : ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    IsScalarMHD Set.univ (fun x : E3 => (!₂[f (x 1), 0, g (x 1)] : E3))
      (fun x : E3 => p₀ - (f (x 1) ^ 2 + g (x 1) ^ 2) / 2) where
  isOpen := isOpen_univ
  field_smooth := (field_contDiff hf hg).contDiffOn
  pressure_smooth := (pressure_contDiff p₀ hf hg).contDiffOn
  solenoidal x _ := divergence_field hf hg x
  balance x _ := by
    rw [curl_field hf hg x, gradient_pressure p₀ hf hg x]
    refine ext3 ?_ ?_ ?_ <;> simp [cross_apply0, cross_apply1, cross_apply2]; ring

/-! ### The shear flow -/

/-- A component formula for the derivative of `!₂[f₀, f₁, f₂]`. -/
private theorem fderiv_vec3_apply {f0 f1 f2 : E3 → ℝ} {x : E3}
    {a0 b0 c0 a1 b1 c1 a2 b2 c2 : ℝ} (h0 : HasFDerivAt f0 (lin3 a0 b0 c0) x)
    (h1 : HasFDerivAt f1 (lin3 a1 b1 c1) x) (h2 : HasFDerivAt f2 (lin3 a2 b2 c2) x) (v : E3) :
    fderiv ℝ (fun y => (!₂[f0 y, f1 y, f2 y] : E3)) x v =
      !₂[lin3 a0 b0 c0 v, lin3 a1 b1 c1 v, lin3 a2 b2 c2 v] := by
  have hd := differentiableAt_vec3 h0.differentiableAt h1.differentiableAt h2.differentiableAt
  refine ext3 ?_ ?_ ?_ <;> rw [fderiv_apply_coord hd] <;> simp [h0.fderiv, h1.fderiv, h2.fderiv]

/-- Along the shear, the velocity is `(f(y), 0, g(y))`. -/
private theorem hasDerivAt_shear (x : E3) (t : ℝ) :
    HasDerivAt (fun t => (!₂[x 0 + t * f (x 1), x 1, x 2 + t * g (x 1)] : E3))
      (!₂[f (x 1), 0, g (x 1)]) t := by
  have h0 := HasDerivAt.const_add (x 0) (HasDerivAt.mul_const (hasDerivAt_id' t) (f (x 1)))
  have h2 := HasDerivAt.const_add (x 2) (HasDerivAt.mul_const (hasDerivAt_id' t) (g (x 1)))
  have h := hasDerivAt_vec3 h0 (hasDerivAt_const t (x 1)) h2
  rwa [one_mul, one_mul] at h

theorem trajectory (x : E3) :
    IsMagneticTrajectory Set.univ (fun x : E3 => (!₂[f (x 1), 0, g (x 1)] : E3)) Set.univ
      (fun t => (!₂[x 0 + t * f (x 1), x 1, x 2 + t * g (x 1)] : E3)) where
  isOpen := isOpen_univ
  interval := Set.ordConnected_univ
  nonempty := Set.univ_nonempty
  interior := Set.mapsTo_univ _ _
  velocity := by
    refine IsIntegralCurve.isIntegralCurveOn (fun t => ?_) _
    convert hasDerivAt_shear (f := f) (g := g) x t using 1
    simp

theorem isLocalMagneticFlow (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    IsLocalMagneticFlow Set.univ (fun x : E3 => (!₂[f (x 1), 0, g (x 1)] : E3)) Set.univ
      (fun t x => (!₂[x 0 + t * f (x 1), x 1, x 2 + t * g (x 1)] : E3)) where
  isOpen := isOpen_univ
  smooth := (flow_contDiff hf hg).contDiffOn
  initial x _ := ⟨Set.mem_univ _, ext3 (by simp) (by simp) (by simp)⟩
  trajectory x _ := by
    have h : magneticTimes Set.univ x = Set.univ := by ext; simp [magneticTimes]
    rw [h]
    exact trajectory x
  add x s t _ _ _ := by
    refine ext3 ?_ ?_ ?_ <;> simp <;> ring

/-- The first spatial variation in the direction `(0, 1, 0)`. -/
theorem fderiv_shear (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (t : ℝ) (x : E3) :
    fderiv ℝ (fun x : E3 => (!₂[x 0 + t * f (x 1), x 1, x 2 + t * g (x 1)] : E3)) x
        !₂[0, 1, 0] = !₂[t * deriv f (x 1), 1, t * deriv g (x 1)] := by
  have h0 : HasFDerivAt (fun y : E3 => y 0 + t * f (y 1)) (lin3 1 (t * deriv f (x 1)) 0) x :=
    d3_congr (d3_add (hasFDerivAt_coord0 x)
      (d3_mul (hasFDerivAt_lin3_const t x) (hasFDerivAt_prof hf x))) (by ring) (by ring) (by ring)
  have h2 : HasFDerivAt (fun y : E3 => y 2 + t * g (y 1)) (lin3 0 (t * deriv g (x 1)) 1) x :=
    d3_congr (d3_add (hasFDerivAt_coord2 x)
      (d3_mul (hasFDerivAt_lin3_const t x) (hasFDerivAt_prof hg x))) (by ring) (by ring) (by ring)
  rw [fderiv_vec3_apply h0 (hasFDerivAt_coord1 x) h2]
  refine ext3 ?_ ?_ ?_ <;> simp [lin3_apply]

end QS.MagneticShear

namespace QS

public theorem MagneticTimeAnalytic_witness.proof : MagneticTimeAnalytic_witness := by
  intro f g p₀ hf hg B p Φ
  exact ⟨MagneticShear.isScalarMHD p₀ hf hg, MagneticShear.isLocalMagneticFlow hf hg,
    fun x => ⟨MagneticShear.trajectory x, fun t => MagneticShear.fderiv_shear hf hg t x⟩⟩

end QS

namespace QS.MagneticShear

open QS.FillingExample
open scoped ContDiff

/-- The profiles `(f, g) = (y, 1)`: the pressure `p₀ - (y² + 1)/2` varies, and the first variation
`(t, 1, 0)` takes distinct values at distinct times. -/
public theorem linear_example (p₀ : ℝ) :
    let B : E3 → E3 := fun x => !₂[x 1, 0, 1]
    let p : E3 → ℝ := fun x => p₀ - (x 1 ^ 2 + 1 ^ 2) / 2
    let Φ : ℝ → E3 → E3 := fun t x => !₂[x 0 + t * x 1, x 1, x 2 + t * 1]
    IsScalarMHD Set.univ B p ∧ IsLocalMagneticFlow Set.univ B Set.univ Φ ∧
      p !₂[0, 0, 0] ≠ p !₂[0, 1, 0] ∧
      (∀ x : E3, ∀ t : ℝ, fderiv ℝ (Φ t) x !₂[0, 1, 0] = !₂[t, 1, 0]) ∧
      ∀ x : E3, ∀ s t : ℝ, s ≠ t → fderiv ℝ (Φ s) x !₂[0, 1, 0] ≠ fderiv ℝ (Φ t) x !₂[0, 1, 0] := by
  intro B p Φ
  have hf : ContDiff ℝ ∞ (fun y : ℝ => y) := contDiff_id
  have hg : ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ)) := contDiff_const
  have hd : ∀ x : E3, ∀ t : ℝ, fderiv ℝ (Φ t) x !₂[0, 1, 0] = !₂[t, 1, 0] := fun x t =>
    (fderiv_shear hf hg t x).trans (by simp)
  refine ⟨isScalarMHD p₀ hf hg, isLocalMagneticFlow hf hg, ?_, hd, fun x s t hst heq => hst ?_⟩
  · norm_num [p]
  · rw [hd, hd] at heq
    simpa only [vec3_apply0, fin3_apply0] using congrArg (fun v : E3 => v 0) heq

/-- The profiles `(f, g) = (cos y, sin y)`: the pressure is constant, and the first variation
`(-t sin y, 1, t cos y)` takes distinct values at distinct times. -/
public theorem helical_example (p₀ : ℝ) :
    let B : E3 → E3 := fun x => !₂[Real.cos (x 1), 0, Real.sin (x 1)]
    let p : E3 → ℝ := fun x => p₀ - (Real.cos (x 1) ^ 2 + Real.sin (x 1) ^ 2) / 2
    let Φ : ℝ → E3 → E3 := fun t x =>
      !₂[x 0 + t * Real.cos (x 1), x 1, x 2 + t * Real.sin (x 1)]
    IsScalarMHD Set.univ B p ∧ IsLocalMagneticFlow Set.univ B Set.univ Φ ∧
      (∀ x : E3, p x = p₀ - 1 / 2) ∧
      (∀ x : E3, ∀ t : ℝ, fderiv ℝ (Φ t) x !₂[0, 1, 0] =
        !₂[-(t * Real.sin (x 1)), 1, t * Real.cos (x 1)]) ∧
      ∀ x : E3, ∀ s t : ℝ, s ≠ t → fderiv ℝ (Φ s) x !₂[0, 1, 0] ≠ fderiv ℝ (Φ t) x !₂[0, 1, 0] := by
  intro B p Φ
  have hf : ContDiff ℝ ∞ Real.cos := Real.contDiff_cos
  have hg : ContDiff ℝ ∞ Real.sin := Real.contDiff_sin
  have hd : ∀ x : E3, ∀ t : ℝ, fderiv ℝ (Φ t) x !₂[0, 1, 0] =
      !₂[-(t * Real.sin (x 1)), 1, t * Real.cos (x 1)] := fun x t =>
    (fderiv_shear hf hg t x).trans (by simp)
  refine ⟨isScalarMHD p₀ hf hg, isLocalMagneticFlow hf hg, fun x => ?_, hd,
    fun x s t hst heq => hst ?_⟩
  · simp only [p, Real.cos_sq_add_sin_sq]
  · rw [hd, hd] at heq
    have h0 : s * Real.sin (x 1) = t * Real.sin (x 1) := by
      simpa only [vec3_apply0, fin3_apply0, neg_inj] using congrArg (fun v : E3 => v 0) heq
    have h2 : s * Real.cos (x 1) = t * Real.cos (x 1) := by
      simpa only [vec3_apply2, fin3_apply2] using congrArg (fun v : E3 => v 2) heq
    have h1 := Real.sin_sq_add_cos_sq (x 1)
    have h : (s - t) ^ 2 = 0 := by
      linear_combination (s - t) * Real.sin (x 1) * h0 + (s - t) * Real.cos (x 1) * h2 -
        (s - t) ^ 2 * h1
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)

end QS.MagneticShear
