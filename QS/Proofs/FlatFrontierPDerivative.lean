module

public import QS.Proofs.FlatFrontierInputSmooth
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Product rule for a row of invariant coefficients acting on mode n.
P carries the azimuthal frequency, T differentiates only the coefficients. -/

@[expose] public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierOrbit FrontierStrip FlatFixed
open scoped ContDiff

abbrev Col (m : ℕ) := Fin m → ℂ

noncomputable def actP {m : ℕ} (d : FlatCollar) (n : ℤ)
    (u : Plane → Col m) (y : Plane) : Col m := fun i => adv d n (fun z => u z i) y

variable {m : ℕ} {a u : Plane → Col m} {f g : Field} {y : Plane} {d : FlatCollar} {n : ℤ}

theorem diff_col (ha : ContDiffAt ℝ ∞ a y) (i : Fin m) :
    DifferentiableAt ℝ (fun t => a (y.1,t) i) y.2 :=
  (smooth_meridian (contDiffAt_pi.mp ha i)).differentiableAt (by simp)

theorem smooth_dot (ha : ContDiffAt ℝ ∞ a y) (hu : ContDiffAt ℝ ∞ u y) :
    ContDiffAt ℝ ∞ (fun z => a z ⬝ᵥ u z) y :=
  ContDiffAt.sum fun i _ => (contDiffAt_pi.mp ha i).mul (contDiffAt_pi.mp hu i)

theorem P_dot (d : FlatCollar) (n : ℤ) (ha : ContDiffAt ℝ ∞ a y) (hu : ContDiffAt ℝ ∞ u y) :
    adv d n (fun z => a z ⬝ᵥ u z) y = d.chartT a y ⬝ᵥ u y + a y ⬝ᵥ actP d n u y := by
  have he : dm (fun z => a z ⬝ᵥ u z) y = ∑ i,
      (deriv (fun t => a (y.1,t) i) y.2 * u y i + a y i * deriv (fun t => u (y.1,t) i) y.2) :=
    (HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i t => a (y.1,t) i * u (y.1,t) i) fun i _ =>
        (diff_col ha i).hasDerivAt.mul (diff_col hu i).hasDerivAt).deriv
  change (FlatFixed.scale d y)⁻¹ * dm (fun z => a z ⬝ᵥ u z) y +
    rot d n y * (a y ⬝ᵥ u y) = _
  rw [he]
  change _ = ((d.scaleT y)⁻¹ • dm a y) ⬝ᵥ u y + _
  simp only [dm,deriv_pi (diff_col ha),actP,dotProduct,Pi.smul_apply,Complex.real_smul,
    Pi.mul_apply,adv,Pi.add_apply,Pi.inv_apply,FlatFixed.scale,Complex.ofReal_inv,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem P_times (d : FlatCollar) (n : ℤ) (hf : ContDiffAt ℝ ∞ f y) (hg : ContDiffAt ℝ ∞ g y) :
    adv d n (fun z => f z * g z) y = d.chartT f y * g y + f y * adv d n g y := by
  have hd := ((smooth_meridian hf).differentiableAt (by simp)).hasDerivAt.fun_mul
    ((smooth_meridian hg).differentiableAt (by simp)).hasDerivAt
  change (FlatFixed.scale d y)⁻¹ * deriv (fun t => f (y.1,t) * g (y.1,t)) y.2 +
    rot d n y * (f y * g y) = _
  rw [hd.deriv]
  simp only [adv,FlatFixed.scale,chartT,scaleT,dm,Complex.real_smul,Complex.ofReal_inv,
    Pi.add_apply,Pi.mul_apply,Pi.inv_apply]
  ring

theorem P_add (d : FlatCollar) (n : ℤ) (hf : ContDiffAt ℝ ∞ f y) (hg : ContDiffAt ℝ ∞ g y) :
    adv d n (fun z => f z + g z) y = adv d n f y + adv d n g y := by
  simp only [adv,Pi.add_apply,Pi.mul_apply,Pi.inv_apply,dm,deriv_fun_add
    ((smooth_meridian hf).differentiableAt (by simp))
    ((smooth_meridian hg).differentiableAt (by simp))]
  ring

theorem P_const (d : FlatCollar) (n : ℤ) (f : Field) (y : Plane) (c : ℂ) :
    adv d n (fun z => c * f z) y = c * adv d n f y := by
  simp only [adv,Pi.add_apply,Pi.mul_apply,dm,deriv_const_mul_field]
  ring

theorem T_const (d : FlatCollar) (f : Field) (y : Plane) (c : ℂ) :
    d.chartT (fun z => c * f z) y = c * d.chartT f y := by
  simp only [chartT,Complex.real_smul,deriv_const_mul_field]
  ring

theorem step_eq (hv : d.Valid) {ε : ℝ} (hle : ε ≤ d.ε) (hy : y.1 ∈ Icc 0 ε) (f : Field) (n : ℤ) :
    stepP d n f y = (d.scaleT y : ℂ) * adv d n f y := by
  have hn := FlatFixed.scale_ne hv hle hy
  simp only [stepP,smul_eq_mul,paramM,twist,adv,rot,value,D,Pi.add_apply,
    Pi.mul_apply,Pi.inv_apply,omega,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_intCast]
  change _ = FlatFixed.scale d y * ((FlatFixed.scale d y)⁻¹ * _ + _)
  rw [mul_add,mul_inv_cancel_left₀ hn]
  unfold FlatFixed.scale
  ring

theorem vector_step (hv : d.Valid) {ε : ℝ} (hle : ε ≤ d.ε) (hy : y.1 ∈ Icc 0 ε)
    (hu : ContDiffAt ℝ ∞ u y) (n : ℤ) :
    stepP d n u y = (d.scaleT y : ℂ) • actP d n u y := by
  funext i
  rw [Pi.smul_apply,smul_eq_mul,actP,← step_eq hv hle hy]
  simp only [stepP,dm,deriv_pi (diff_col hu),Pi.sub_apply,Pi.smul_apply]

end QS.FrontierRows
