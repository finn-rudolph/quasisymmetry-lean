module

public import QS.Proofs.DefiniteChartProfile
public import QS.Lib.PeriodicMean
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Circle averages and angular primitives as smooth functions on an open Cartesian disk. -/

@[expose] public section

namespace QS.DefiniteDisk.Chart

open BoozerDisk Set Filter Real
open scoped ContDiff Topology

noncomputable section

variable {δ : ℝ} {f : ℝ × ℝ → ℝ}

theorem rot_mem_disc {z : ℝ × ℝ} (hz : z ∈ disc δ) (t : ℝ) : rot t z ∈ disc δ := by
  change ψ _ < δ
  rw [psi_rot]
  exact hz

theorem rot_add (u v : ℝ) (z : ℝ × ℝ) : rot u (rot v z) = rot (u + v) z := by
  simp only [rot, cos_add, sin_add, Prod.mk.injEq]
  constructor <;> ring

@[simp] theorem rot_zero (z : ℝ × ℝ) : rot 0 z = z := by simp [rot]
@[simp] theorem rot_origin (v : ℝ) : rot v 0 = 0 := by simp [rot]

theorem rot_period (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    Function.Periodic (fun v => f (rot v z)) (2 * π) := by
  intro u
  simp only [rot, cos_add_two_pi, sin_add_two_pi]

def avg (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (∫ v in (0 : ℝ)..2 * π, f (rot v z)) / (2 * π)

def primitive (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (∫ v in (0 : ℝ)..2 * π, v * (f (rot v z) - avg f z)) / (2 * π)

theorem avg_rot (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (u : ℝ) : avg f (rot u z) = avg f z := by
  simp only [avg, rot_add]
  rw [integral_period_shift (rot_period f z) u]

theorem avg_radial (δ : ℝ) (f : ℝ × ℝ → ℝ) : Radial δ (avg f) := by
  intro z _ w _ he
  obtain ⟨u, hu⟩ := exists_rot z
  obtain ⟨v, hv⟩ := exists_rot w
  rw [← avg_rot f z u, ← avg_rot f w v, hu, hv, he]

@[simp] theorem avg_zero (f : ℝ × ℝ → ℝ) : avg f 0 = f 0 := by
  simp [avg]

@[simp] theorem primitive_zero (f : ℝ × ℝ → ℝ) : primitive f 0 = 0 := by simp [primitive]

private theorem smooth_rot_eval (hf : ContDiffOn ℝ ∞ f (disc δ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry fun z v => f (rot v z))
        (disc δ ×ˢ uIcc 0 (2 * π)) :=
  hf.comp (g := f) (f := fun p : (ℝ × ℝ) × ℝ => rot p.2 p.1)
    (by unfold rot; fun_prop) fun p hp => rot_mem_disc hp.1 p.2

theorem smooth_avg (hf : ContDiffOn ℝ ∞ f (disc δ)) :
    ContDiffOn ℝ ∞ (avg f) (disc δ) :=
  ((smooth_rot_eval hf).parametric_intervalIntegral (open_disc δ)).div_const _

theorem smooth_primitive (hf : ContDiffOn ℝ ∞ f (disc δ)) :
    ContDiffOn ℝ ∞ (primitive f) (disc δ) := by
  have hh : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry fun z v => v * (f (rot v z) - avg f z))
      (disc δ ×ˢ uIcc 0 (2 * π)) :=
    contDiffOn_snd.mul ((smooth_rot_eval hf).sub
      ((smooth_avg hf).comp contDiffOn_fst (fun _ h => h.1)))
  exact (hh.parametric_intervalIntegral (open_disc δ)).div_const _

theorem derivative_primitive (hf : ContDiffOn ℝ ∞ f (disc δ)) {z : ℝ × ℝ}
    (hz : z ∈ disc δ) :
    HasDerivAt (fun t => primitive f (rot t z)) (f z - avg f z) 0 := by
  let g := fun v => f (rot v z) - avg f z
  have hp : Function.Periodic g (2 * π) := by
    intro v
    unfold g
    rw [show f (rot (v + 2 * π) z) = _ from rot_period f z v]
  have hc : Continuous fun v => f (rot v z) :=
    hf.continuousOn.comp_continuous (by unfold rot; fun_prop) (rot_mem_disc hz)
  have hmean : ∫ v in (0 : ℝ)..2 * π, g v = 0 := by
    unfold g
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, avg, mul_div_cancel₀ _ (by positivity),
      sub_self]
  have hd := (hasDerivAt_weighted_shift (hc.sub continuous_const) hp hmean 0).div_const (2 * π)
  have h0 : 2 * π ≠ 0 := by positivity
  have he : (fun t => primitive f (rot t z)) =
      fun t => (∫ v in (0 : ℝ)..2 * π, v * g (v + t)) / (2 * π) := by
    funext t
    simp only [primitive, rot_add, avg_rot, g]
  rw [he]
  simpa only [mul_div_cancel_left₀ _ h0, g, Pi.sub_apply, rot_zero] using hd

end

end QS.DefiniteDisk.Chart
