module

public import QS.Lib.ParticularConicCurve
public import QS.Lib.TaylorFieldLaurent
import QS.Lib.TaylorFieldReal
import QS.Proofs.MomentFieldChain
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Transfer of the two rates and of reality to the lower germs, in the
ordinary Taylor convention of `Pressure.taylorAt`. -/

@[expose] public section

namespace QS.ParticularConic

open TaylorField PowerSeries Filter Topology
open scoped ContDiff LaurentSeries

noncomputable section

def jet (s : ℝ) (f : ℝ → ℝ) : ℂ⸨X⸩ := realToLaurent (taylorSeries f s)

variable {f g : ℝ → ℝ} {s : ℝ}

theorem jet_eq (f : ℝ → ℝ) (s : ℝ) : Pressure.taylorAt f s = jet s f := by
  rfl

theorem jet_congr (h : f =ᶠ[𝓝 s] g) : jet s f = jet s g := by
  rw [jet, jet, taylorSeries_congr h]

theorem jet_deriv (s : ℝ) (f : ℝ → ℝ) : D (jet s f) = jet s (deriv f) := by
  rw [jet, jet, D, derivative_realToLaurent, taylorSeries_deriv]

theorem jet_value (h : jet s f = jet s g) : f s = g s := by
  have h' := realToLaurent_injective h
  simpa using congrArg PowerSeries.constantCoeff h'

theorem jet_ne (h : f s ≠ 0) : jet s f ≠ 0 :=
  realToLaurent_ne_zero (taylorSeries_ne_zero h)

theorem jet_const (s c : ℝ) : jet s (fun _ => c) = algebraMap ℝ ℂ⸨X⸩ c := by
  rw [jet, taylorSeries_const, ← realToLaurent_algebraMap, PowerSeries.algebraMap_eq]

theorem jet_add (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s) :
    jet s (fun u => f u + g u) = jet s f + jet s g := by
  rw [jet, taylorSeries_add hf hg, map_add]
  rfl

theorem jet_sub (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s) :
    jet s (fun u => f u - g u) = jet s f - jet s g := by
  rw [jet, taylorSeries_sub hf hg, map_sub]
  rfl

theorem jet_const_mul (s c : ℝ) (f : ℝ → ℝ) :
    jet s (fun u => c * f u) = algebraMap ℝ ℂ⸨X⸩ c * jet s f := by
  rw [jet, taylorSeries_const_mul, map_mul, ← realToLaurent_algebraMap, PowerSeries.algebraMap_eq]
  rfl

theorem jet_mul (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s) :
    jet s (fun u => f u * g u) = jet s f * jet s g := by
  rw [jet, taylorSeries_mul hf hg, map_mul]
  rfl

theorem jet_pow (hf : ContDiffAt ℝ ∞ f s) (m : ℕ) :
    jet s (fun u => f u ^ m) = jet s f ^ m := by
  rw [jet, taylorSeries_pow hf, map_pow]
  rfl

theorem jet_inv (hf : ContDiffAt ℝ ∞ f s) (hne : f s ≠ 0) :
    jet s (fun u => (f u)⁻¹) = (jet s f)⁻¹ := by
  rw [jet, taylorSeries_inv hf hne, realToLaurent_inv (by simpa using hne)]
  rfl

theorem jet_div (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s) (hne : g s ≠ 0) :
    jet s (fun u => f u / g u) = jet s f / jet s g := by
  simp only [div_eq_mul_inv]
  rw [jet_mul (g := fun u => (g u)⁻¹) hf (hg.inv hne), jet_inv hg hne]

theorem jet_real (h : jet s f ^ 2 + jet s g ^ 2 = 0) : jet s f = 0 := by
  unfold jet at h ⊢
  rw [← map_pow, ← map_pow, ← map_add] at h
  have he := realToLaurent_injective (h.trans (map_zero _).symm)
  rw [(TaylorField.sq_add_sq_eq_zero he).1, map_zero]

variable (d : PressureData)

theorem k_val (s : ℝ) : (d.germField s).val (d.coord s 0) = jet s d.k :=
  jet_eq _ _

theorem p_val (s : ℝ) : (d.germField s).val (d.coord s 2) = jet s d.pD :=
  jet_eq _ _

theorem y_val (s : ℝ) : (d.germField s).val (d.coord s 3) = jet s d.Yc :=
  jet_eq _ _

theorem n_val (s : ℝ) : (d.germField s).val
    (algebraMap ℂ (d.germField s) (d.profiles.n : ℂ)) = algebraMap ℝ ℂ⸨X⸩ d.profiles.n := by
  rw [AlgHom.commutes, complexC, PeriodicMoment.laurent_algebraMap_real]

theorem x_val (s : ℝ) : (d.germField s).val (d.germX s) = jet s d.x := by
  have hσ : (d.germField s).val (d.coord s 1) = jet s d.σ := jet_eq _ _
  rw [PressureData.germX, map_mul, map_neg, n_val, hσ]
  unfold PressureData.x
  rw [jet_const_mul, map_neg]

end

end QS.ParticularConic
