module

public import QS.Proofs.DefiniteChartMean
public import QS.Proofs.DefiniteChartFlux
public import QS.Proofs.DefiniteChartInverse
import QS.Proofs.DefiniteDiskScale
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The polar change written entirely in Cartesian coordinates.
The optional reflection allows either orientation of the original section. -/

@[expose] public section

namespace QS.DefiniteDisk.Chart

open Set BoozerDisk
open scoped ContDiff Topology

noncomputable section

def flipV (σ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.1, σ * z.2)

def polar (σ : ℝ) (H : ℝ → ℝ) (α : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  Real.sqrt (ratio H (ψ z)) • flipV σ (rot (α z) z)

theorem flip_inj {σ : ℝ} (h : σ * σ = 1) : Function.Injective (flipV σ) := by
  have he : ∀ z, flipV σ (flipV σ z) = z := by simp [flipV, ← mul_assoc, h]
  exact Function.LeftInverse.injective (f := flipV σ) (g := flipV σ) he

variable {r σ : ℝ} {H : ℝ → ℝ} {α : ℝ × ℝ → ℝ}

theorem psi_polar (hσ : σ * σ = 1) (hH : ContDiffOn ℝ ∞ H (Ico 0 r))
    (hp : ∀ t ∈ Ico 0 r, 0 < H t) (α : ℝ × ℝ → ℝ) {z : ℝ × ℝ} (hz : z ∈ disc r) :
    ψ (polar σ H α z) = flux H (ψ z) := by
  have hflip : ∀ w, ψ (flipV σ w) = ψ w := by
    simp only [flipV, ψ, q, mul_pow, show σ ^ 2 = 1 by rwa [sq], one_mul, forall_const]
  rw [polar, psi_smul, Real.sq_sqrt (ratio_pos hH hp (mem_flux hz)).le, hflip, psi_rot,
    flux_ratio, mul_comm]

theorem smooth_scale (hH : ContDiffOn ℝ ∞ H (Ico 0 r)) (hp : ∀ t ∈ Ico 0 r, 0 < H t) :
    ContDiffOn ℝ ∞ (fun z => Real.sqrt (ratio H (ψ z))) (disc r) :=
  ((smooth_ratio hH).comp smooth_psi.contDiffOn (fun _ hz => mem_flux hz)).sqrt
    (fun _ hz => (ratio_pos hH hp (mem_flux hz)).ne')

theorem smooth_polar (σ : ℝ) (hH : ContDiffOn ℝ ∞ H (Ico 0 r)) (hp : ∀ t ∈ Ico 0 r, 0 < H t)
    (hα : ContDiffOn ℝ ∞ α (disc r)) :
    ContDiffOn ℝ ∞ (polar σ H α) (disc r) := by
  apply (smooth_scale hH hp).smul
  unfold flipV rot
  fun_prop

theorem polar_inj (hr : 0 < r) (hσ : σ * σ = 1) (hH : ContDiffOn ℝ ∞ H (Ico 0 r))
    (hp : ∀ t ∈ Ico 0 r, 0 < H t) (hα : ContDiffOn ℝ ∞ α (disc r)) (h0 : α 0 = 0) :
    Function.Injective (fderiv ℝ (polar σ H α) 0) := by
  have hmem := (open_disc _).mem_nhds (zero_disc hr)
  apply injective_at_zero (L := fun z v => Real.sqrt (ratio H (ψ z)) • flipV σ (rot (α z) v))
    (((smooth_polar σ hH hp hα).contDiffAt hmem).differentiableAt (by simp))
  · intro v
    apply ((smooth_scale hH hp).contDiffAt hmem).differentiableAt (by simp) |>.smul
    have hd := (hα.contDiffAt hmem).differentiableAt (by simp)
    unfold flipV rot
    fun_prop
  · intro t v
    simp only [polar, rot, flipV, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.mk.injEq]
    constructor <;> ring
  · intro u v huv
    have hne := (Real.sqrt_pos.mpr (ratio_pos hH hp (mem_flux (zero_disc hr)))).ne'
    simp only [h0, rot_zero] at huv
    exact flip_inj hσ (smul_right_injective _ hne huv)

theorem rot_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E}
    {z : ℝ × ℝ} (hd : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t => f (rot t z)) (fderiv ℝ f z (R z)) 0 := by
  have h : HasDerivAt (fun t => rot t z) (R z) 0 := by
    simpa only [R, rot_zero] using hasDerivAt_rot z 0
  exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (rot_zero z).symm

theorem polar_derivative (hσ : σ * σ = 1) {z : ℝ × ℝ}
    (hd : DifferentiableAt ℝ (polar σ H α) z) {k : ℝ}
    (ha : HasDerivAt (fun t => α (rot t z)) (k - 1) 0) :
    fderiv ℝ (polar σ H α) z (R z) = (σ * k) • R (polar σ H α z) := by
  have hsum : HasDerivAt (fun t => α (rot t z) + t) k 0 := by
    simpa using! ha.add (hasDerivAt_id' 0)
  have hrot : HasDerivAt (fun t => rot (α (rot t z) + t) z) (k • R (rot (α z) z)) 0 := by
    simpa only [Function.comp_def, rot_zero, add_zero, R] using
      (hasDerivAt_rot z (α (rot 0 z) + 0)).scomp 0 (h := fun t => α (rot t z) + t) hsum
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (σ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hflip := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hrot
  have he := hflip.const_smul (Real.sqrt (ratio H (ψ z)))
  apply (rot_derivative hd).unique
  have hh : (σ * k) • R (polar σ H α z) =
      Real.sqrt (ratio H (ψ z)) • ((k • R (rot (α z) z)).1, σ * (k • R (rot (α z) z)).2) := by
    simp only [polar, flipV, R, Prod.smul_mk,
      smul_eq_mul, Prod.mk.injEq]
    constructor
    · linear_combination -(k * Real.sqrt (ratio H (ψ z)) * (rot (α z) z).2) * hσ
    · ring
  rw [hh]
  simp only [polar, psi_rot, rot_add]
  exact he

end

end QS.DefiniteDisk.Chart
