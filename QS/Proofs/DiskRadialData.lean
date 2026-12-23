module

public import QS.Defs.DiskTransport
import QS.Proofs.DiskRadialBasic
import QS.Proofs.DiskRadialCalc
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Smoothness of the Jacobian `S`, its angular mean and the factor `p_ψ/ω` on a
normalized Boozer disk; `S` does not depend on `l`. -/

namespace QS
namespace DiskRadial

open BoozerDisk Real Set
open scoped ContDiff

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk}

/-! ### The data of the disk -/

public theorem omega_ne_zero (hd : IsBoozerDisk U B p d) {h : ℝ} (hh : h ∈ Ico 0 d.δ) : d.omega h ≠ 0 :=
  right_ne_zero_of_mul (hd.transverse h hh)

public theorem S_smooth (hd : IsBoozerDisk U B p d) :
    ContDiffOn ℝ ∞ d.S {y | ψ y.2 < d.δ} := by
  have : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ =>
      (d.G (ψ y.2) + d.omega (ψ y.2) * d.I (ψ y.2)) / d.b y.2 ^ 2) {y | ψ y.2 < d.δ} := by
    apply ContDiffOn.div
    · exact (contDiffOn_profile hd.smooth_G).add
        ((contDiffOn_profile hd.smooth_speed).mul (contDiffOn_profile hd.smooth_I))
    · exact (hd.smooth_strength.comp contDiff_snd.contDiffOn (fun y hy => hy)).pow 2
    · intro y hy; exact pow_ne_zero 2 (hd.strength_pos y.2 hy).ne'
  exact this.congr (fun y hy => hd.jacobian y (mem_domain.2 hy))

public theorem S_l (hd : IsBoozerDisk U B p d) {z : ℝ × ℝ} (hz : ψ z < d.δ) (l l' : ℝ) :
    d.S (l, z) = d.S (l', z) := by
  rw [hd.jacobian (l, z) (mem_domain.2 hz), hd.jacobian (l', z) (mem_domain.2 hz)]

public theorem meanS_smooth (hd : IsBoozerDisk U B p d) :
    ContDiffOn ℝ ∞ (mean d.S) {y | ψ y.2 < d.δ} := by
  have h1 := contDiffOn_rotIntegral (S_smooth hd) (k := fun _ => 1) contDiff_const 0 (2 * π)
  refine (h1.div_const (2 * π)).congr (fun y _ => ?_)
  simp [mean]

public theorem meanS_l (hd : IsBoozerDisk U B p d) {z : ℝ × ℝ} (hz : ψ z < d.δ) (l l' : ℝ) :
    mean d.S (l, z) = mean d.S (l', z) := by
  simp only [mean]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  exact S_l hd (by rw [ψ_turn]; exact hz) l l'

/-- `S - ⟨S⟩`, the centered source. -/
public theorem F_smooth (hd : IsBoozerDisk U B p d) :
    ContDiffOn ℝ ∞ (d.S - mean d.S) {y | ψ y.2 < d.δ} :=
  (S_smooth hd).sub (meanS_smooth hd)

/-- The factor `p_ψ/ω`. -/
public theorem factor_smooth (hd : IsBoozerDisk U B p d) :
    ContDiffOn ℝ ∞ (fun h => BoozerDisk.slope d.pPhys h / d.omega h) (Ico 0 d.δ) :=
  (contDiffOn_slope hd.smooth_pressure).div hd.smooth_speed (fun _ hh => omega_ne_zero hd hh)

/-- The centered source `S - ⟨S⟩` has zero angular mean. -/
public theorem meanF_zero (hd : IsBoozerDisk U B p d) {w : ℝ × ℝ} (hw : ψ w < d.δ) (l : ℝ) :
    mean (d.S - mean d.S) (l, w) = 0 := by
  rw [mean_sub (S_smooth hd).continuousOn (meanS_smooth hd).continuousOn (y := (l, w)) hw,
    mean_mean, sub_self]

end DiskRadial
end QS
