module

public import QS.Proofs.DefiniteChartStraight
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Lift the inverse transverse change to a map between the two solid
covers. Its longitude is the new longitude minus the correction on the
old disk. The original radius is a smooth profile of the new flux. -/

@[expose] public section

namespace QS.DefiniteDisk.Chart

open Set Filter BoozerDisk
open scoped ContDiff Topology

noncomputable section

variable {r δ c : ℝ} {T V : ℝ × ℝ → ℝ × ℝ} {j q₀ L : ℝ × ℝ → ℝ} {H Q : ℝ → ℝ}

def pull (L : ℝ × ℝ → ℝ) (V : ℝ × ℝ → ℝ × ℝ) (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (y.1 - L (V y.2), V y.2)

theorem smooth_pull (h : Straight q₀ j c r H Q T L) (hv : Inverse T V r δ) :
    ContDiffOn ℝ ∞ (pull L V) (tube δ) := by
  have hV : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ => V y.2) (tube δ) :=
    hv.smooth.comp contDiffOn_snd fun _ hy => hy.2
  exact (contDiffOn_fst.sub (h.smooth_L.comp hV (fun _ hy => hv.maps hy.2))).prodMk hV

theorem pull_deriv (h : Straight q₀ j c r H Q T L) (hv : Inverse T V r δ)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ tube δ) (w : ℝ × ℝ × ℝ) :
    fderiv ℝ (pull L V) y w =
      (w.1 - fderiv ℝ L (V y.2) (fderiv ℝ V y.2 w.2), fderiv ℝ V y.2 w.2) := by
  have hV := (hv.smooth.contDiffAt ((open_disc _).mem_nhds hy.2)).differentiableAt (by simp)
  have hL := (h.smooth_L.contDiffAt ((open_disc _).mem_nhds (hv.maps hy.2))).differentiableAt
    (by simp)
  have h1 := hV.hasFDerivAt.comp y (hasFDerivAt_snd (p := y))
  have h2 := hL.hasFDerivAt.comp y (f := V ∘ Prod.snd) h1
  have hd := ((hasFDerivAt_fst (p := y)).sub h2).prodMk h1
  exact DFunLike.congr_fun hd.fderiv w

/-- The inverse change takes the new straight velocity to the old projected velocity. -/
theorem pull_velocity (h : Straight q₀ j c r H Q T L) (hv : Inverse T V r δ)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ tube δ) :
    Q (ψ (V y.2)) • fderiv ℝ (pull L V) y (1, (c / H (ψ (V y.2))) • R y.2) =
      (q₀ (V y.2), (c / j (V y.2)) • R (V y.2)) := by
  have htr := h.transverse _ (hv.maps hy.2)
  rw [hv.right _ hy.2] at htr
  rw [← map_smul, pull_deriv h hv hy]
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_smul]
  rw [← htr, map_smul, hv.deriv _ hy.2, map_smul, smul_eq_mul]
  exact Prod.ext (sub_eq_of_eq_add (h.longitude _ (hv.maps hy.2)).symm) rfl

theorem inverse_flux (h : Straight q₀ j c r H Q T L) (hv : Inverse T V r δ)
    {z : ℝ × ℝ} (hz : z ∈ disc δ) : flux H (ψ (V z)) = ψ z := by
  rw [← h.radius _ (hv.maps hz), hv.right _ hz]

theorem inverse_radius (h : Straight q₀ j c r H Q T L) (hv : Inverse T V r δ) :
    ∃ u : ℝ → ℝ, ContDiffOn ℝ ∞ u (Ico 0 δ) ∧ MapsTo u (Ico 0 δ) (Ico 0 r) ∧
      ∀ z ∈ disc δ, u (ψ z) = ψ (V z) := by
  have hr : Radial δ (ψ ∘ V) := by
    intro z hz w hw he
    apply (flux_mono h.smooth_H h.pos_H).injOn (mem_flux (hv.maps hz)) (mem_flux (hv.maps hw))
    rw [inverse_flux h hv hz, inverse_flux h hv hw, he]
  exact ⟨profile (ψ ∘ V), smooth_profile (smooth_psi.comp_contDiffOn hv.smooth) hr,
    fun _ ht => mem_flux (hv.maps (axis_mem ht)), fun _ hz => (hr.eq_profile hz).symm⟩

theorem pull_fibers (hv : Inverse T V r δ) (L : ℝ × ℝ → ℝ)
    {y w : ℝ × ℝ × ℝ} (hy : y ∈ tube δ) (hw : w ∈ tube δ) :
    (pull L V y).2 = (pull L V w).2 ∧ SameAngle (pull L V y).1 (pull L V w).1 ↔
      y.2 = w.2 ∧ SameAngle y.1 w.1 := by
  simp only [pull, SameAngle, hv.inj.eq_iff hy.2 hw.2]
  apply and_congr_right
  intro he
  rw [he, sub_sub_sub_cancel_right]

end

end QS.DefiniteDisk.Chart
