module

public import QS.Defs.DiskGauges
import QS.Proofs.DefiniteBoozerDisk
import QS.Proofs.DefiniteBoozerDisk_witness
import QS.Proofs.DiskRadialBasic
import QS.Proofs.DiskRadialPhysics
import QS.Proofs.RadialTransport
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Sqrt

/-! The physical disk shared by the witnesses of `RadialTransport` and `PressureRows`. The varying
example of `DefiniteBoozerDisk` has pressure proportional to the action primitive when the
pressure offset is zero. -/

namespace QS.RadialTransportWitness

open BoozerDisk DiskRadial Set Filter Topology

/-- If the primitive in the disk equals a constant multiple of the pressure, the same
multiple of the pressure slope equals the signed speed. Cancel the radial factor only
at positive flux and pass to the center by continuity of the one-sided derivative. -/
private theorem speed_eq_scaled_slope {U : Set E3} {B : E3 → E3} {p : E3 → ℝ}
    {d : BoozerDisk} (hd : IsBoozerDisk U B p d) {F : ℝ × ℝ × ℝ → ℝ} {C : ℝ}
    (he : EqOn F (fun y => C * d.pPhys (ψ y.2)) d.domain)
    (hF : ∀ y ∈ d.domain, ∀ v : ℝ × ℝ × ℝ, fderiv ℝ F y v =
      d.w (ψ y.2) * (y.2.1 * v.2.1 + y.2.2 * v.2.2)) :
    EqOn d.w (fun h => C * BoozerDisk.slope d.pPhys h) d.fluxes := by
  have hoff : EqOn d.w (fun h => C * BoozerDisk.slope d.pPhys h) (Ioo 0 d.δ) := by
    intro h hh
    let r := Real.sqrt (2 * h)
    let y : ℝ × ℝ × ℝ := (0, r, 0)
    have hr : 0 < r := Real.sqrt_pos.2 (mul_pos (by norm_num) hh.1)
    have hψ : ψ y.2 = h := by
      simp only [ψ, q, y, r, Real.sq_sqrt (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hh.1.le)]
      ring
    have hy : y ∈ d.domain := mem_domain.2 (hψ ▸ hh.2)
    have hp := profile_differentiableAt hd.smooth_pressure
      (show 0 < ψ y.2 by rw [hψ]; exact hh.1) (mem_domain.1 hy)
    have ev := he.eventuallyEq_of_mem ((isOpen_domain d).mem_nhds hy)
    have hder := hF y hy (0, 1, 0)
    rw [ev.fderiv_eq, fderiv_const_mul (differentiableAt_profile3 hp),
      smul_apply, smul_eq_mul, fderiv_profile3 hp, hψ] at hder
    change d.w h = C * BoozerDisk.slope d.pPhys h
    rw [slope_eq_deriv hh.1]
    apply mul_right_cancel₀ hr.ne'
    simpa [y, mul_assoc] using hder.symm
  exact hoff.of_subset_closure (continuousOn_const.mul hd.smooth_speed.continuousOn)
    (continuousOn_const.mul (contDiffOn_slope hd.smooth_pressure).continuousOn)
    Ioo_subset_Ico_self (by rw [closure_Ioo hd.flux_pos.ne]; exact Ico_subset_Icc_self)

open FillingExample in
/-- The negative primitive of `DefiniteBoozerDisk` gives negative signed speed and negative
pressure slope in the normalized units. -/
private theorem negative_disk :
    ∃ (V : Set E3) (B : E3 → E3) (p : E3 → ℝ) (d : BoozerDisk),
      IsBoozerDisk V B p d ∧ d.n < 0 ∧ BoozerDisk.slope d.pPhys 0 < 0 := by
  obtain ⟨hf, hc, hs⟩ := DefiniteBoozerDisk_witness.proof 0 (-1) (Or.inr rfl)
  obtain ⟨a, d, hd, hcov⟩ :=
    DefiniteBoozerDisk.proof _ _ _ _ _ _ hf _ _ _ _ _ _ _ _ _ hc hs
  have h0 : (0 : ℝ) ∈ d.fluxes := ⟨le_rfl, hd.flux_pos⟩
  have hw : d.w 0 < 0 := by simpa using hcov.sign 0 h0
  refine ⟨_, _, _, d, hd, neg_of_mul_neg_right hw hd.g_pos.le, ?_⟩
  let C := a.d ^ 2 * a.b₀ / 10
  have hb := hcov.strength_pos
  have hl := hcov.length_pos
  have hC : 0 < C := by unfold C; positivity
  have he : EqOn (a.primitive ((-1 : ℝ) • s) ∘ d.X)
      (fun y => C * d.pPhys (ψ y.2)) d.domain := by
    intro y hy
    simp only [Function.comp_apply, ← hd.pressure y hy]
    simp only [DiskScale.primitive, DiskScale.pressure, pressure, Pi.smul_apply, smul_eq_mul, C]
    field_simp
    ring
  rw [speed_eq_scaled_slope hd he hcov.primitive h0] at hw
  exact neg_of_mul_neg_right hw hC.le

/-- Center the disk of `DefiniteBoozerDisk` with `RadialTransport`. The possibly smaller flux
interval still contains a right neighborhood of zero, so the gauge preserves the pressure
slope there. -/
public theorem gauged_disk :
    ∃ (U : Set E3) (B : E3 → E3) (p : E3 → ℝ) (d : BoozerDisk),
      IsBoozerDisk U B p d ∧ d.n < 0 ∧ BoozerDisk.slope d.pPhys 0 ≠ 0 ∧ d.InGauge := by
  obtain ⟨U, B, p, d, hd, hn, hp⟩ := negative_disk
  obtain ⟨e, V, he, hchange, hg⟩ := (RadialTransport.proof U B p d hd).2.1
  have h0 : (0 : ℝ) ∈ e.fluxes := ⟨le_rfl, he.flux_pos⟩
  have hn' : e.n = d.n := (hchange.same_profiles 0 h0).2.2.2.1
  have hpress : EqOn e.pPhys d.pPhys e.fluxes :=
    fun h hh => (hchange.same_profiles h hh).2.2.2.2
  have hs : BoozerDisk.slope e.pPhys 0 = BoozerDisk.slope d.pPhys 0 := by
    rw [slope_eq_derivWithin h0, slope_eq_derivWithin h0]
    exact derivWithin_congr hpress (hpress h0)
  exact ⟨U, B, p, e, he, hn' ▸ hn, hs ▸ hp.ne, hg⟩

end QS.RadialTransportWitness
