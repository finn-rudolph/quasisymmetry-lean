module

public import QS.Defs.DiskTransport
import QS.Proofs.DiskRadialBasic
import QS.Proofs.DiskRadialJets
import QS.Proofs.DiskRadialCalc
import QS.Proofs.DiskRadialData
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The centered split `β = β_part + H` of `RadialTransport` for a disk in the gauges. -/

namespace QS
namespace DiskRadial

open BoozerDisk Real Set
open scoped ContDiff

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk}

/-! ### The particular term -/

public theorem particular_smooth (hd : IsBoozerDisk U B p d) :
    ContDiffOn ℝ ∞ d.particular {y | ψ y.2 < d.δ} := by
  have h1 := contDiffOn_rotIntegral (F_smooth hd) (k := fun t => t) contDiff_id 0 (2 * π)
  exact (contDiffOn_profile (factor_smooth hd)).mul (h1.div_const (2 * π))

public theorem particular_independent (hd : IsBoozerDisk U B p d) :
    ∀ z ∈ d.disk, ∀ l : ℝ, d.particular (l, z) = d.particular (0, z) := by
  intro z hz l
  simp only [particular]
  congr 2
  apply intervalIntegral.integral_congr
  intro t _
  have ht : ψ (turn t z) < d.δ := by rw [ψ_turn]; exact hz
  simp only [Pi.sub_apply]
  rw [S_l hd ht l 0, meanS_l hd ht l 0]

/-- The rotation-integral form of the particular term along a circle. -/
theorem particular_turn (d : BoozerDisk) (l s : ℝ) (z : ℝ × ℝ) :
    d.particular (l, turn s z) = BoozerDisk.slope d.pPhys (ψ z) / d.omega (ψ z) *
      ((∫ t in (0 : ℝ)..2 * π, t * (d.S - mean d.S) (l, turn (t + s) z)) / (2 * π)) := by
  simp only [particular, ψ_turn, turn_turn]

/-- The particular term has zero angular mean (Fubini and the zero mean of `S - ⟨S⟩`). -/
public theorem particular_centered (hd : IsBoozerDisk U B p d) :
    ∀ y ∈ d.domain, mean d.particular y = 0 := by
  rintro ⟨l, z⟩ hy
  have hz : ψ z < d.δ := mem_domain.1 hy
  have hFc := (F_smooth hd).continuousOn
  have hcont : Continuous (Function.uncurry
      (fun s t : ℝ => t * (d.S - mean d.S) (l, turn (t + s) z))) :=
    continuous_snd.mul (continuous_tube_comp hFc continuous_const
      (continuous_snd.add continuous_fst) hz)
  have key : ∫ s in (0 : ℝ)..2 * π, ∫ t in (0 : ℝ)..2 * π,
      t * (d.S - mean d.S) (l, turn (t + s) z) = 0 := by
    rw [integral_swap hcont]
    have h0 : ∀ t : ℝ, ∫ s in (0 : ℝ)..2 * π, t * (d.S - mean d.S) (l, turn (t + s) z) = 0 := by
      intro t
      rw [intervalIntegral.integral_const_mul]
      have e : ∀ s : ℝ, turn (t + s) z = turn s (turn t z) := by
        intro s; rw [turn_turn, add_comm]
      simp_rw [e]
      rw [integral_circle_eq_mean, meanF_zero hd (by rw [ψ_turn]; exact hz)]
      ring
    simp_rw [h0]
    simp
  show (∫ s in (0 : ℝ)..2 * π, d.particular (l, turn s z)) / (2 * π) = 0
  simp_rw [particular_turn]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, key]
  simp

/-- `ω R β_part = p_ψ (S - ⟨S⟩)`: differentiate the rotation integral along the circle. -/
public theorem particular_angular (hd : IsBoozerDisk U B p d) :
    ∀ y ∈ d.domain, d.omega (ψ y.2) * R d.particular y =
      BoozerDisk.slope d.pPhys (ψ y.2) * (d.S y - mean d.S y) := by
  rintro ⟨l, z⟩ hy
  have hz : ψ z < d.δ := mem_domain.1 hy
  set g : ℝ → ℝ := fun τ => (d.S - mean d.S) (l, turn τ z) with hg
  have hgc : Continuous g := continuous_circle (F_smooth hd).continuousOn l hz
  have hgp : Function.Periodic g (2 * π) := by
    intro τ; simp only [hg, (turn_periodic z) τ]
  have hg0 : ∫ τ in (0 : ℝ)..2 * π, g τ = 0 := by
    simp only [hg]
    rw [integral_circle_eq_mean, meanF_zero hd hz]; ring
  have hkc : Continuous (fun τ => τ * g τ) := continuous_id.mul hgc
  -- the rotation integral as a difference of primitives
  have hΦ : ∀ s : ℝ, (∫ t in (0 : ℝ)..2 * π, t * g (t + s)) =
      (∫ τ in (0 : ℝ)..s + 2 * π, τ * g τ) - ∫ τ in (0 : ℝ)..s, τ * g τ := by
    intro s
    have e1 := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
      (fun τ => (τ - s) * g τ) s
    simp only [add_sub_cancel_right, zero_add] at e1
    rw [e1, add_comm (2 * π) s]
    have e2 : ∀ τ : ℝ, (τ - s) * g τ = τ * g τ - s * g τ := fun τ => by ring
    simp_rw [e2]
    rw [intervalIntegral.integral_sub (hkc.intervalIntegrable _ _)
        ((show Continuous (fun τ => s * g τ) from continuous_const.mul hgc).intervalIntegrable
          _ _),
      intervalIntegral.integral_const_mul, hgp.intervalIntegral_add_eq s 0, zero_add, hg0,
      mul_zero, sub_zero,
      intervalIntegral.integral_interval_sub_left (hkc.intervalIntegrable _ _)
        (hkc.intervalIntegrable _ _)]
  have hder : HasDerivAt (fun s : ℝ => ∫ t in (0 : ℝ)..2 * π, t * g (t + s))
      ((0 + 2 * π) * g (0 + 2 * π) * 1 - 0 * g 0) 0 := by
    simp_rw [hΦ]
    have h1 : HasDerivAt (fun s : ℝ => ∫ τ in (0 : ℝ)..s + 2 * π, τ * g τ)
        ((0 + 2 * π) * g (0 + 2 * π) * 1) 0 := by
      have hin : HasDerivAt (fun s : ℝ => s + 2 * π) 1 0 := (hasDerivAt_id 0).add_const _
      exact (hkc.integral_hasStrictDerivAt 0 (0 + 2 * π)).hasDerivAt.comp 0 hin
    exact h1.sub (hkc.integral_hasStrictDerivAt 0 0).hasDerivAt
  set c := BoozerDisk.slope d.pPhys (ψ z) / d.omega (ψ z) with hc
  have hfun : (fun s : ℝ => d.particular (l, turn s z)) =
      fun s => c * ((∫ t in (0 : ℝ)..2 * π, t * g (t + s)) / (2 * π)) := by
    funext s; rw [particular_turn]
  have hder2 : HasDerivAt (fun s : ℝ => d.particular (l, turn s z))
      (c * (((0 + 2 * π) * g (0 + 2 * π) * 1 - 0 * g 0) / (2 * π))) 0 := by
    rw [hfun]; exact (hder.div_const _).const_mul c
  have hdiff : DifferentiableAt ℝ d.particular (l, turn 0 z) :=
    differentiableAt_of_tube (particular_smooth hd) (by simp only [ψ_turn]; exact hz)
  have hR := (hasDerivAt_rot hdiff).unique hder2
  rw [turn_zero] at hR
  have hω : d.omega (ψ z) ≠ 0 := omega_ne_zero hd ⟨ψ_nonneg _, hz⟩
  have hg2 : g (0 + 2 * π) = g 0 := hgp 0
  have hgz : g 0 = (d.S - mean d.S) (l, z) := by simp only [hg, turn_zero]
  show d.omega (ψ z) * R d.particular (l, z) =
    BoozerDisk.slope d.pPhys (ψ z) * (d.S (l, z) - mean d.S (l, z))
  rw [hR, hg2, hgz, hc, Pi.sub_apply]
  field_simp
  ring

/-- A smooth periodic transported function with zero angular mean has zero
longitudinal mean: its `l`-integral is rotation invariant (`ω ≠ 0`), so equals its own angular
mean, which is the `l`-integral of the angular mean. -/
public theorem longitudinal_of_transport {δ g : ℝ} {sp : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    (hsp : ∀ h ∈ Ico 0 δ, sp h ≠ 0) (hf : ContDiffOn ℝ ∞ f {y | ψ y.2 < δ})
    (hper : ∀ z : ℝ × ℝ, ψ z < δ → Function.Periodic (fun l => f (l, z)) (2 * π * g))
    (htr : ∀ y : ℝ × ℝ × ℝ, ψ y.2 < δ → along sp f y = 0)
    (hc : ∀ y : ℝ × ℝ × ℝ, ψ y.2 < δ → mean f y = 0) :
    ∀ z : ℝ × ℝ, ψ z < δ → (∫ l in (0 : ℝ)..2 * π * g, f (l, z)) = 0 := by
  intro z hz
  have hfc := hf.continuousOn
  -- the `l`-integral of the angular derivative vanishes on every circle
  have hR0 : ∀ σ : ℝ, (∫ l in (0 : ℝ)..2 * π * g, R f (l, turn σ z)) = 0 := by
    intro σ
    have hw : ψ (turn σ z) < δ := by rw [ψ_turn]; exact hz
    have hspw : sp (ψ (turn σ z)) ≠ 0 := hsp _ ⟨ψ_nonneg _, hw⟩
    have e : ∀ l : ℝ, R f (l, turn σ z) =
        -(fderiv ℝ f (l, turn σ z) (1, 0, 0)) / sp (ψ (turn σ z)) := by
      intro l
      have h := htr (l, turn σ z) hw
      simp only [along] at h
      field_simp
      linarith
    simp_rw [e]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_neg, integral_dl hf hw]
    have hp := hper (turn σ z) hw 0
    simp only [zero_add] at hp
    rw [hp, sub_self, neg_zero, zero_div]
  -- the `l`-integral is invariant under rotation
  have hK : ∀ s : ℝ, (∫ l in (0 : ℝ)..2 * π * g, f (l, turn s z)) =
      ∫ l in (0 : ℝ)..2 * π * g, f (l, z) := by
    intro s
    have h1 : ∀ l : ℝ, f (l, turn s z) - f (l, z) = ∫ σ in (0 : ℝ)..s, R f (l, turn σ z) := by
      intro l; rw [integral_R hf hz l 0 s, turn_zero]
    have hRc : Continuous (Function.uncurry (fun l σ : ℝ => R f (l, turn σ z))) :=
      continuous_tube_comp (continuousOn_R hf) continuous_fst continuous_snd hz
    have h2 : (∫ l in (0 : ℝ)..2 * π * g, f (l, turn s z)) -
        ∫ l in (0 : ℝ)..2 * π * g, f (l, z) = 0 := by
      rw [← intervalIntegral.integral_sub ((show Continuous (fun l : ℝ => f (l, turn s z)) from
          continuous_tube_comp hfc continuous_id continuous_const hz).intervalIntegrable _ _)
        ((continuous_line hfc hz).intervalIntegrable _ _)]
      simp_rw [h1]
      rw [integral_swap hRc]
      simp_rw [hR0]
      simp
    linarith
  -- average over the circle and exchange the integrals
  have hfc2 : Continuous (Function.uncurry (fun s l : ℝ => f (l, turn s z))) :=
    continuous_tube_comp hfc continuous_snd continuous_fst hz
  have h3 : ∫ s in (0 : ℝ)..2 * π, ∫ l in (0 : ℝ)..2 * π * g, f (l, turn s z) = 0 := by
    rw [integral_swap hfc2]
    have h4 : ∀ l : ℝ, ∫ s in (0 : ℝ)..2 * π, f (l, turn s z) = 0 := by
      intro l; rw [integral_circle_eq_mean, hc (l, z) hz, mul_zero]
    simp_rw [h4]
    simp
  simp_rw [hK] at h3
  rw [intervalIntegral.integral_const, smul_eq_mul] at h3
  have hne : (2 * π - 0 : ℝ) ≠ 0 := by rw [sub_zero]; positivity
  exact (mul_eq_zero.1 h3).resolve_left hne

/-! ### The homogeneous term -/

public theorem H_smooth (hd : IsBoozerDisk U B p d) : ContDiffOn ℝ ∞ d.H {y | ψ y.2 < d.δ} := by
  have hβ : ContDiffOn ℝ ∞ d.β {y : ℝ × ℝ × ℝ | ψ y.2 < d.δ} := by
    rw [← domain_eq]; exact hd.smooth_radial
  exact hβ.sub (particular_smooth hd)

public theorem H_transported (hd : IsBoozerDisk U B p d) (hF : d.HasRadialForce)
    (hg : d.InGauge) : IsTransported d.δ d.g d.omega d.H := by
  have hβ : ContDiffOn ℝ ∞ d.β {y : ℝ × ℝ × ℝ | ψ y.2 < d.δ} := by
    rw [← domain_eq]; exact hd.smooth_radial
  have hP := particular_smooth hd
  have hper : ∀ z : ℝ × ℝ, ψ z < d.δ → Function.Periodic (fun l => d.H (l, z)) (2 * π * d.g) := by
    intro z hz l
    have hb := hd.periodic z hz l
    simp only [period] at hb
    simp only [H, Pi.sub_apply]
    rw [hb, particular_independent hd z hz (l + 2 * π * d.g),
      particular_independent hd z hz l]
  have htr : ∀ y : ℝ × ℝ × ℝ, ψ y.2 < d.δ → along d.omega d.H y = 0 := by
    intro y hy
    have hyD : y ∈ d.domain := mem_domain.2 hy
    have hPd := differentiableAt_of_tube hP hy
    rw [show d.H = d.β - d.particular from rfl, along_sub (differentiableAt_of_tube hβ hy) hPd]
    have hl : fderiv ℝ d.particular y (1, 0, 0) = 0 := by
      refine fderiv_l_eq_zero hPd (fun l => ?_)
      rw [particular_independent hd y.2 hy l, particular_independent hd y.2 hy y.1]
    have h1 := hF.force y hyD
    have h2 := hF.averaged y hyD
    have h3 := particular_angular hd y hyD
    simp only at h1 h2
    simp only [along] at h1 ⊢
    rw [hl, h1, h3, h2]
    ring
  have hc : ∀ y : ℝ × ℝ × ℝ, ψ y.2 < d.δ → mean d.H y = 0 := by
    intro y hy
    rw [show d.H = d.β - d.particular from rfl, mean_sub hβ.continuousOn hP.continuousOn hy,
      hg.2 y (mem_domain.2 hy), particular_centered hd y (mem_domain.2 hy), sub_zero]
  exact { smooth := H_smooth hd, periodic := hper, transport := htr, centered := hc,
          longitudinal := longitudinal_of_transport (fun _ hh => omega_ne_zero hd hh)
            (H_smooth hd) hper htr hc }

/-- The third conclusion of `RadialTransport`. -/
public theorem split (hd : IsBoozerDisk U B p d) (hF : d.HasRadialForce) (hg : d.InGauge) :
    ∃ c : TransportPairs, d.HasRadialSplit c := by
  have hT := H_transported hd hF hg
  obtain ⟨c, hfam, hexp, halt⟩ :=
    transported_pairs hd.flux_pos hd.g_pos hd.smooth_speed hd.transverse hT
  refine ⟨c,
    { smooth := ?_
      independent := particular_independent hd
      centered := particular_centered hd
      angular := particular_angular hd
      zero_slope := ?_
      homogeneous := hT
      family := hfam
      expansion := hexp
      alternative := halt }⟩
  · rw [domain_eq]; exact particular_smooth hd
  · intro y _ h0
    simp [H, particular, h0]

end DiskRadial
end QS
