module

public import QS.Defs.DiskTransport
import QS.Proofs.DiskRadialBasic
import QS.Proofs.DiskRadialCalc
import QS.Proofs.DiskRadialData
import QS.Proofs.DiskRadialPhysics
import QS.Proofs.DiskRadialWhitney
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! The radial force equations of `RadialTransport`, `BoozerDisk.HasRadialForce`. -/

namespace QS
namespace DiskRadial

open BoozerDisk Real Set
open scoped ContDiff

/-- The radial coefficient of `ι_B dα = dp` on the normalized disk: pull back `curl B × B = ∇p`
through `X`, with `B = W/S` and the covariant pairings `G, uβ - vJ, vβ + uJ`. Proved in
`QS/Proofs/DiskRadialPhysics.lean`. -/
public theorem force_balance {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk}
    (hd : IsBoozerDisk U B p d) : ∀ y ∈ d.domain,
    along d.omega d.β y = slope d.G (ψ y.2) + d.omega (ψ y.2) * slope d.I (ψ y.2) +
      slope d.pPhys (ψ y.2) * d.S y :=
  force_balance_disk hd

/-- The angular integral of `∂_l β` at fixed `l`, from the force equation. -/
theorem integral_dl_circle {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk}
    (hd : IsBoozerDisk U B p d) (hforce : ∀ y ∈ d.domain,
      along d.omega d.β y = BoozerDisk.slope d.G (ψ y.2) +
        d.omega (ψ y.2) * BoozerDisk.slope d.I (ψ y.2) +
        BoozerDisk.slope d.pPhys (ψ y.2) * d.S y)
    {z : ℝ × ℝ} (hz : ψ z < d.δ) (l l' : ℝ) :
    ∫ σ in (0 : ℝ)..2 * π, fderiv ℝ d.β (l', turn σ z) (1, 0, 0) =
      2 * π * (BoozerDisk.slope d.G (ψ z) + d.omega (ψ z) * BoozerDisk.slope d.I (ψ z) +
        BoozerDisk.slope d.pPhys (ψ z) * mean d.S (l, z)) := by
  have hβ : ContDiffOn ℝ ∞ d.β {y : ℝ × ℝ × ℝ | ψ y.2 < d.δ} := by
    rw [← domain_eq]; exact hd.smooth_radial
  set c₀ := BoozerDisk.slope d.G (ψ z) + d.omega (ψ z) * BoozerDisk.slope d.I (ψ z)
  set c₁ := BoozerDisk.slope d.pPhys (ψ z)
  have hpt : ∀ σ : ℝ, fderiv ℝ d.β (l', turn σ z) (1, 0, 0) =
      (c₀ + c₁ * d.S (l', turn σ z)) - d.omega (ψ z) * R d.β (l', turn σ z) := by
    intro σ
    have h := hforce (l', turn σ z) (mem_domain.2 (by rw [ψ_turn]; exact hz))
    simp only [along, ψ_turn] at h
    linarith
  have hSc := continuous_circle (S_smooth hd).continuousOn l' hz
  have hRc := continuous_circle (continuousOn_R hβ) l' hz
  have i1 := (show Continuous (fun σ : ℝ => c₀ + c₁ * d.S (l', turn σ z)) from
    continuous_const.add (continuous_const.mul hSc)).intervalIntegrable (μ := MeasureTheory.volume)
      0 (2 * π)
  have i2 := (show Continuous (fun σ : ℝ => d.omega (ψ z) * R d.β (l', turn σ z)) from
    continuous_const.mul hRc).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * π)
  have i3 := (show Continuous (fun σ : ℝ => c₁ * d.S (l', turn σ z)) from
    continuous_const.mul hSc).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * π)
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_add intervalIntegrable_const i3,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_R_full hβ hz l', integral_circle_eq_mean,
    meanS_l hd hz l' l, smul_eq_mul]
  ring

/-- Average the force equation over both angles: the left side integrates to zero by
periodicity in `l` and in the disk angle, and `S` does not depend on `l`. -/
public theorem averaged_of_force {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk}
    (hd : IsBoozerDisk U B p d) (hforce : ∀ y ∈ d.domain,
      along d.omega d.β y = slope d.G (ψ y.2) + d.omega (ψ y.2) * slope d.I (ψ y.2) +
        slope d.pPhys (ψ y.2) * d.S y) :
    ∀ y ∈ d.domain, slope d.G (ψ y.2) + d.omega (ψ y.2) * slope d.I (ψ y.2) =
      -slope d.pPhys (ψ y.2) * mean d.S y := by
  rintro ⟨l, z⟩ hy
  have hz : ψ z < d.δ := mem_domain.1 hy
  have hβ : ContDiffOn ℝ ∞ d.β {y : ℝ × ℝ × ℝ | ψ y.2 < d.δ} := by
    rw [← domain_eq]; exact hd.smooth_radial
  have hcont : Continuous (Function.uncurry
      (fun l' σ : ℝ => fderiv ℝ d.β (l', turn σ z) (1, 0, 0))) :=
    continuous_tube_comp (continuousOn_dl hβ) continuous_fst continuous_snd hz
  have hsw := integral_swap hcont 0 d.period 0 (2 * π)
  have hL : ∀ σ : ℝ, ∫ l' in (0 : ℝ)..d.period, fderiv ℝ d.β (l', turn σ z) (1, 0, 0) = 0 := by
    intro σ
    have hw : ψ (turn σ z) < d.δ := by rw [ψ_turn]; exact hz
    rw [integral_dl hβ hw]
    have hp := hd.periodic (turn σ z) hw 0
    simp only [zero_add] at hp
    rw [hp, sub_self]
  simp_rw [integral_dl_circle hd hforce hz l, hL] at hsw
  rw [intervalIntegral.integral_const, intervalIntegral.integral_zero, smul_eq_mul] at hsw
  have hper : d.period - 0 ≠ 0 := by
    rw [sub_zero, period]; have := hd.g_pos; positivity
  have h1 := (mul_eq_zero.1 hsw).resolve_left hper
  have h2 := (mul_eq_zero.1 h1).resolve_left (by positivity)
  show BoozerDisk.slope d.G (ψ z) + d.omega (ψ z) * BoozerDisk.slope d.I (ψ z) =
    -BoozerDisk.slope d.pPhys (ψ z) * mean d.S (l, z)
  linarith

/-- The angular mean of `β` does not depend on `l`: its `l`-derivative is the angular
mean of the force equation minus the mean of `ω Rβ`, zero by `averaged_of_force`. -/
public theorem mean_l_indep {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk}
    (hd : IsBoozerDisk U B p d) (hforce : ∀ y ∈ d.domain,
      along d.omega d.β y = slope d.G (ψ y.2) + d.omega (ψ y.2) * slope d.I (ψ y.2) +
        slope d.pPhys (ψ y.2) * d.S y)
    (hav : ∀ y ∈ d.domain, slope d.G (ψ y.2) + d.omega (ψ y.2) * slope d.I (ψ y.2) =
      -slope d.pPhys (ψ y.2) * mean d.S y) :
    ∀ y ∈ d.domain, mean d.β y = mean d.β (0, y.2) := by
  rintro ⟨l, z⟩ hy
  have hz : ψ z < d.δ := mem_domain.1 hy
  have hβ : ContDiffOn ℝ ∞ d.β {y : ℝ × ℝ × ℝ | ψ y.2 < d.δ} := by
    rw [← domain_eq]; exact hd.smooth_radial
  have hzero : BoozerDisk.slope d.G (ψ z) + d.omega (ψ z) * BoozerDisk.slope d.I (ψ z) +
      BoozerDisk.slope d.pPhys (ψ z) * mean d.S (l, z) = 0 := by
    have h := hav (l, z) hy
    simp only at h
    linarith
  have hcont : Continuous (Function.uncurry
      (fun σ l' : ℝ => fderiv ℝ d.β (l', turn σ z) (1, 0, 0))) :=
    continuous_tube_comp (continuousOn_dl hβ) continuous_snd continuous_fst hz
  have h1 : ∀ σ : ℝ, d.β (l, turn σ z) - d.β (0, turn σ z) =
      ∫ l' in (0 : ℝ)..l, fderiv ℝ d.β (l', turn σ z) (1, 0, 0) := by
    intro σ
    rw [integral_dl hβ (by rw [ψ_turn]; exact hz)]
  have e : mean d.β (l, z) - mean d.β (0, z) = 0 := by
    simp only [mean]
    rw [← sub_div, ← intervalIntegral.integral_sub
      ((continuous_circle hβ.continuousOn l hz).intervalIntegrable _ _)
      ((continuous_circle hβ.continuousOn 0 hz).intervalIntegrable _ _)]
    simp_rw [h1]
    rw [integral_swap hcont]
    simp_rw [integral_dl_circle hd hforce hz l, hzero]
    simp
  show mean d.β (l, z) = mean d.β (0, z)
  linarith

/-- Whitney's even-function theorem (`QS/Proofs/DiskRadialWhitney.lean`). A smooth rotation-invariant function on the
disk `ψ < δ` is a one-sided smooth function of `ψ` on `[0, δ)`. -/
public theorem radial_profile {δ : ℝ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f {z | ψ z < δ})
    (hinv : ∀ z, ψ z < δ → ∀ t, f (turn t z) = f z) :
    ∃ F : ℝ → ℝ, ContDiffOn ℝ ∞ F (Ico 0 δ) ∧ ∀ z, ψ z < δ → f z = F (ψ z) :=
  radial_profile_proof hf hinv

public theorem combined_of_averaged {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk}
    (hd : IsBoozerDisk U B p d)
    (hav : ∀ y ∈ d.domain, slope d.G (ψ y.2) + d.omega (ψ y.2) * slope d.I (ψ y.2) =
      -slope d.pPhys (ψ y.2) * mean d.S y) :
    ∀ y ∈ d.domain, slope (d.G + d.omega * d.I) (ψ y.2) =
      -slope d.pPhys (ψ y.2) * mean d.S y + slope d.omega (ψ y.2) * d.I (ψ y.2) := by
  intro y hy
  have hh : ψ y.2 ∈ Ico 0 d.δ := ⟨ψ_nonneg _, mem_domain.1 hy⟩
  have hG := differentiableWithinAt_Ici hd.smooth_G hh
  have hω := differentiableWithinAt_Ici hd.smooth_speed hh
  have hI := differentiableWithinAt_Ici hd.smooth_I hh
  have e : BoozerDisk.slope (d.G + d.omega * d.I) (ψ y.2) = BoozerDisk.slope d.G (ψ y.2) +
      (BoozerDisk.slope d.omega (ψ y.2) * d.I (ψ y.2) + d.omega (ψ y.2) * BoozerDisk.slope d.I (ψ y.2)) := by
    simp only [BoozerDisk.slope]
    rw [derivWithin_add hG (hω.mul hI), derivWithin_mul hω hI]
  rw [e]
  linarith [hav y hy]

public theorem mean_profile_of {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk}
    (hd : IsBoozerDisk U B p d) (hl : ∀ y ∈ d.domain, mean d.β y = mean d.β (0, y.2)) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f d.fluxes ∧ ∀ y ∈ d.domain, mean d.β y = f (ψ y.2) := by
  have hβ : ContDiffOn ℝ ∞ d.β {y : ℝ × ℝ × ℝ | ψ y.2 < d.δ} := by
    rw [← domain_eq]; exact hd.smooth_radial
  have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => mean d.β (0, z)) {z | ψ z < d.δ} := by
    have h1 := contDiffOn_rotIntegral hβ (k := fun _ => 1) contDiff_const 0 (2 * π)
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => ((0 : ℝ), z)) {z | ψ z < d.δ} :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    have h3 := (h1.comp h2 (fun z hz => hz)).div_const (2 * π)
    refine h3.congr (fun z _ => ?_)
    simp [mean]
  obtain ⟨F, hF, hFeq⟩ := radial_profile hsm (fun z _ t => mean_turn d.β 0 t z)
  exact ⟨F, hF, fun y hy => by rw [hl y hy]; exact hFeq y.2 (mem_domain.1 hy)⟩

/-- The first conclusion of `RadialTransport`. -/
public theorem hasRadialForce {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk}
    (hd : IsBoozerDisk U B p d) : d.HasRadialForce := by
  have hf := force_balance hd
  have hav := averaged_of_force hd hf
  exact { force := hf, averaged := hav, combined := combined_of_averaged hd hav,
          mean_profile := mean_profile_of hd (mean_l_indep hd hf hav) }

end DiskRadial
end QS
