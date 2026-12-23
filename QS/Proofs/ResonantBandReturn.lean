module

public import QS.Proofs.ResonantBandScalars
public import QS.Proofs.ResonantBandFrenet
import QS.Proofs.ResonantBandOrbit
import QS.Proofs.ResonantBandRates
import QS.Proofs.ResonantBandPairing
import QS.Proofs.AngularDefectFlow
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The zero integral `∮ y/w dl = 0` in `ResonantAzimuthal`.

Along the closed field line `γ(u) = Φ(μu)x₀` transport `Z(u) = DΦ_{μu}(x₀) κ(x₀)` by the action
(variational equation `Z' = μ DK(Z)`). On the band `K = c|B|⁻¹ T`, so `μ DK(Z) = DT(Z) + (…) T`
along `γ`. Then `α = ⟨Z, κ⟩` is constant, `α = k(x₀)² ≠ 0`, and `ζ = ⟨Z, T × κ⟩` satisfies
`ζ' = (λ - 2τ)α + 2xζ` (`ResonantBandRates`), so `(ζ/k²)' = -2α y/k²`. At `u = P` the action time
is `±2π`, where the action and its spatial derivative are the identity: `Z(P) = Z(0)` and
`γ(P) = γ(0)`, so `ζ/k²` returns to its value `0` and `∫₀^P y/k² = 0`. This is the return of the
action in the normal direction, which a single leaf would not provide. -/

public section

namespace QS.ResonantBand

open Filter Topology InnerProductSpace
open scoped ContDiff

noncomputable section

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}

/-- On the closed field line `γ(u) = Φ(μu)x₀`, `μ = |B(x₀)|/c`, of period
`P = 2π/|μ|`, the integral of `y/w = (τ - λ/2)/k²` over a period vanishes. -/
theorem zero_integral (hband : IsRegularBand V B p s I)
    (hleaves : HasAngularLeaves V B s I) (hact : IsRegularAngularAction V B s I Φ K Ψ A a)
    {D : Set ℝ} (hD : IsBandInterval I D) (hzero : ∀ t ∈ D, a t = 0)
    {c : ℝ} (hc : c ≠ 0) (hAc : ∀ t ∈ D, A t = c) {x0 : E3} (hx0 : x0 ∈ V) (hx0D : s x0 ∈ D) :
    ∫ u in (0 : ℝ)..(2 * Real.pi / |‖B x0‖ / c|),
      driftY (unitField B) (logStrength B) (Φ (‖B x0‖ / c * u) x0) /
        curvSq (logStrength B) (Φ (‖B x0‖ / c * u) x0) = 0 := by
  have heq := hband.equilibrium
  have hV := heq.isOpen
  have h := frenetHyp_band hband hleaves hact hD hzero
  have hm0 : ‖B x0‖ ≠ 0 := norm_ne_zero_iff.mpr (heq.nonzero x0 hx0)
  have hμ0 : ‖B x0‖ / c ≠ 0 := div_ne_zero hm0 hc
  set μ := ‖B x0‖ / c with hμ
  have hP0 : 0 < 2 * Real.pi / |μ| := div_pos Real.two_pi_pos (abs_pos.mpr hμ0)
  set P := 2 * Real.pi / |μ| with hP
  set T := unitField B with hT
  set f := logStrength B with hf
  set κ := gradient f with hκ
  set γ : ℝ → E3 := fun u => Φ (μ * u) x0 with hγ
  have hγW : ∀ u, γ u ∈ {z | z ∈ V ∧ s z ∈ D} := fun u => orbit_mem hact hx0 hx0D _
  have hγd : ∀ u, HasDerivAt γ (T (γ u)) u := orbit_hasDerivAt hband hact hzero hc hAc hx0 hx0D
  have hγs : ContDiff ℝ ∞ γ := orbit_contDiff hband hact hx0 μ
  have hγ0 : γ 0 = x0 := orbit_zero hact hx0 μ
  have hγP : γ P = x0 := by
    have h1 := orbit_periodic hact hx0 hμ0 0
    simp only [zero_add] at h1
    exact h1.trans hγ0
  -- the transported normal vector
  set w0 := κ x0 with hw0
  set Z : ℝ → E3 := fun u => fderiv ℝ (Φ (μ * u)) x0 w0 with hZdef
  have hZ : ∀ u, HasDerivAt Z (μ • fderiv ℝ K (γ u) (Z u)) u := by
    intro u
    have h1 := hact.action.hasDerivAt_fderiv_apply hV hx0 w0 (μ * u)
    have h2 := h1.scomp u ((hasDerivAt_id' u).const_mul μ)
    rw [mul_one] at h2
    exact h2
  have hZ0 : Z 0 = w0 := by
    show fderiv ℝ (Φ (μ * 0)) x0 w0 = w0
    rw [mul_zero]
    exact hact.action.fderiv_zero hV hx0 w0
  have hZP : Z P = w0 :=
    IsFreeCircleAction.fderiv_eq_self hV
      (fun y hy => (hact.action.free y hy _).mpr (sameAngle_period hμ0)) hx0 w0
  -- `K = c |B|⁻¹ T` on the band, so `μ DK` acts as `DT` across `T`
  have hDK : ∀ z ∈ {z | z ∈ V ∧ s z ∈ D}, ∀ v, ∃ r : ℝ,
      fderiv ℝ K z v = (c * ‖B z‖⁻¹) • fderiv ℝ T z v + r • T z := by
    intro z hz v
    have hn := (hasFDerivAt_inv_norm heq hz.1).const_mul c
    have hprod := hn.smul (h.hasFDerivAt_T' hz)
    have hev : K =ᶠ[𝓝 z] (fun y => c * ‖B y‖⁻¹) • T := by
      filter_upwards [h.isOpen.mem_nhds hz] with y hy
      have hy0 : ‖B y‖ ≠ 0 := norm_ne_zero_iff.mpr (heq.nonzero y hy.1)
      show K y = (c * ‖B y‖⁻¹) • T y
      rw [generator_eq hband hact hzero hAc hy.1 hy.2, strengthSq_apply, hT,
        unitField_apply, smul_smul]
      congr 1
      field_simp
    rw [(hprod.congr_of_eventuallyEq hev).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply]
    exact ⟨_, rfl⟩
  have hDKe : ∀ u v e, inner ℝ (T (γ u)) e = 0 →
      inner ℝ (μ • fderiv ℝ K (γ u) v) e = inner ℝ (fderiv ℝ T (γ u) v) e := by
    intro u v e he
    obtain ⟨r, hr⟩ := hDK (γ u) (hγW u) v
    rw [inner_smul_left, hr, inner_add_left, inner_smul_left, inner_smul_left, he,
      norm_field_orbit hact hx0]
    simp only [RCLike.conj_to_real]
    rw [hμ]
    field_simp
    ring
  -- derivatives along the orbit
  have hκγ : ∀ u, HasDerivAt (fun u => κ (γ u)) (fderiv ℝ κ (γ u) (T (γ u))) u := fun u =>
    (h.hasFDerivAt_κ' (hγW u)).comp_hasDerivAt u (hγd u)
  have hTγ : ∀ u, HasDerivAt (fun u => T (γ u)) (κ (γ u)) u := fun u => by
    have h1 := (h.hasFDerivAt_T' (hγW u)).comp_hasDerivAt u (hγd u)
    rw [h.along _ (hγW u)] at h1
    exact h1
  -- `α = ⟨Z, κ⟩` is constant
  have hαd : ∀ u, HasDerivAt (fun u => inner ℝ (Z u) (κ (γ u))) 0 u := by
    intro u
    have h1 := (hZ u).inner ℝ (hκγ u)
    convert h1 using 1
    rw [hDKe u _ _ (h.orth _ (hγW u)), add_comm]
    exact (h.inner_fderiv_T_κ_add (hγW u) (Z u)).symm
  have hα : ∀ u, inner ℝ (Z u) (κ (γ u)) = ‖κ x0‖ ^ 2 := fun u => by
    have h1 := is_const_of_deriv_eq_zero (fun v => (hαd v).differentiableAt)
      (fun v => (hαd v).deriv) u 0
    rw [h1, hZ0, hγ0, hw0, real_inner_self_eq_norm_sq]
  -- `ζ = ⟨Z, T × κ⟩`
  have hcγ : ∀ u, HasDerivAt (fun u => cross (T (γ u)) (κ (γ u)))
      (cross (T (γ u)) (fderiv ℝ κ (γ u) (T (γ u))) + cross (κ (γ u)) (κ (γ u))) u := fun u =>
    hasDerivAt_cross (hTγ u) (hκγ u)
  have hζd : ∀ u, HasDerivAt (fun u => inner ℝ (Z u) (cross (T (γ u)) (κ (γ u))))
      ((frenetTwist T (γ u) - 2 * frenetTorsion T f (γ u)) * ‖κ x0‖ ^ 2 +
        2 * frenetRate T f (γ u) * inner ℝ (Z u) (cross (T (γ u)) (κ (γ u)))) u := by
    intro u
    have h1 := (hZ u).inner ℝ (hcγ u)
    have hTc : inner ℝ (T (γ u)) (cross (T (γ u)) (κ (γ u))) = 0 := by
      rw [real_inner_comm]; exact inner_cross_self_left _ _
    have e1 := hDKe u (Z u) _ hTc
    have e2 := h.inner_fderiv_T_cross_add (hγW u) (Z u)
    rw [← hκ] at e2
    convert h1 using 1
    rw [cross_self_eq_zero, add_zero, e1, ← hα u]
    linarith
  -- `w = k²`
  have hwd : ∀ u, HasDerivAt (fun u => curvSq f (γ u))
      (2 * curvSq f (γ u) * frenetRate T f (γ u)) u := by
    intro u
    have h2 := (hκγ u).norm_sq
    have e : (fun u => curvSq f (γ u)) = fun u => ‖κ (γ u)‖ ^ 2 :=
      funext fun u => curvSq_apply f (γ u)
    rw [e]
    convert h2 using 1
    rw [curvSq_apply, frenetRate_apply, ← hκ]
    have hk1 := h.normκ_ne_zero (hγW u)
    rw [← hκ] at hk1
    field_simp
  have hw0' : ∀ u, curvSq f (γ u) ≠ 0 := fun u => by
    rw [curvSq_apply]; exact pow_ne_zero 2 (h.normκ_ne_zero (hγW u))
  -- `(ζ/w)' = -2α y/w`
  have hq : ∀ u ∈ Set.uIcc (0 : ℝ) P, HasDerivAt
      (fun u => inner ℝ (Z u) (cross (T (γ u)) (κ (γ u))) / curvSq f (γ u))
      ((-2 * ‖κ x0‖ ^ 2) * (driftY T f (γ u) / curvSq f (γ u))) u := by
    intro u _
    have h1 := (hζd u).div (hwd u) (hw0' u)
    convert h1 using 1
    rw [driftY_apply]
    field_simp
    ring
  have hyc : Continuous fun u => driftY T f (γ u) / curvSq f (γ u) :=
    (h.contDiffOn_driftY.comp_contDiff hγs hγW).continuous.div
      (h.contDiffOn_curvSq.comp_contDiff hγs hγW).continuous hw0'
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hq
    ((continuous_const.mul hyc).intervalIntegrable 0 P)
  have hq0 : inner ℝ (Z 0) (cross (T (γ 0)) (κ (γ 0))) = 0 := by
    rw [hZ0, hγ0, hw0, real_inner_comm]; exact inner_cross_self_right _ _
  have hqP : inner ℝ (Z P) (cross (T (γ P)) (κ (γ P))) = 0 := by
    rw [hZP, hγP, hw0, real_inner_comm]; exact inner_cross_self_right _ _
  simp only [hq0, hqP, zero_div, sub_zero, intervalIntegral.integral_const_mul] at h1
  have hk0 : -2 * ‖κ x0‖ ^ 2 ≠ 0 := by
    have := pow_ne_zero 2 (h.normκ_ne_zero (hγW 0))
    rw [hγ0] at this
    intro h2
    apply this
    linarith
  exact (mul_eq_zero.mp h1).resolve_left hk0

end

end QS.ResonantBand
