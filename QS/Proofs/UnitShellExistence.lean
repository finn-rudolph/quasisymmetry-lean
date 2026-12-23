module

public import QS.Proofs.UnitShell
public import QS.Lib.CauchyKovalevskayaCurve
public import QS.Proofs.UnitShellFlow
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import QS.Proofs.UnitShellMeridianLocal

/-! Existence of a valid `UnitShell`.

Construct a closed meridian and profiles, then solve the Grad–Shafranov Cauchy problem along the
meridian using `QS.CauchyKovalevskaya` and `QS.CK.normalCoordinates`. Analytic continuation
extends unit strength from an integrable arc solution. The normal flow of the solution provides
flux coordinates (`QS.UnitShell.Flow.normalFlow` in `UnitShellFlow.lean`). -/

@[expose] public section

namespace QS.UnitShell.Existence

open Filter Topology QS.CK
open scoped ContDiff

noncomputable section

/-! ### The Grad–Shafranov Cauchy problem and the unit-strength condition -/

private theorem solve {L : ℝ} {γ ν : ℝ → ℝ × ℝ} {H : PlaneArgs → ℝ} {h : ℝ → ℝ}
    (radius : ∀ s, 0 < (γ s).1) {S : Set ℝ} (hS : IsOpen S) (zero : 0 ∈ S)
    (D : CurveData L γ ν H (fun _ => 0) h) :
    ∃ U ψ, CurveSolution γ ν H (fun _ => 0) h U ψ ∧ (∀ y ∈ U, 0 < y.1 ∧ ψ y ∈ S) ∧
      ∀ s φ, CurveSolutionAt γ ν H (fun _ => 0) h s φ → ψ =ᶠ[𝓝 (γ s)] φ := by
  obtain ⟨data, descend, pull, localMap⟩ := normalCoordinates D
  obtain ⟨δ, u, sol, per, unique, _⟩ := CauchyKovalevskaya data
  obtain ⟨ε, he, _, ψ, c, eq⟩ := descend δ u sol per
  have ho := c.analytic.continuousOn.isOpen_inter_preimage c.isOpen hS
  refine ⟨((tube γ ν '' CK.strip ε) ∩ ψ ⁻¹' S) ∩ {y | 0 < y.1}, ψ, ?_,
    fun _ hy => ⟨hy.2, hy.1.2⟩, ?_⟩
  · refine ⟨ho.inter (isOpen_lt continuous_const continuous_fst), ?_,
      fun y hy => c.analytic y hy.1.1, fun y hy => c.equation y hy.1.1, c.value, c.normal⟩
    rintro _ ⟨s, rfl⟩
    exact ⟨⟨c.contains ⟨s, rfl⟩, show ψ (γ s) ∈ S by rw [c.value]; exact zero⟩, radius s⟩
  · intro s φ hφ
    have nh : CK.strip ε ∈ 𝓝 ((0, s) : ℝ × ℝ) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨neg_lt_zero.mpr he.1, he.1⟩, trivial⟩
    rw [← localMap s]
    exact (eq.eventuallyEq_of_mem nh).trans (unique s _ (pull s φ hφ))

private theorem quotient (b : PlaneArgs) (r : b.1.1 ≠ 0) :
    AnalyticAt ℝ (fun a : PlaneArgs => a.2.2.1 / a.1.1) b :=
  (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).fun_div
    (analyticAt_fst.comp analyticAt_fst) r

/-- The Grad–Shafranov right side at unit strength: `Δψ = ψ_ρ/ρ - ρ² P(ψ) - a'(ψ)/2`,
`P = p'`, `a = A²`. -/
def shellRHS (P a : ℝ → ℝ) : PlaneArgs → ℝ := fun b =>
  b.2.2.1 / b.1.1 - b.1.1 ^ 2 * P b.2.1 - deriv a b.2.1 / 2

/-- The normal derivative `√(ρ² - a(0))` on the meridian. -/
def shellNormal (γ : ℝ → ℝ × ℝ) (a : ℝ → ℝ) : ℝ → ℝ := fun s => Real.sqrt ((γ s).1 ^ 2 - a 0)

/-- Analytic solution and local uniqueness for the Grad–Shafranov equation with zero flux and the
unit-strength normal derivative along a closed meridian. -/
theorem unitStrength {L : ℝ} {γ ν : ℝ → ℝ × ℝ} (C : NormalCurve L γ ν)
    (P a : ℝ → ℝ) (hp : AnalyticAt ℝ P 0) (ha : AnalyticAt ℝ a 0)
    (r : ∀ s, 0 < (γ s).1) (gap : ∀ s, a 0 < (γ s).1 ^ 2) :
    ∃ U ψ, CurveSolution γ ν (shellRHS P a) (fun _ => 0) (shellNormal γ a) U ψ ∧
      (∀ y ∈ U, 0 < y.1 ∧ AnalyticAt ℝ P (ψ y) ∧ AnalyticAt ℝ a (ψ y)) ∧
      ∀ s φ, CurveSolutionAt γ ν (shellRHS P a) (fun _ => 0) (shellNormal γ a) s φ →
        ψ =ᶠ[𝓝 (γ s)] φ := by
  have op : IsOpen ({x | AnalyticAt ℝ P x} ∩ {x | AnalyticAt ℝ a x}) :=
    (isOpen_analyticAt ℝ P).inter (isOpen_analyticAt ℝ a)
  apply solve r op ⟨hp, ha⟩
  refine ⟨C, fun _ => rfl, fun s => by simp only [shellNormal]; rw [C.periodic s],
    fun _ => analyticAt_const, ?_, ?_⟩
  · intro s
    have h : AnalyticAt ℝ (fun x => (γ x).1 ^ 2 - a 0) s :=
      ((analyticAt_fst.comp (C.analytic s)).fun_pow 2).fun_sub analyticAt_const
    exact (h.contDiffAt.sqrt (sub_pos.mpr (gap s)).ne').analyticAt
  · intro s
    have rhs (b : PlaneArgs) (hr : b.1.1 ≠ 0) (hz : b.2.1 = 0) :
        AnalyticAt ℝ (fun b : PlaneArgs =>
          b.2.2.1 / b.1.1 - b.1.1 ^ 2 * P b.2.1 - deriv a b.2.1 / 2) b := by
      have R : AnalyticAt ℝ (fun x : PlaneArgs => x.1.1) b := analyticAt_fst.comp analyticAt_fst
      have z : AnalyticAt ℝ (fun x : PlaneArgs => x.2.1) b := analyticAt_fst.comp analyticAt_snd
      exact ((quotient b hr).fun_sub ((R.fun_pow 2).fun_mul (hp.comp_of_eq z hz))).fun_sub
        (ha.deriv.comp_of_eq z hz).div_const
    exact rhs _ (r s).ne' rfl

/-! ### The remaining analytic and geometric inputs -/

/-- **Closed meridian, profiles and integrable arc solution.** For `e = 1/2` and `m = 1` choose a
closing parameter `v ∈ (0, 1)`. The normalized profiles `P = p'` and `a = A²` are analytic at
flux zero. The meridian `γ` is analytic, embedded and parametrized by arclength in `ρ > 0`,
with `a(0) < ρ²`. Near a moving arc the solution `φ` vanishes on `γ`, solves the
Grad–Shafranov equation `Δφ = φ_ρ/ρ - ρ² P(φ) - a'(φ)/2` and has unit strength
`φ_ρ² + φ_z² + a(φ) = ρ²`. -/
theorem meridianArc : ∃ (L : ℝ) (γ : ℝ → ℝ × ℝ) (P a : ℝ → ℝ), 0 < L ∧ Function.Periodic γ L ∧
    (∀ s, AnalyticAt ℝ γ s) ∧ (∀ s r, γ s = γ r → ∃ k : ℤ, s - r = (k : ℝ) * L) ∧
    (∀ s, lengthSq (deriv γ s) = 1) ∧ AnalyticAt ℝ P 0 ∧ AnalyticAt ℝ a 0 ∧ 0 < a 0 ∧
    (∀ s, 0 < (γ s).1) ∧ (∀ s, a 0 < (γ s).1 ^ 2) ∧
    ∃ (s₀ : ℝ) (φ : ℝ × ℝ → ℝ), AnalyticAt ℝ φ (γ s₀) ∧
      (∀ᶠ y in 𝓝 (γ s₀), d₁ (d₁ φ) y + d₂ (d₂ φ) y = shellRHS P a (y, φ y, (d₁ φ y, d₂ φ y))) ∧
      (∀ᶠ r in 𝓝 s₀, φ (γ r) = 0) ∧
      ∀ᶠ y in 𝓝 (γ s₀), d₁ φ y ^ 2 + d₂ φ y ^ 2 + a (φ y) = y.1 ^ 2 := by
  -- See the meridian and local solution (`UnitShellMeridianCurve.lean`,
  -- `UnitShellMeridianLocal.lean`).
  obtain ⟨v, hv, hc⟩ := Meridian.exists_closing
  obtain ⟨L, γ, T, hL, hper, han, hemb, hspeed, hTc, hγT, hTs⟩ := Meridian.arclength hv hc
  obtain ⟨P, a, φ, hP, ha, ha0, hφ, hGS, hzero, hunit⟩ := Meridian.localSolution hv
  obtain ⟨s₀, hs₀⟩ := hTs (Real.pi / 2)
  have hγ₀ : γ s₀ = Meridian.curve v (Real.pi / 2) := by rw [hγT, hs₀]
  refine ⟨L, γ, P, a, hL, hper, han, hemb, hspeed, hP, ha, by rw [ha0]; exact Meridian.a0_pos hv,
    fun s => ?_, fun s => ?_, s₀, φ, by rw [hγ₀]; exact hφ, by rw [hγ₀]; exact hGS, ?_,
    by rw [hγ₀]; exact hunit⟩
  · rw [hγT]; exact Meridian.rad_pos _
  · rw [hγT, ha0]; exact Meridian.a0_lt hv _
  · have ht : Tendsto T (𝓝 s₀) (𝓝 (Real.pi / 2)) := hs₀ ▸ hTc.tendsto s₀
    filter_upwards [ht hzero] with r hr
    rw [hγT]; exact hr

/-- **The meridian as a Cauchy problem**: the unit normal of the arclength meridian, oriented
along the gradient of the arc solution, and the normal derivative `√(ρ² - a(0))` that unit
strength forces on the curve. -/
theorem meridian : ∃ (L : ℝ) (γ ν : ℝ → ℝ × ℝ) (P a : ℝ → ℝ), NormalCurve L γ ν ∧
    AnalyticAt ℝ P 0 ∧ AnalyticAt ℝ a 0 ∧ 0 < a 0 ∧ (∀ s, 0 < (γ s).1) ∧
    (∀ s, a 0 < (γ s).1 ^ 2) ∧ (∀ s, lengthSq (deriv γ s) = 1) ∧
    ∃ (s₀ : ℝ) (φ : ℝ × ℝ → ℝ),
      CurveSolutionAt γ ν (shellRHS P a) (fun _ => 0) (shellNormal γ a) s₀ φ ∧
      ∀ᶠ y in 𝓝 (γ s₀), d₁ φ y ^ 2 + d₂ φ y ^ 2 + a (φ y) = y.1 ^ 2 := by
  obtain ⟨L, γ, P, a, hL, hper, hγ, hemb, hspeed, hP, ha, ha0, hr, gap, s₀, φ, hφa, hφeq, hφ0,
    hunit⟩ := meridianArc
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun s => (hγ s).continuousAt
  set N : ℝ → ℝ := fun r => fderiv ℝ φ (γ r) (-(deriv γ r).2, (deriv γ r).1) with hN
  have hev_an : ∀ᶠ r in 𝓝 s₀, AnalyticAt ℝ φ (γ r) :=
    (hγc.tendsto s₀).eventually hφa.eventually_analyticAt
  have hev_unit : ∀ᶠ r in 𝓝 s₀,
      d₁ φ (γ r) ^ 2 + d₂ φ (γ r) ^ 2 + a (φ (γ r)) = (γ r).1 ^ 2 :=
    (hγc.tendsto s₀).eventually hunit
  have hNsq : ∀ᶠ r in 𝓝 s₀, N r ^ 2 = (γ r).1 ^ 2 - a 0 := by
    filter_upwards [hev_an, hev_unit, hφ0.eventually_nhds, hφ0] with r han hu h0 h00
    have hd : HasDerivAt (fun r' => φ (γ r')) (fderiv ℝ φ (γ r) (deriv γ r)) r :=
      han.differentiableAt.hasFDerivAt.comp_hasDerivAt r (hγ r).differentiableAt.hasDerivAt
    have hd0 : HasDerivAt (fun r' => φ (γ r')) 0 r :=
      (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [h0] with r' h
        exact h)
    have ht := hd.unique hd0
    rw [h00] at hu
    have hs := hspeed r
    simp only [lengthSq] at hs
    simp only [d₁, d₂] at hu
    rw [Tube.lin_expand] at ht
    simp only [hN]
    rw [Tube.lin_expand]
    linear_combination (fderiv ℝ φ (γ r) (1, 0) ^ 2 + fderiv ℝ φ (γ r) (0, 1) ^ 2) * hs + hu -
      ((deriv γ r).1 * fderiv ℝ φ (γ r) (1, 0) + (deriv γ r).2 * fderiv ℝ φ (γ r) (0, 1)) * ht
  have hNc : ContinuousAt N s₀ := by
    have hD : ContinuousAt (fun r => fderiv ℝ φ (γ r)) s₀ :=
      hφa.fderiv.continuousAt.comp (f := γ) (hγ s₀).continuousAt
    have hd : ContinuousAt (deriv γ) s₀ := (hγ s₀).deriv.continuousAt
    exact hD.clm_apply ((continuous_snd.continuousAt.comp hd).neg.prodMk
      (continuous_fst.continuousAt.comp hd))
  have hN0 : N s₀ ≠ 0 := by
    intro h
    have e := hNsq.self_of_nhds
    rw [h] at e
    have := gap s₀
    nlinarith
  set σ : ℝ := if 0 < N s₀ then 1 else -1 with hσdef
  have hσ : σ ^ 2 = 1 := by simp only [hσdef]; split_ifs <;> norm_num
  have hσabs : |σ| = 1 := by simp only [hσdef]; split_ifs <;> norm_num
  have hσN : 0 < σ * N s₀ := by
    simp only [hσdef]
    split_ifs with h
    · linarith
    · have : N s₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hN0
      linarith
  have hpos : ∀ᶠ r in 𝓝 s₀, 0 < σ * N r :=
    (continuousAt_const.mul hNc) (Ioi_mem_nhds hσN)
  set ν : ℝ → ℝ × ℝ := fun s => (-(σ * (deriv γ s).2), σ * (deriv γ s).1) with hνdef
  have C : NormalCurve L γ ν :=
    { period_pos := hL
      periodic := hper
      analytic := hγ
      regular := fun s => by rw [hspeed s]; exact one_pos
      embedded := hemb
      normal_periodic := fun s => by
        simp only [hνdef]
        rw [Flow.deriv_periodic hper s]
      normal_analytic := fun s => by
        have hd := (hγ s).deriv
        have h1 : AnalyticAt ℝ (fun s => (deriv γ s).1) s :=
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp hd
        have h2 : AnalyticAt ℝ (fun s => (deriv γ s).2) s :=
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp hd
        exact ((analyticAt_const.mul h2).neg).prod (analyticAt_const.mul h1)
      unit := fun s => by
        have hs := hspeed s
        simp only [lengthSq] at hs ⊢
        linear_combination σ ^ 2 * hs + hσ
      orthogonal := fun s => by ring }
  refine ⟨L, γ, ν, P, a, C, hP, ha, ha0, hr, gap, hspeed, s₀, φ, ⟨hφa, hφeq, ?_⟩, hunit⟩
  filter_upwards [hNsq, hpos, hφ0] with r hsq hp h0
  refine ⟨h0, ?_⟩
  have e : fderiv ℝ φ (γ r) (ν r) = σ * N r := by
    have e1 := Tube.lin_expand (fderiv ℝ φ (γ r)) (ν r)
    have e2 := Tube.lin_expand (fderiv ℝ φ (γ r)) (-(deriv γ r).2, (deriv γ r).1)
    simp only [hN]
    rw [e1, e2]
    simp only [hνdef]
    ring
  rw [e]
  show σ * N r = Real.sqrt ((γ r).1 ^ 2 - a 0)
  rw [← hsq, Real.sqrt_sq_eq_abs, show |N r| = |σ * N r| by rw [abs_mul, hσabs, one_mul],
    abs_of_pos hp]

/-- Unit strength holds near one point of the curve, hence on the component of the curve by the
identity theorem. -/
theorem unit_extend {γ : ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {ψ : ℝ × ℝ → ℝ} {a : ℝ → ℝ}
    (hU : IsOpen U) (hγ : Set.range γ ⊆ U) (hc : Continuous γ) (hψ : AnalyticOnNhd ℝ ψ U)
    (ha : ∀ y ∈ U, AnalyticAt ℝ a (ψ y)) (s₀ : ℝ)
    (h : ∀ᶠ y in 𝓝 (γ s₀), d₁ ψ y ^ 2 + d₂ ψ y ^ 2 + a (ψ y) = y.1 ^ 2) :
    ∃ U' ⊆ U, IsOpen U' ∧ Set.range γ ⊆ U' ∧
      ∀ y ∈ U', d₁ ψ y ^ 2 + d₂ ψ y ^ 2 + a (ψ y) = y.1 ^ 2 := by
  set f : ℝ × ℝ → ℝ := fun y => d₁ ψ y ^ 2 + d₂ ψ y ^ 2 + a (ψ y) - y.1 ^ 2 with hf
  have hfa : AnalyticOnNhd ℝ f U := by
    intro y hy
    have hd := hψ.fderiv y hy
    have h1 : AnalyticAt ℝ (fun y => fderiv ℝ ψ y (1, 0)) y :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).analyticAt _).comp hd
    have h2 : AnalyticAt ℝ (fun y => fderiv ℝ ψ y (0, 1)) y :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).analyticAt _).comp hd
    have h3 : AnalyticAt ℝ (fun y => a (ψ y)) y := (ha y hy).comp (hψ y hy)
    exact (((h1.fun_pow 2).fun_add (h2.fun_pow 2)).fun_add h3).fun_sub (analyticAt_fst.fun_pow 2)
  have h0 : γ s₀ ∈ U := hγ ⟨s₀, rfl⟩
  refine ⟨connectedComponentIn U (γ s₀), connectedComponentIn_subset _ _,
    hU.connectedComponentIn, (isPreconnected_range hc).subset_connectedComponentIn
      ⟨s₀, rfl⟩ hγ, ?_⟩
  have hz : f =ᶠ[𝓝 (γ s₀)] 0 := h.mono fun y hy => by simp only [hf, Pi.zero_apply, hy, sub_self]
  have e := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (hfa.mono (connectedComponentIn_subset U (γ s₀))) isPreconnected_connectedComponentIn
    (mem_connectedComponentIn h0) hz
  intro y hy
  have := e hy
  simp only [hf, Pi.zero_apply] at this
  linarith

/-- The profiles near flux `0`. -/
theorem profile_interval {P a : ℝ → ℝ} (hP : AnalyticAt ℝ P 0) (ha : AnalyticAt ℝ a 0)
    (ha0 : 0 < a 0) : ∃ δ₀ > 0, ∀ r ∈ Set.Ioo (-δ₀) δ₀,
      AnalyticAt ℝ P r ∧ AnalyticAt ℝ a r ∧ 0 < a r := by
  have h3 : ∀ᶠ r in 𝓝 0, 0 < a r := continuousAt_const.eventually_lt ha.continuousAt ha0
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.mp (hP.eventually_analyticAt.and (ha.eventually_analyticAt.and h3))
  refine ⟨ε, hε, fun r hr => hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact hr

/-- The pressure primitive and the pairing `A = √a`. -/
theorem profiles {P a : ℝ → ℝ} {δ₀ : ℝ}
    (h : ∀ r ∈ Set.Ioo (-δ₀) δ₀, AnalyticAt ℝ P r ∧ AnalyticAt ℝ a r ∧ 0 < a r) :
    ContDiffOn ℝ ∞ (fun r => ∫ t in (0 : ℝ)..r, P t) (Set.Ioo (-δ₀) δ₀) ∧
      ContDiffOn ℝ ∞ (fun r => Real.sqrt (a r)) (Set.Ioo (-δ₀) δ₀) ∧
      ∀ r ∈ Set.Ioo (-δ₀) δ₀, deriv (fun r => ∫ t in (0 : ℝ)..r, P t) r = P r ∧
        Real.sqrt (a r) * deriv (fun r => Real.sqrt (a r)) r = deriv a r / 2 := by
  have hPc : ContinuousOn P (Set.Ioo (-δ₀) δ₀) := fun r hr =>
    (h r hr).1.continuousAt.continuousWithinAt
  have hd : ∀ r ∈ Set.Ioo (-δ₀) δ₀, HasDerivAt (fun r => ∫ t in (0 : ℝ)..r, P t) (P r) r := by
    intro r hr
    have h0 : (0 : ℝ) ∈ Set.Ioo (-δ₀) δ₀ := ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩
    have hsub : Set.uIcc 0 r ⊆ Set.Ioo (-δ₀) δ₀ :=
      (Set.ordConnected_Ioo.uIcc_subset h0 hr)
    exact intervalIntegral.integral_hasDerivAt_right ((hPc.mono hsub).intervalIntegrable)
      (hPc.stronglyMeasurableAtFilter isOpen_Ioo r hr) (h r hr).1.continuousAt
  have hsq : ∀ r ∈ Set.Ioo (-δ₀) δ₀, HasDerivAt (fun r => Real.sqrt (a r))
      (deriv a r / (2 * Real.sqrt (a r))) r := fun r hr =>
    (h r hr).2.1.differentiableAt.hasDerivAt.sqrt (h r hr).2.2.ne'
  refine ⟨?_, fun r hr => ((h r hr).2.1.contDiffAt.sqrt (h r hr).2.2.ne').contDiffWithinAt,
    fun r hr => ⟨(hd r hr).deriv, ?_⟩⟩
  · rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun r hr => (hd r hr).differentiableAt.differentiableWithinAt, ?_⟩
    have hPs : ContDiffOn ℝ ∞ P (Set.Ioo (-δ₀) δ₀) :=
      fun r hr => (h r hr).1.contDiffAt.contDiffWithinAt
    exact hPs.congr fun r hr => (hd r hr).deriv
  · rw [(hsq r hr).deriv]
    have hpos := Real.sqrt_pos.mpr (h r hr).2.2
    field_simp

/-- Assembly of a valid shell from the curve solution, its unit strength and flux coordinates. -/
theorem assemble {L : ℝ} {γ ν : ℝ → ℝ × ℝ} {P a : ℝ → ℝ} {U : Set (ℝ × ℝ)} {ψ : ℝ × ℝ → ℝ}
    {δ₀ : ℝ} (C : NormalCurve L γ ν) (speed : ∀ s, lengthSq (deriv γ s) = 1)
    (gap : ∀ s, a 0 < (γ s).1 ^ 2)
    (sol : CurveSolution γ ν (shellRHS P a) (fun _ => 0) (shellNormal γ a) U ψ)
    (hU : ∀ y ∈ U, 0 < y.1)
    (prof : ∀ r ∈ Set.Ioo (-δ₀) δ₀, AnalyticAt ℝ P r ∧ AnalyticAt ℝ a r ∧ 0 < a r)
    (unit : ∀ y ∈ U, d₁ ψ y ^ 2 + d₂ ψ y ^ 2 + a (ψ y) = y.1 ^ 2)
    (band : ∀ y ∈ U, ψ y ∈ Set.Ioo (-δ₀) δ₀) (reg : ∀ y ∈ U, d₁ ψ y ^ 2 + d₂ ψ y ^ 2 ≠ 0) :
    ∃ S : UnitShell, S.Valid := by
  obtain ⟨δ, hδ, Y, hYs, hYU, hYo, hY0, hlev, hper, hemb, himm, hflow⟩ :=
    Flow.normalFlow C sol.isOpen sol.contains sol.analytic sol.value
      (fun s => by rw [sol.normal s]; exact Real.sqrt_pos.mpr (sub_pos.mpr (gap s)))
  have hJ : ∀ r ∈ Set.Ioo (-δ) δ, r ∈ Set.Ioo (-δ₀) δ₀ := fun r hr => by
    have := band _ (hYU ⟨(r, 0), ⟨hr, trivial⟩, rfl⟩)
    rwa [hlev r hr 0] at this
  obtain ⟨hp, hA, hderiv⟩ := profiles prof
  refine ⟨⟨δ, L, fun r => Real.sqrt (a r), fun r => ∫ t in (0 : ℝ)..r, P t, ψ, Y⟩, ?_⟩
  exact
    { width := hδ
      length := C.period_pos
      smooth_A := hA.mono hJ
      smooth_p := hp.mono hJ
      pairing := fun r hr => (Real.sqrt_pos.mpr (prof r (hJ r hr)).2.2).ne'
      smooth_Y := hYs
      open_D := hYo
      smooth_ψ := (sol.analytic.mono hYU).contDiffOn_of_completeSpace
      radius := fun q hq => hU q (hYU hq)
      regular := fun q hq => reg q (hYU hq)
      unit := fun q hq => by
        show d₁ ψ q ^ 2 + d₂ ψ q ^ 2 + Real.sqrt (a (ψ q)) ^ 2 = q.1 ^ 2
        rw [Real.sq_sqrt (prof _ (band q (hYU hq))).2.2.le]
        exact unit q (hYU hq)
      shafranov := fun q hq => by
        have e := sol.equation q (hYU hq)
        obtain ⟨h1, h2⟩ := hderiv _ (band q (hYU hq))
        show d₁ (d₁ ψ) q - d₁ ψ q / q.1 + d₂ (d₂ ψ) q =
          -(q.1 ^ 2 * deriv (fun r => ∫ t in (0 : ℝ)..r, P t) (ψ q)) -
            Real.sqrt (a (ψ q)) * deriv (fun r => Real.sqrt (a r)) (ψ q)
        rw [h1, h2]
        simp only [shellRHS] at e
        linarith
      level := hlev
      periodic := hper
      embedded := hemb
      immersed := himm
      flow := hflow
      arclength := fun m => by rw [hY0 m]; exact speed m }

end

end QS.UnitShell.Existence

end

namespace QS

open Filter Topology QS.CK UnitShell.Existence

/-- An analytic unit-strength rotational shell exists by the Cauchy–Kovalevskaya theorem along the
closed meridian. -/
public theorem UnitShell.exists_valid : ∃ S : UnitShell, S.Valid := by
  obtain ⟨L, γ, ν, P, a, C, hP, ha, ha0, hr, gap, speed, s₀, φ, hφ, hunit⟩ := meridian
  obtain ⟨U, ψ, sol, hU, uniq⟩ := unitStrength C P a hP ha hr gap
  -- unit strength near `γ s₀`, from the arc solution
  have near : ∀ᶠ y in 𝓝 (γ s₀), d₁ ψ y ^ 2 + d₂ ψ y ^ 2 + a (ψ y) = y.1 ^ 2 := by
    have e := uniq s₀ φ hφ
    filter_upwards [e.eventuallyEq_nhds, hunit] with y hy hu
    simp only [d₁, d₂, hy.fderiv_eq, hy.eq_of_nhds]
    exact hu
  obtain ⟨U', hsub, hU'o, hγU', hunit'⟩ :=
    unit_extend sol.isOpen sol.contains
      (continuous_iff_continuousAt.mpr fun s => (C.analytic s).continuousAt) sol.analytic
      (fun y hy => (hU y hy).2.2) s₀ near
  obtain ⟨δ₀, hδ₀, prof⟩ := profile_interval hP ha ha0
  -- the regular part of the band
  set W := U' ∩ ψ ⁻¹' Set.Ioo (-δ₀) δ₀ ∩ {y | d₁ ψ y ^ 2 + d₂ ψ y ^ 2 ≠ 0} with hW
  have hψc : ContinuousOn ψ U := sol.analytic.continuousOn
  have hG : ContinuousOn (fun y => d₁ ψ y ^ 2 + d₂ ψ y ^ 2) U := by
    have hd := (sol.analytic.fderiv).continuousOn
    exact ((hd.clm_apply continuousOn_const).pow 2).add ((hd.clm_apply continuousOn_const).pow 2)
  have hW1 : IsOpen (U' ∩ ψ ⁻¹' Set.Ioo (-δ₀) δ₀) :=
    (hψc.mono hsub).isOpen_inter_preimage hU'o isOpen_Ioo
  have hsubU : U' ∩ ψ ⁻¹' Set.Ioo (-δ₀) δ₀ ⊆ U := fun y hy => hsub hy.1
  have hWo : IsOpen W :=
    (hG.mono hsubU).isOpen_inter_preimage hW1 isOpen_compl_singleton
  have hγW : Set.range γ ⊆ W := by
    rintro _ ⟨s, rfl⟩
    have hv := sol.value s
    refine ⟨⟨hγU' ⟨s, rfl⟩, ?_⟩, ?_⟩
    · show ψ (γ s) ∈ Set.Ioo (-δ₀) δ₀
      rw [hv]
      exact ⟨neg_lt_zero.mpr hδ₀, hδ₀⟩
    · show d₁ ψ (γ s) ^ 2 + d₂ ψ (γ s) ^ 2 ≠ 0
      have hu := hunit' _ (hγU' ⟨s, rfl⟩)
      rw [hv] at hu
      have := gap s
      linarith
  have solW : CurveSolution γ ν (shellRHS P a) (fun _ => 0) (shellNormal γ a) W ψ :=
    ⟨hWo, hγW, fun y hy => sol.analytic y (hsub hy.1.1), fun y hy => sol.equation y (hsub hy.1.1),
      sol.value, sol.normal⟩
  exact assemble C speed gap solW (fun y hy => (hU y (hsub hy.1.1)).1) prof
    (fun y hy => hunit' y hy.1.1) (fun y hy => hy.1.2) (fun y hy => hy.2)

end QS
