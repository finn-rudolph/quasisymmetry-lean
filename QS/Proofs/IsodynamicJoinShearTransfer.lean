module

public import QS.Defs.FamilyTranslation
public import QS.Proofs.IsodynamicJoinShearAlgebra
import QS.Proofs.JointBoozerFamily
import QS.Proofs.FamilyTranslation
import QS.Proofs.PropagateFlat
import QS.Proofs.IsodynamicJoinShearLoop
import QS.Proofs.IsodynamicJoinShearFV
import QS.Proofs.IsodynamicJoinGeometryCubic
import QS.Proofs.IsodynamicJoinGeometry
import QS.Proofs.IsodynamicJoinGeometryLocal
import QS.Proofs.ZeroMomentBracketCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Lib.AzimuthLift
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Int.GCD
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Transfer from the advance to the magnetic shear (`QS.JoinShear.shear_formula`).

With `k = (N, M)` the rotation direction of the family (`Z = DX k`) and an integral
`k' = (i, j)` with `det(k', k) = i M - j N = 1`, the **rotation number** of the leaf `S_t` in
the basis `(k', k)` is `q_B(t) = -c(t)(k') / c(t)(k)`, where `c(t)` is the second Boozer row
of `X t`. Indeed, write `y = (c₂, -c₁)/D`, `τ₀ = det(y, k) = c(k)/D`,
`β = det(k', y) = -c(k')/D` and `q_B = β/τ₀`; the first row `b` and `D` cancel.

* `hasDerivAt_rotationNumber` (Binet–Cauchy): `c₁c₂' - c₂c₁' = c(k)² q_B'`.
* `advance`: `Θ(t) = ∫₀^{2π} ω(γ_t) |π_⊥ γ_t'| dϑ` along the loop `γ_t(ϑ) = X t (u₀ + ϑ k')`,
  with `ω = ⟨B, Z⟩/(ρ |B × Z|)` (on the known side `A/(ρ G)`) and `π_⊥` the projection to the
  meridian plane, so `|π_⊥ γ'| = |∂_ϑ Γ|` for the projected curve `Γ = (ρ, z) ∘ γ`.
* `advance_eq_rotation`: on the known side `Θ = 2π ς q_B + C`.
* `advance_hasDerivAt`: `Θ'(t₀) = w (C_Φ)`, with `(C_Φ) = (2/|P|) · shearIntegral`.
* `hasDerivAt_eq_of_eqOn_left`: equality on a left interval gives equal derivatives at the
  endpoint.
* `shear_formula_of`: the assembly, `κ = ς w³/(π |P|)`. -/

public section

namespace QS.JoinShear

open scoped Topology ContDiff
open Filter

/-! ### The rotation number of a leaf -/

/-- The second Boozer row `c(t)(v)` of the chart `X t` at `u = 0`, as in `QS.IsodynamicJoinShear`. -/
noncomputable def boozerRow (B : E3 → E3) (s : E3 → ℝ) (X : ℝ → ℝ × ℝ → E3) (v : ℝ × ℝ)
    (t : ℝ) : ℝ :=
  inner ℝ (gradient s (X t 0)) (cross (B (X t 0)) (fderiv ℝ (X t) 0 v)) /
    ‖gradient s (X t 0)‖ ^ 2

/-- The rotation number `q_B = β/τ₀ = -c(k')/c(k)`, in the basis `(k', k)`. -/
noncomputable def rotationNumber (B : E3 → E3) (s : E3 → ℝ) (X : ℝ → ℝ × ℝ → E3)
    (k k' : ℝ × ℝ) (t : ℝ) : ℝ :=
  -boozerRow B s X k' t / boozerRow B s X k t

/-- The row is linear in the direction. -/
theorem boozerRow_apply (B : E3 → E3) (s : E3 → ℝ) (X : ℝ → ℝ × ℝ → E3) (v : ℝ × ℝ) (t : ℝ) :
    boozerRow B s X v t =
      v.1 * boozerRow B s X (1, 0) t + v.2 * boozerRow B s X (0, 1) t := by
  obtain ⟨v₁, v₂⟩ := v
  have hd : fderiv ℝ (X t) 0 (v₁, v₂) =
      v₁ • fderiv ℝ (X t) 0 (1, 0) + v₂ • fderiv ℝ (X t) 0 (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  unfold boozerRow
  rw [hd, cross_add_right', cross_smul_right, cross_smul_right,
    inner_add_right, inner_smul_right, inner_smul_right]
  ring

/-- **Binet–Cauchy.** For `q = -(i c₁ + j c₂)/(N c₁ + M c₂)` with
`i M - j N = 1`: `q' = (c₁ c₂' - c₂ c₁')/(N c₁ + M c₂)²`. -/
theorem hasDerivAt_rotation_quotient {c₁ c₂ : ℝ → ℝ} {d₁ d₂ t₀ : ℝ} (N M i j : ℝ)
    (hij : i * M - j * N = 1) (h₁ : HasDerivAt c₁ d₁ t₀) (h₂ : HasDerivAt c₂ d₂ t₀)
    (hw : N * c₁ t₀ + M * c₂ t₀ ≠ 0) :
    HasDerivAt (fun t => -(i * c₁ t + j * c₂ t) / (N * c₁ t + M * c₂ t))
      ((c₁ t₀ * d₂ - c₂ t₀ * d₁) / (N * c₁ t₀ + M * c₂ t₀) ^ 2) t₀ := by
  have hn : HasDerivAt (fun t => -(i * c₁ t + j * c₂ t)) (-(i * d₁ + j * d₂)) t₀ :=
    ((h₁.const_mul i).add (h₂.const_mul j)).neg
  have hd : HasDerivAt (fun t => N * c₁ t + M * c₂ t) (N * d₁ + M * d₂) t₀ :=
    (h₁.const_mul N).add (h₂.const_mul M)
  convert hn.div hd hw using 2
  linear_combination (-(c₁ t₀ * d₂ - c₂ t₀ * d₁)) * hij

/-- Two functions that agree on a left interval of `t₀` and are differentiable at `t₀` have the
same derivative there. -/
theorem hasDerivAt_eq_of_eqOn_left {f g : ℝ → ℝ} {t₀ δ f' g' : ℝ} (hδ : 0 < δ)
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀)
    (h : ∀ t ∈ Set.Ioo (t₀ - δ) t₀, f t = g t) : f' = g' := by
  have hev : f =ᶠ[𝓝[<] t₀] g := by
    filter_upwards [Ioo_mem_nhdsLT (by linarith : t₀ - δ < t₀)] with t ht using h t ht
  have h0 : f t₀ = g t₀ := by
    have h1 : Tendsto f (𝓝[<] t₀) (𝓝 (f t₀)) := hf.continuousAt.continuousWithinAt.tendsto
    have h2 : Tendsto g (𝓝[<] t₀) (𝓝 (g t₀)) := hg.continuousAt.continuousWithinAt.tendsto
    exact tendsto_nhds_unique h1 (h2.congr' hev.symm)
  have hf' : HasDerivWithinAt g f' (Set.Iio t₀) t₀ :=
    hf.hasDerivWithinAt.congr_of_eventuallyEq hev.symm h0.symm
  exact (uniqueDiffWithinAt_Iio t₀).eq_deriv _ hf' hg.hasDerivWithinAt

/-! ### The azimuthal advance per poloidal circuit -/

/-- `|π_⊥ v|`, the length of the projection of `v` at `y` to the meridian plane through `y`:
`√(|v|² - ⟨R, v⟩²/|R|²)` with `R = e × (y - o)`. For `Γ = (ρ, z) ∘ γ` it is `|Γ'|`. -/
noncomputable def meridianSpeed (o e y v : E3) : ℝ :=
  Real.sqrt (‖v‖ ^ 2 - inner ℝ (rotationField o e y) v ^ 2 / ‖rotationField o e y‖ ^ 2)

/-- `ω = ⟨B, Z⟩/(ρ |B × Z|)`; on the known side `ω = A/(ρ G)`. -/
noncomputable def advanceDensity (B Z : E3 → E3) (o e y : E3) : ℝ :=
  angularPairing B Z y / (‖rotationField o e y‖ * ‖cross (B y) (Z y)‖)

/-- The advance `Θ(t) = ∫₀^{2π} ω(γ) |π_⊥ γ'| dϑ` along `γ(ϑ) = X t (u₀ + ϑ k')`. On a known leaf it
is the azimuthal advance of a field line per poloidal circuit. -/
noncomputable def advance (B Z : E3 → E3) (X : ℝ → ℝ × ℝ → E3) (o e : E3) (u₀ k' : ℝ × ℝ)
    (t : ℝ) : ℝ :=
  ∫ ϑ in (0 : ℝ)..(2 * Real.pi), advanceDensity B Z o e (X t (u₀ + ϑ • k')) *
    meridianSpeed o e (X t (u₀ + ϑ • k')) (fderiv ℝ (X t) (u₀ + ϑ • k') k')

/-- **`Θ` is differentiable at `t₀` under the integral sign**. Where `ρ`, `|B × Z|` and `|π_⊥ γ'|`
do not vanish along `γ_{t₀}`, the integrand is `C¹` in `(t, ϑ)` near `{t₀} × [0, 2π]` (tube
lemma), and its `t`-derivative is bounded there. -/
theorem advance_hasDerivAt_integral (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀) (u₀ k' : ℝ × ℝ)
    (hgood : ∀ ϑ : ℝ, rotationField o e (X t₀ (u₀ + ϑ • k')) ≠ 0 ∧
      cross (B (X t₀ (u₀ + ϑ • k'))) (Z (X t₀ (u₀ + ϑ • k'))) ≠ 0 ∧
      0 < ‖fderiv ℝ (X t₀) (u₀ + ϑ • k') k'‖ ^ 2 * ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2 -
        inner ℝ (rotationField o e (X t₀ (u₀ + ϑ • k'))) (fderiv ℝ (X t₀) (u₀ + ϑ • k') k') ^ 2) :
    HasDerivAt (advance B Z X o e u₀ k')
      (∫ ϑ in (0 : ℝ)..(2 * Real.pi), deriv (fun t => advanceDensity B Z o e (X t (u₀ + ϑ • k')) *
        meridianSpeed o e (X t (u₀ + ϑ • k')) (fderiv ℝ (X t) (u₀ + ϑ • k') k')) t₀) t₀ ∧
    IntervalIntegrable (fun ϑ => deriv (fun t => advanceDensity B Z o e (X t (u₀ + ϑ • k')) *
        meridianSpeed o e (X t (u₀ + ϑ • k')) (fderiv ℝ (X t) (u₀ + ϑ • k') k')) t₀)
      MeasureTheory.volume 0 (2 * Real.pi) := by
  have hI : IsOpen I := hset.band.label.interval_open
  have ht₀ : t₀ ∈ I := hset.mem
  have hF := JointBoozer.frameHyp_of_band hset.band
  have hfam := hset.translation.family
  have hsm := hfam.smooth
  have hV : IsOpen V := hF.isOpen
  -- the pieces as functions of `q = (t, ϑ)`
  have hg : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.1, u₀ + q.2 • k')) :=
    contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.smul contDiff_const))
  have hΓs : ∀ q : ℝ × ℝ, q.1 ∈ I → ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => X q.1 (u₀ + q.2 • k')) q :=
    fun q hq => by
      have h := (JointBoozer.family_contDiffAt hI hfam hq (u₀ + q.2 • k')).comp q hg.contDiffAt
      exact h
  have hWs : ∀ q : ℝ × ℝ, q.1 ∈ I → ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
      fderiv ℝ (Function.uncurry X) (q.1, u₀ + q.2 • k') (0, k')) q := fun q hq =>
    ((((JointBoozer.family_contDiffAt hI hfam hq (u₀ + q.2 • k')).fderiv_right (m := ∞) (le_of_eq rfl)).comp q
      hg.contDiffAt).clm_apply contDiffAt_const)
  have hWX : ∀ q : ℝ × ℝ, q.1 ∈ I →
      fderiv ℝ (Function.uncurry X) (q.1, u₀ + q.2 • k') (0, k') =
        fderiv ℝ (X q.1) (u₀ + q.2 • k') k' := fun q hq =>
    (JointBoozer.fderiv_slice
      ((JointBoozer.family_contDiffAt hI hfam hq (u₀ + q.2 • k')).differentiableAt (by simp)) k').symm
  have hmV : ∀ q : ℝ × ℝ, q.1 ∈ I → X q.1 (u₀ + q.2 • k') ∈ V := fun q hq =>
    (JointBoozer.chart_mem (hfam.chart q.1 hq) _).1
  -- the good set: `ρ ≠ 0`, `B × Z ≠ 0`, `|π_⊥ γ'| ≠ 0`
  set H : ℝ × ℝ → E3 × E3 × ℝ := fun q =>
    (rotationField o e (X q.1 (u₀ + q.2 • k')),
      cross (B (X q.1 (u₀ + q.2 • k'))) (Z (X q.1 (u₀ + q.2 • k'))),
      ‖fderiv ℝ (Function.uncurry X) (q.1, u₀ + q.2 • k') (0, k')‖ ^ 2 *
          ‖rotationField o e (X q.1 (u₀ + q.2 • k'))‖ ^ 2 -
        inner ℝ (rotationField o e (X q.1 (u₀ + q.2 • k')))
          (fderiv ℝ (Function.uncurry X) (q.1, u₀ + q.2 • k') (0, k')) ^ 2) with hH
  have hHc : ContinuousOn H (I ×ˢ Set.univ) := by
    intro q hq
    have h1 := hΓs q hq.1
    have h2 := hWs q hq.1
    have hB := (hF.contDiffAt_field (hmV q hq.1)).comp q h1
    have hZ := (hset.translation.action.generator_smooth.contDiffAt
      (hV.mem_nhds (hmV q hq.1))).comp q h1
    have hR := QS.JointBoozer.contDiffAt_cross (contDiffAt_const (c := e)) (h1.sub (contDiffAt_const (c := o)))
      (x := q)
    refine ContinuousAt.continuousWithinAt ?_
    refine (hR.continuousAt).prodMk ((QS.JointBoozer.contDiffAt_cross hB hZ).continuousAt.prodMk ?_)
    exact (((h2.norm_sq ℝ).mul (hR.norm_sq ℝ)).sub ((hR.inner ℝ h2).pow 2)).continuousAt
  set T : Set (E3 × E3 × ℝ) := {x | x.1 ≠ 0} ∩ ({x | x.2.1 ≠ 0} ∩ {x | 0 < x.2.2}) with hT
  have hTo : IsOpen T :=
    (isOpen_ne.preimage continuous_fst).inter ((isOpen_ne.preimage
      (continuous_fst.comp continuous_snd)).inter (isOpen_lt continuous_const
        (continuous_snd.comp continuous_snd)))
  set good := (I ×ˢ (Set.univ : Set ℝ)) ∩ H ⁻¹' T with hgooddef
  have hgo : IsOpen good := hHc.isOpen_inter_preimage (hI.prod isOpen_univ) hTo
  have hgm : ∀ q ∈ good, q.1 ∈ I ∧
      rotationField o e (X q.1 (u₀ + q.2 • k')) ≠ 0 ∧
      cross (B (X q.1 (u₀ + q.2 • k'))) (Z (X q.1 (u₀ + q.2 • k'))) ≠ 0 ∧
      0 < ‖fderiv ℝ (Function.uncurry X) (q.1, u₀ + q.2 • k') (0, k')‖ ^ 2 *
          ‖rotationField o e (X q.1 (u₀ + q.2 • k'))‖ ^ 2 -
        inner ℝ (rotationField o e (X q.1 (u₀ + q.2 • k')))
          (fderiv ℝ (Function.uncurry X) (q.1, u₀ + q.2 • k') (0, k')) ^ 2 :=
    fun q hq => ⟨hq.1.1, hq.2.1, hq.2.2.1, hq.2.2.2⟩
  have hline : ({t₀} : Set ℝ) ×ˢ Set.Icc 0 (2 * Real.pi) ⊆ good := by
    rintro ⟨t, ϑ⟩ ⟨ht, -⟩
    simp only [Set.mem_singleton_iff] at ht
    rw [ht]
    refine ⟨⟨ht₀, trivial⟩, ?_⟩
    obtain ⟨g1, g2, g3⟩ := hgood ϑ
    refine ⟨g1, g2, ?_⟩
    show 0 < ‖fderiv ℝ (Function.uncurry X) (t₀, u₀ + ϑ • k') (0, k')‖ ^ 2 *
          ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2 -
        inner ℝ (rotationField o e (X t₀ (u₀ + ϑ • k')))
          (fderiv ℝ (Function.uncurry X) (t₀, u₀ + ϑ • k') (0, k')) ^ 2
    rw [hWX (t₀, ϑ) ht₀]
    exact g3
  obtain ⟨u, v, hu, -, hu0, hv, huv⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    hgo hline
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.isOpen_iff.1 hu t₀ (hu0 rfl)
  set ε := ε₁ / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hK : Metric.closedBall t₀ ε ×ˢ Set.Icc 0 (2 * Real.pi) ⊆ good := by
    rintro ⟨t, ϑ⟩ ⟨ht, hϑ⟩
    refine huv ⟨hball ?_, hv hϑ⟩
    have : dist t t₀ ≤ ε := ht
    show dist t t₀ < ε₁
    linarith
  -- the integrand, `C¹` on the good set
  set Fq : ℝ × ℝ → ℝ := fun q => advanceDensity B Z o e (X q.1 (u₀ + q.2 • k')) *
    meridianSpeed o e (X q.1 (u₀ + q.2 • k')) (fderiv ℝ (X q.1) (u₀ + q.2 • k') k') with hFq
  have hFs : ∀ q ∈ good, ContDiffAt ℝ 1 Fq q := by
    intro q hq
    obtain ⟨hq1, hR0, hBZ0, hsp⟩ := hgm q hq
    have h1 := (hΓs q hq1).of_le (m := 1) (by simp)
    have h2 := (hWs q hq1).of_le (m := 1) (by simp)
    have hB := ((hF.contDiffAt_field (hmV q hq1)).of_le (m := 1) (by simp)).comp q h1
    have hZ := ((hset.translation.action.generator_smooth.contDiffAt
      (hV.mem_nhds (hmV q hq1))).of_le (m := 1) (by simp)).comp q h1
    have hR := QS.JointBoozer.contDiffAt_cross (contDiffAt_const (c := e)) (h1.sub (contDiffAt_const (c := o)))
      (x := q)
    have hBZ := QS.JointBoozer.contDiffAt_cross hB hZ
    have hRn := hR.norm ℝ hR0
    have hR2 : ‖rotationField o e (X q.1 (u₀ + q.2 • k'))‖ ^ 2 ≠ 0 := pow_ne_zero 2
      (norm_ne_zero_iff.2 hR0)
    have hden : ‖rotationField o e (X q.1 (u₀ + q.2 • k'))‖ *
        ‖cross (B (X q.1 (u₀ + q.2 • k'))) (Z (X q.1 (u₀ + q.2 • k')))‖ ≠ 0 :=
      mul_ne_zero (norm_ne_zero_iff.2 hR0) (norm_ne_zero_iff.2 hBZ0)
    have hsp' : ‖fderiv ℝ (Function.uncurry X) (q.1, u₀ + q.2 • k') (0, k')‖ ^ 2 -
        inner ℝ (rotationField o e (X q.1 (u₀ + q.2 • k')))
          (fderiv ℝ (Function.uncurry X) (q.1, u₀ + q.2 • k') (0, k')) ^ 2 /
          ‖rotationField o e (X q.1 (u₀ + q.2 • k'))‖ ^ 2 ≠ 0 := by
      have hpos : 0 < ‖rotationField o e (X q.1 (u₀ + q.2 • k'))‖ ^ 2 :=
        pow_pos (norm_pos_iff.2 hR0) 2
      have : ‖fderiv ℝ (Function.uncurry X) (q.1, u₀ + q.2 • k') (0, k')‖ ^ 2 -
          inner ℝ (rotationField o e (X q.1 (u₀ + q.2 • k')))
            (fderiv ℝ (Function.uncurry X) (q.1, u₀ + q.2 • k') (0, k')) ^ 2 /
            ‖rotationField o e (X q.1 (u₀ + q.2 • k'))‖ ^ 2 =
          (‖fderiv ℝ (Function.uncurry X) (q.1, u₀ + q.2 • k') (0, k')‖ ^ 2 *
            ‖rotationField o e (X q.1 (u₀ + q.2 • k'))‖ ^ 2 -
          inner ℝ (rotationField o e (X q.1 (u₀ + q.2 • k')))
            (fderiv ℝ (Function.uncurry X) (q.1, u₀ + q.2 • k') (0, k')) ^ 2) /
            ‖rotationField o e (X q.1 (u₀ + q.2 • k'))‖ ^ 2 := by field_simp
      rw [this]
      exact (div_pos hsp hpos).ne'
    have hW' : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => advanceDensity B Z o e (X q.1 (u₀ + q.2 • k')) *
        meridianSpeed o e (X q.1 (u₀ + q.2 • k'))
          (fderiv ℝ (Function.uncurry X) (q.1, u₀ + q.2 • k') (0, k'))) q := by
      unfold advanceDensity angularPairing meridianSpeed
      exact ((hB.inner ℝ hZ).div (hRn.mul (hBZ.norm ℝ hBZ0)) hden).mul
        (((h2.norm_sq ℝ).sub (((hR.inner ℝ h2).pow 2).div (hR.norm_sq ℝ) hR2)).sqrt hsp')
    refine hW'.congr_of_eventuallyEq ?_
    filter_upwards [(hI.prod isOpen_univ).mem_nhds (show q ∈ I ×ˢ Set.univ from ⟨hq1, trivial⟩)]
      with r hr
    simp only [hFq]
    rw [hWX r hr.1]
  have hFon : ContDiffOn ℝ 1 Fq good := fun q hq => (hFs q hq).contDiffWithinAt
  have hF'c : ContinuousOn (fun q => fderiv ℝ Fq q (1, 0)) good :=
    (hFon.continuousOn_fderiv_of_isOpen hgo le_rfl).clm_apply continuousOn_const
  have hFd : ∀ q ∈ good, HasDerivAt (fun t => Fq (t, q.2)) (fderiv ℝ Fq q (1, 0)) q.1 := by
    intro q hq
    have h := ((hFs q hq).differentiableAt one_ne_zero).hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => (t, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact h.comp_hasDerivAt q.1 hl
  -- the bound on the compact `closedBall × [0, 2π]`
  obtain ⟨C, hC⟩ := (isCompact_closedBall t₀ ε |>.prod isCompact_Icc).exists_bound_of_continuousOn
    (hF'c.mono hK)
  have hsI : ∀ ϑ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi), ϑ ∈ Set.Icc 0 (2 * Real.pi) := by
    intro ϑ hϑ
    rw [Set.uIoc_of_le (by positivity)] at hϑ
    exact ⟨hϑ.1.le, hϑ.2⟩
  have hball' : ∀ t ∈ Metric.ball t₀ ε, t ∈ Metric.closedBall t₀ ε := fun t ht =>
    Metric.ball_subset_closedBall ht
  have hcontF : ∀ t ∈ Metric.closedBall t₀ ε,
      ContinuousOn (fun ϑ => Fq (t, ϑ)) (Set.Icc 0 (2 * Real.pi)) := fun t ht =>
    (hFon.continuousOn.mono hK).comp (continuous_const.prodMk continuous_id).continuousOn
      fun ϑ hϑ => ⟨ht, hϑ⟩
  have hcontF' : ContinuousOn (fun ϑ => fderiv ℝ Fq (t₀, ϑ) (1, 0)) (Set.Icc 0 (2 * Real.pi)) :=
    (hF'c.mono hK).comp (continuous_const.prodMk continuous_id).continuousOn fun ϑ hϑ =>
      ⟨Metric.mem_closedBall_self hε0.le, hϑ⟩
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t ϑ => Fq (t, ϑ)) (F' := fun t ϑ => fderiv ℝ Fq (t, ϑ) (1, 0)) (x₀ := t₀)
    (bound := fun _ => C) (a := 0) (b := 2 * Real.pi) (μ := MeasureTheory.volume)
    (Metric.ball_mem_nhds t₀ hε0)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hε0) fun t ht =>
      ((hcontF t (hball' t ht)).mono fun ϑ hϑ => hsI ϑ hϑ).aestronglyMeasurable
        measurableSet_uIoc)
    ((hcontF t₀ (Metric.mem_closedBall_self hε0.le)).mono
      (by rw [Set.uIcc_of_le (by positivity)])).intervalIntegrable
    ((hcontF'.mono fun ϑ hϑ => hsI ϑ hϑ).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun ϑ hϑ t ht => hC (t, ϑ) ⟨hball' t ht, hsI ϑ hϑ⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun ϑ hϑ t ht => hFd (t, ϑ) (hK ⟨hball' t ht, hsI ϑ hϑ⟩))
  have hval : ∫ ϑ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ Fq (t₀, ϑ) (1, 0) =
      ∫ ϑ in (0 : ℝ)..(2 * Real.pi), deriv (fun t => advanceDensity B Z o e (X t (u₀ + ϑ • k')) *
        meridianSpeed o e (X t (u₀ + ϑ • k')) (fderiv ℝ (X t) (u₀ + ϑ • k') k')) t₀ := by
    apply intervalIntegral.integral_congr
    intro ϑ hϑ
    rw [Set.uIcc_of_le (by positivity)] at hϑ
    exact ((hFd (t₀, ϑ) (hK ⟨Metric.mem_closedBall_self hε0.le, hϑ⟩)).deriv).symm
  refine ⟨by rw [← hval]; exact hmain.2, ?_⟩
  refine hmain.1.congr fun ϑ hϑ => ?_
  rw [Set.uIoc_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)] at hϑ
  exact ((hFd (t₀, ϑ) (hK ⟨Metric.mem_closedBall_self hε0.le, Set.Ioc_subset_Icc_self hϑ⟩)).deriv).symm

/-- The integrand `Xω - ℓkω` of the first variation on the join as a function of `x = ρ²`:
`ω (X log ω - ℓk) = (A/(ρG)) · x · shearNumerator/(A G⁴) = √x · shearNumerator / G⁵`
with `G = √(x F₀ - A²)`. -/
noncomputable def shearDensity (F₀ Φ₁ K P A A₁ x : ℝ) : ℝ :=
  Real.sqrt x * shearNumerator F₀ Φ₁ K P A A₁ x / Real.sqrt (x * F₀ - A ^ 2) ^ 5

/-- **Algebra of the shear integrand.** With `G² = x F₀ - A²`, `U = K - P x/2` and the three
identities `X x = 2xU/G²` (F1), `X(G²) = F₀ X x + x Φ₁ - 2 A A₁` (F2), `ℓk = P x/G² + A² U/G⁴`
(F3):
`X log ω - ℓk = A₁/A - X x/(2x) - X(G²)/(2G²) - ℓk = x/(A G⁴) · shearNumerator`. -/
theorem shear_algebra {F₀ Φ₁ K P A A₁ x Xx XG2 lk : ℝ} (hx : x ≠ 0) (hA : A ≠ 0)
    (hG : x * F₀ - A ^ 2 ≠ 0)
    (hF1 : Xx = 2 * x * (K - P * x / 2) / (x * F₀ - A ^ 2))
    (hF2 : XG2 = F₀ * Xx + x * Φ₁ - 2 * A * A₁)
    (hF3 : lk = P * x / (x * F₀ - A ^ 2) + A ^ 2 * (K - P * x / 2) / (x * F₀ - A ^ 2) ^ 2) :
    A₁ / A - Xx / (2 * x) - XG2 / (2 * (x * F₀ - A ^ 2)) - lk =
      x / (A * (x * F₀ - A ^ 2) ^ 2) * shearNumerator F₀ Φ₁ K P A A₁ x := by
  subst hF2
  subst hF1 hF3
  unfold shearNumerator
  field_simp
  ring

/-- The prefactor in the shear density gives `shearDensity = ω · x/(A G⁴) · shearNumerator` with
`ω = A/(√x G)` and `G = √(x F₀ - A²)`. Thus the integrand `ω (X log ω - ℓk)` is a function of
`x`. -/
theorem shearDensity_eq {F₀ Φ₁ K P A A₁ x : ℝ} (hx : 0 < x) (hA : A ≠ 0)
    (hG : 0 < x * F₀ - A ^ 2) :
    shearDensity F₀ Φ₁ K P A A₁ x =
      A / (Real.sqrt x * Real.sqrt (x * F₀ - A ^ 2)) *
        (x / (A * (x * F₀ - A ^ 2) ^ 2) * shearNumerator F₀ Φ₁ K P A A₁ x) := by
  unfold shearDensity
  generalize shearNumerator F₀ Φ₁ K P A A₁ x = n
  have hs := Real.sqrt_pos.2 hx
  have hg := Real.sqrt_pos.2 hG
  have hs2 := Real.sq_sqrt hx.le
  have hg2 := Real.sq_sqrt hG.le
  generalize Real.sqrt (x * F₀ - A ^ 2) = g at hg hg2 ⊢
  generalize Real.sqrt x = r at hs hs2 ⊢
  rw [← hg2, ← hs2]
  field_simp

/-- On a point with `Z = R`, `⟨B, Z⟩ = A` and `|B|² = F₀`: `ω = A/(ρ G)` with `ρ = √x`,
`G = |B × Z| = √(x F₀ - A²)`, `x = ρ²` (Lagrange's identity). -/
theorem advanceDensity_eq {B Z : E3 → E3} {o e y : E3} {A F₀ : ℝ}
    (hZ : Z y = rotationField o e y) (hAy : angularPairing B Z y = A)
    (hFy : strengthSq B y = F₀) :
    advanceDensity B Z o e y = A / (Real.sqrt (‖rotationField o e y‖ ^ 2) *
      Real.sqrt (‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2)) := by
  have hG : ‖cross (B y) (Z y)‖ = Real.sqrt (‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (cross (B y) (Z y))), norm_cross_sq_eq, ← hZ, ← hAy, ← hFy]
    simp only [strengthSq, angularPairing]
    ring_nf
  unfold advanceDensity
  rw [hAy, Real.sqrt_sq (norm_nonneg _), hG]

/-- **F1**, numerator form: `⟨v, ∇x⟩ = 2ρ ⟨v, ∇ρ⟩ = 2 x U` with `x = ρ²`,
`U = K - P x/2`; for `v = B × Z` this is `X x = 2 x U/G²` with `X = (B × Z)/G²`. -/
theorem inner_gradient_xsq {o e y v : E3} {K P : ℝ} (hρ : 0 < ‖rotationField o e y‖)
    (hK : inner ℝ v (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2)) :
    inner ℝ v (gradient (fun y => ‖rotationField o e y‖ ^ 2) y) =
      2 * ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) := by
  have hd : DifferentiableAt ℝ (fun y => ‖rotationField o e y‖) y :=
    (QS.IsodynamicJoin.hasFDerivAt_rot o e y).differentiableAt.norm ℝ (norm_pos_iff.1 hρ)
  rw [real_inner_comm, ← fderiv_eq_inner_gradient] at hK ⊢
  rw [(hd.hasFDerivAt.pow 2).fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hK]
  norm_num
  ring

/-- At a point on the leaf, with (F1)–(F3) the integrand `ω (X log ω - ℓk)` in the first variation
is `shearDensity` of `x = ρ²` (`shear_algebra`, `shearDensity_eq`, `advanceDensity_eq`). -/
theorem leaf_shear_integrand {B Z : E3 → E3} {o e y : E3} {F₀ Φ₁ K P A A₁ Xx XG2 lk : ℝ}
    (hZ : Z y = rotationField o e y) (hAy : angularPairing B Z y = A)
    (hFy : strengthSq B y = F₀) (hA : A ≠ 0) (hx : 0 < ‖rotationField o e y‖ ^ 2)
    (hG : 0 < ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2)
    (hF1 : Xx = 2 * ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) /
      (‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2))
    (hF2 : XG2 = F₀ * Xx + ‖rotationField o e y‖ ^ 2 * Φ₁ - 2 * A * A₁)
    (hF3 : lk = P * ‖rotationField o e y‖ ^ 2 / (‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2) +
      A ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) /
        (‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2) ^ 2) :
    advanceDensity B Z o e y * (A₁ / A - Xx / (2 * ‖rotationField o e y‖ ^ 2) -
        XG2 / (2 * (‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2)) - lk) =
      shearDensity F₀ Φ₁ K P A A₁ (‖rotationField o e y‖ ^ 2) := by
  rw [advanceDensity_eq hZ hAy hFy, shear_algebra hx.ne' hA hG.ne' hF1 hF2 hF3,
    shearDensity_eq hx hA hG]

/-- **F2**, numerator form: on the join, along `G = B × Z`,
`⟨G, ∇|G|²⟩ = F₀ ⟨G, ∇x⟩ + x Φ₁ |G|² - 2 A A₁ |G|²` with `Φ₁ = λ_F/w`, `A₁ = λ_A/w`; divided
by `|G|²` this is `X(G²) = F₀ X x + x Φ₁ - 2 A A₁`. Lagrange `|G|² = F |Z|² - ⟨B, Z⟩²`,
`Z = R` and `DZ = DR` on the join (`rot_eq_on_join`), `∇F = λ_F ∇s`, `∇⟨B, Z⟩ = λ_A ∇s` (the
flux jet of order one and `FamilyTranslation`). -/
theorem leaf_XG2 {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → E3} {M N : ℤ} {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3} {t₀ : ℝ}
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e)
    (hjet : HasFluxStrengthJet B X t₀ 1) {w A F₀ : ℝ} (hw : w ≠ 0)
    (hGl : ∀ y ∈ leaf V s t₀, cross (B y) (Z y) = w • gradient s y)
    (hAl : ∀ y ∈ leaf V s t₀, angularPairing B Z y = A)
    (hFl : ∀ y ∈ leaf V s t₀, strengthSq B y = F₀) {y : E3} (hy : y ∈ leaf V s t₀) :
    inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖cross (B y) (Z y)‖ ^ 2) y) =
      F₀ * inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖ ^ 2) y) +
      ‖rotationField o e y‖ ^ 2 * (deriv (fun t => strengthSq B (X t 0)) t₀ / w) *
        ‖cross (B y) (Z y)‖ ^ 2 -
      2 * A * (deriv (fun t => angularPairing B Z (X t 0)) t₀ / w) * ‖cross (B y) (Z y)‖ ^ 2 := by
  have hV : IsOpen V := hset.band.label.isOpen
  have hs : ContDiffOn ℝ ∞ s V := hset.band.label.smooth
  have hreg : ∀ x ∈ V, gradient s x ≠ 0 := hset.band.label.regular
  have hI : IsOpen I := hset.band.label.interval_open
  have hB : ContDiffOn ℝ ∞ B V := hset.band.equilibrium.field_smooth
  have hZs : ContDiffOn ℝ ∞ Z V := hset.translation.action.generator_smooth
  have hfam := hset.translation.family
  have ht₀ := hset.mem
  have hX := hfam.chart t₀ ht₀
  obtain ⟨hZR, hDZR⟩ := QS.IsodynamicJoin.rot_eq_on_join hset hknown y hy
  have hZd : DifferentiableAt ℝ Z y := QS.IsodynamicJoin.diffAt_of_smooth hV hZs hy.1
  obtain ⟨-, Af, wf, -, hwsm, hAw, -⟩ :=
    (FamilyTranslation.proof V B p s I hset.band X hfam M N hset.translation.coprime).2 Φ Z
      hset.translation
  have hFsm : ContDiffOn ℝ ∞ (strengthSq B) V := by
    have : strengthSq B = fun y => ‖B y‖ ^ 2 := rfl
    rw [this]; exact hB.norm_sq ℝ
  have hgF := QS.IsodynamicJoin.gradient_eq_deriv_smul hV hs hreg hI ht₀ hfam hFsm
    (fun u u' => by simpa [iteratedDeriv_zero] using hjet 0 (Nat.zero_le 1) u u')
    (fun u u' => by simpa [iteratedDeriv_one] using hjet 1 le_rfl u u') y hy
  have hAsm : ContDiffOn ℝ ∞ (angularPairing B Z) V := by
    have : angularPairing B Z = fun y => inner ℝ (B y) (Z y) := rfl
    rw [this]; exact hB.inner ℝ hZs
  have hAev : ∀ u : ℝ × ℝ, (fun t => angularPairing B Z (X t u)) =ᶠ[𝓝 t₀] Af := by
    intro u
    filter_upwards [hI.mem_nhds ht₀] with t ht
    have hm := QS.IsodynamicJoin.chart_mem (hfam.chart t ht) u
    rw [(hAw _ hm.1).1, hm.2]
  have hAy' : ∀ u, angularPairing B Z (X t₀ u) = A := fun u => hAl _ (QS.IsodynamicJoin.chart_mem hX u)
  have hgA := QS.IsodynamicJoin.gradient_eq_deriv_smul hV hs hreg hI ht₀ hfam hAsm
    (fun u u' => by rw [hAy' u, hAy' u'])
    (fun u u' => by rw [(hAev u).deriv_eq, (hAev u').deriv_eq]) y hy
  set lF := deriv (fun t => strengthSq B (X t 0)) t₀ with hlF
  set lA := deriv (fun t => angularPairing B Z (X t 0)) t₀ with hlA
  have hlag : (fun y => ‖cross (B y) (Z y)‖ ^ 2) =
      fun y => strengthSq B y * ‖Z y‖ ^ 2 - angularPairing B Z y ^ 2 := by
    funext y'; rw [norm_cross_sq_eq]; rfl
  have hFd := (QS.IsodynamicJoin.diffAt_of_smooth hV hFsm hy.1).hasFDerivAt
  have hAd := (QS.IsodynamicJoin.diffAt_of_smooth hV hAsm hy.1).hasFDerivAt
  have hZ2 := hZd.hasFDerivAt.norm_sq
  have hR2 := (QS.IsodynamicJoin.hasFDerivAt_rot o e y).norm_sq
  have hall : HasFDerivAt (fun y => strengthSq B y * ‖Z y‖ ^ 2 - angularPairing B Z y ^ 2) _ y :=
    (hFd.mul hZ2).sub (hAd.pow 2)
  set G := cross (B y) (Z y) with hGdef
  rw [real_inner_comm, ← fderiv_eq_inner_gradient, real_inner_comm, ← fderiv_eq_inner_gradient,
    hlag, hall.fderiv, hR2.fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, fderiv_eq_inner_gradient, hgF, hgA, real_inner_smul_left]
  rw [hZR, hDZR, (QS.IsodynamicJoin.hasFDerivAt_rot o e y).fderiv, hFl y hy, hAl y hy]
  simp only [nsmul_eq_mul]
  push_cast
  have hsG : inner ℝ (gradient s y) G = w * ‖gradient s y‖ ^ 2 := by
    rw [hGdef, hGl y hy, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hG2 : ‖G‖ ^ 2 = w ^ 2 * ‖gradient s y‖ ^ 2 := by
    rw [hGdef, hGl y hy, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hsG, hG2]
  field_simp

/-- `D(|f|²) v = 2 |f| D|f| v` where `f ≠ 0`. -/
theorem fderiv_norm_sq_eq_mul {f : E3 → E3} {y v : E3} (hf : DifferentiableAt ℝ f y) (h0 : f y ≠ 0) :
    fderiv ℝ (fun y => ‖f y‖ ^ 2) y v = 2 * ‖f y‖ * fderiv ℝ (fun y => ‖f y‖) y v := by
  have hd : DifferentiableAt ℝ (fun y => ‖f y‖) y := hf.norm ℝ h0
  rw [(hd.hasFDerivAt.pow 2).fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  norm_num

/-- `∇⟨B, Z⟩ = λ_A ∇s` on the join (by `FamilyTranslation`, `⟨B, Z⟩ = A(s)`). -/
theorem leaf_gradient_pairing {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → E3} {M N : ℤ} {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3} {t₀ : ℝ}
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀) {A : ℝ}
    (hAl : ∀ y ∈ leaf V s t₀, angularPairing B Z y = A) {y : E3} (hy : y ∈ leaf V s t₀) :
    gradient (angularPairing B Z) y =
      deriv (fun t => angularPairing B Z (X t 0)) t₀ • gradient s y := by
  have hV : IsOpen V := hset.band.label.isOpen
  have hs : ContDiffOn ℝ ∞ s V := hset.band.label.smooth
  have hreg : ∀ x ∈ V, gradient s x ≠ 0 := hset.band.label.regular
  have hI : IsOpen I := hset.band.label.interval_open
  have hB : ContDiffOn ℝ ∞ B V := hset.band.equilibrium.field_smooth
  have hZs : ContDiffOn ℝ ∞ Z V := hset.translation.action.generator_smooth
  have hfam := hset.translation.family
  have ht₀ := hset.mem
  have hX := hfam.chart t₀ ht₀
  obtain ⟨-, Af, wf, -, hwsm, hAw, -⟩ :=
    (FamilyTranslation.proof V B p s I hset.band X hfam M N hset.translation.coprime).2 Φ Z
      hset.translation
  have hAsm : ContDiffOn ℝ ∞ (angularPairing B Z) V := by
    have : angularPairing B Z = fun y => inner ℝ (B y) (Z y) := rfl
    rw [this]; exact hB.inner ℝ hZs
  have hAev : ∀ u : ℝ × ℝ, (fun t => angularPairing B Z (X t u)) =ᶠ[𝓝 t₀] Af := by
    intro u
    filter_upwards [hI.mem_nhds ht₀] with t ht
    have hm := QS.IsodynamicJoin.chart_mem (hfam.chart t ht) u
    rw [(hAw _ hm.1).1, hm.2]
  have hAy' : ∀ u, angularPairing B Z (X t₀ u) = A :=
    fun u => hAl _ (QS.IsodynamicJoin.chart_mem hX u)
  exact QS.IsodynamicJoin.gradient_eq_deriv_smul hV hs hreg hI ht₀ hfam hAsm
    (fun u u' => by rw [hAy' u, hAy' u'])
    (fun u u' => by rw [(hAev u).deriv_eq, (hAev u').deriv_eq]) y hy

/-- On the join, using (F1)–(F2) and `X log ω`, for `X = G/|G|²`, `G = B × Z`,
`X ω - ω (P x/G² + A² U/G⁴) = shearDensity` of `x = ρ²` (quotient rule for `ω = ⟨B,Z⟩/(ρ |G|)`:
`X⟨B,Z⟩ = A₁`, `X ρ = ρU/G²`, `X|G| = X(G²)/(2|G|)`; `leaf_XG2`, `inner_gradient_xsq`,
`leaf_shear_integrand`). The bracket is `ℓk` by (F3). -/
theorem leaf_Xomega {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → E3} {M N : ℤ} {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3} {t₀ : ℝ}
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e)
    (hjet : HasFluxStrengthJet B X t₀ 1) {w P A F₀ K : ℝ} (hw : w ≠ 0) (hA : A ≠ 0)
    (hS : ∀ y ∈ leaf V s t₀, 0 < ‖rotationField o e y‖ ∧
      cross (B y) (Z y) = w • gradient s y ∧
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y) ∧
      angularPairing B Z y = A ∧ strengthSq B y = F₀ ∧
      inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ∧
      inner ℝ (cross (B y) (Z y)) e ^ 2 =
        ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2 -
          ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2)
    {y : E3} (hy : y ∈ leaf V s t₀) :
    fderiv ℝ (advanceDensity B Z o e) y (cross (B y) (Z y)) / ‖cross (B y) (Z y)‖ ^ 2 -
        advanceDensity B Z o e y *
          (P * ‖rotationField o e y‖ ^ 2 / (‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2) +
            A ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) /
              (‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2) ^ 2) =
      shearDensity F₀ (deriv (fun t => strengthSq B (X t 0)) t₀ / w) K P A
        (deriv (fun t => angularPairing B Z (X t 0)) t₀ / w) (‖rotationField o e y‖ ^ 2) := by
  obtain ⟨hρ, hGs, -, hAy, hFy, hK, -⟩ := hS y hy
  have hV : IsOpen V := hset.band.label.isOpen
  have hreg : ∀ x ∈ V, gradient s x ≠ 0 := hset.band.label.regular
  have hB : ContDiffOn ℝ ∞ B V := hset.band.equilibrium.field_smooth
  have hZs : ContDiffOn ℝ ∞ Z V := hset.translation.action.generator_smooth
  obtain ⟨hZR, -⟩ := QS.IsodynamicJoin.rot_eq_on_join hset hknown y hy
  have hBd : DifferentiableAt ℝ B y := QS.IsodynamicJoin.diffAt_of_smooth hV hB hy.1
  have hZd : DifferentiableAt ℝ Z y := QS.IsodynamicJoin.diffAt_of_smooth hV hZs hy.1
  have hGd : DifferentiableAt ℝ (fun y => cross (B y) (Z y)) y :=
    QS.ZeroMoment.differentiableAt_cross hBd hZd
  have hRd : DifferentiableAt ℝ (rotationField o e) y :=
    (QS.IsodynamicJoin.hasFDerivAt_rot o e y).differentiableAt
  have hAsm : ContDiffOn ℝ ∞ (angularPairing B Z) V := by
    have : angularPairing B Z = fun y => inner ℝ (B y) (Z y) := rfl
    rw [this]; exact hB.inner ℝ hZs
  have hAd := (QS.IsodynamicJoin.diffAt_of_smooth hV hAsm hy.1).hasFDerivAt
  have hRne : rotationField o e y ≠ 0 := norm_pos_iff.1 hρ
  have hGne : cross (B y) (Z y) ≠ 0 := by
    rw [hGs]; exact smul_ne_zero hw (hreg y hy.1)
  have hg : 0 < ‖cross (B y) (Z y)‖ := norm_pos_iff.2 hGne
  have hρd := (hRd.norm ℝ hRne).hasFDerivAt
  have hgd := (hGd.norm ℝ hGne).hasFDerivAt
  have hden : ‖rotationField o e y‖ * ‖cross (B y) (Z y)‖ ≠ 0 := (mul_pos hρ hg).ne'
  have hLag : ‖cross (B y) (Z y)‖ ^ 2 = ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2 := by
    rw [norm_cross_sq_eq, ← hZR, ← hAy, ← hFy]
    simp only [strengthSq, angularPairing]
    ring
  have hx : 0 < ‖rotationField o e y‖ ^ 2 := by positivity
  have hGpos : 0 < ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2 := by rw [← hLag]; positivity
  -- the derivatives along `G`
  have hsG : inner ℝ (gradient s y) (cross (B y) (Z y)) = w * ‖gradient s y‖ ^ 2 := by
    rw [hGs, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hG2 : ‖cross (B y) (Z y)‖ ^ 2 = w ^ 2 * ‖gradient s y‖ ^ 2 := by
    rw [hGs, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hDA : fderiv ℝ (angularPairing B Z) y (cross (B y) (Z y)) =
      deriv (fun t => angularPairing B Z (X t 0)) t₀ / w * ‖cross (B y) (Z y)‖ ^ 2 := by
    rw [fderiv_eq_inner_gradient, leaf_gradient_pairing hset (fun y hy => (hS y hy).2.2.2.1) hy,
      real_inner_smul_left, hsG, hG2]
    field_simp
  have hDρ : fderiv ℝ (fun y => ‖rotationField o e y‖) y (cross (B y) (Z y)) =
      ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2) := by
    rw [fderiv_eq_inner_gradient, real_inner_comm]; exact hK
  have hDg : 2 * ‖cross (B y) (Z y)‖ *
      fderiv ℝ (fun y => ‖cross (B y) (Z y)‖) y (cross (B y) (Z y)) =
      F₀ * (2 * ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2)) +
      ‖rotationField o e y‖ ^ 2 * (deriv (fun t => strengthSq B (X t 0)) t₀ / w) *
        ‖cross (B y) (Z y)‖ ^ 2 -
      2 * A * (deriv (fun t => angularPairing B Z (X t 0)) t₀ / w) *
        ‖cross (B y) (Z y)‖ ^ 2 := by
    rw [← fderiv_norm_sq_eq_mul hGd hGne, fderiv_eq_inner_gradient, real_inner_comm,
      leaf_XG2 hset hknown hjet hw (fun y hy => (hS y hy).2.1) (fun y hy => (hS y hy).2.2.2.1)
        (fun y hy => (hS y hy).2.2.2.2.1) hy, inner_gradient_xsq hρ hK]
  -- the quotient rule
  have hinv : HasFDerivAt (fun y => (‖rotationField o e y‖ * ‖cross (B y) (Z y)‖)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (-((‖rotationField o e y‖ * ‖cross (B y) (Z y)‖) ^ 2)⁻¹)).comp
        (‖rotationField o e y‖ • fderiv ℝ (fun y => ‖cross (B y) (Z y)‖) y +
          ‖cross (B y) (Z y)‖ • fderiv ℝ (fun y => ‖rotationField o e y‖) y)) y :=
    (hasFDerivAt_inv hden).comp y (hρd.mul hgd)
  have hω : advanceDensity B Z o e = fun y => angularPairing B Z y *
      (‖rotationField o e y‖ * ‖cross (B y) (Z y)‖)⁻¹ := by
    funext y'; rw [advanceDensity, div_eq_mul_inv]
  rw [← leaf_shear_integrand (Xx := 2 * ‖rotationField o e y‖ ^ 2 *
      (K - P * ‖rotationField o e y‖ ^ 2 / 2) / (‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2))
    (XG2 := F₀ * (2 * ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) /
      (‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2)) + ‖rotationField o e y‖ ^ 2 *
        (deriv (fun t => strengthSq B (X t 0)) t₀ / w) -
      2 * A * (deriv (fun t => angularPairing B Z (X t 0)) t₀ / w))
    hZR hAy hFy hA hx hGpos rfl rfl rfl]
  have hall : HasFDerivAt (fun y => angularPairing B Z y *
      (‖rotationField o e y‖ * ‖cross (B y) (Z y)‖)⁻¹) _ y := hAd.mul hinv
  rw [hω, hall.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [hAy, hDA, hDρ]
  have hDg' : fderiv ℝ (fun y => ‖cross (B y) (Z y)‖) y (cross (B y) (Z y)) =
      (F₀ * (2 * ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2)) +
      ‖rotationField o e y‖ ^ 2 * (deriv (fun t => strengthSq B (X t 0)) t₀ / w) *
        ‖cross (B y) (Z y)‖ ^ 2 -
      2 * A * (deriv (fun t => angularPairing B Z (X t 0)) t₀ / w) *
        ‖cross (B y) (Z y)‖ ^ 2) / (2 * ‖cross (B y) (Z y)‖) := by
    rw [← hDg]; field_simp
  rw [hDg', ← hLag]
  generalize deriv (fun t => strengthSq B (X t 0)) t₀ / w = Φ₁
  generalize deriv (fun t => angularPairing B Z (X t 0)) t₀ / w = A₁
  generalize ‖cross (B y) (Z y)‖ = g at hg ⊢
  generalize ‖rotationField o e y‖ = ρ at hρ ⊢
  field_simp
  ring

/-- **Normal component in the first variation.** Along `t ↦ X t u`, `∂_t γ` has `⟨G, ∂_t γ⟩ = w`
at `t₀` (`s(X t u) = t`, `G = w ∇s` on the join), so `α = ⟨∂_t γ, N⟩ = w/|G|`. -/
theorem leaf_alpha {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → E3} {M N : ℤ} {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3} {t₀ : ℝ}
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀) {w : ℝ}
    (hGl : ∀ y ∈ leaf V s t₀, cross (B y) (Z y) = w • gradient s y) (u : ℝ × ℝ) :
    HasDerivAt (fun t => X t u) (fderiv ℝ (Function.uncurry X) (t₀, u) (1, 0)) t₀ ∧
      inner ℝ (cross (B (X t₀ u)) (Z (X t₀ u))) (fderiv ℝ (Function.uncurry X) (t₀, u) (1, 0)) =
        w := by
  have hV : IsOpen V := hset.band.label.isOpen
  have hs : ContDiffOn ℝ ∞ s V := hset.band.label.smooth
  have hI : IsOpen I := hset.band.label.interval_open
  have hfam := hset.translation.family
  have ht₀ := hset.mem
  have hy := QS.IsodynamicJoin.chart_mem (hfam.chart t₀ ht₀) u
  have hU : DifferentiableAt ℝ (Function.uncurry X) (t₀, u) :=
    (hfam.smooth.contDiffAt (prod_mem_nhds (hI.mem_nhds ht₀) Filter.univ_mem)).differentiableAt
      (by simp)
  have hpair : HasDerivAt (fun t : ℝ => (t, u)) ((1 : ℝ), (0 : ℝ × ℝ)) t₀ :=
    (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ u)
  have hγ0 := hU.hasFDerivAt.comp_hasDerivAt t₀ hpair
  have hγ : HasDerivAt (fun t => X t u) (fderiv ℝ (Function.uncurry X) (t₀, u) (1, 0)) t₀ :=
    hγ0
  refine ⟨hγ, ?_⟩
  have hsd : DifferentiableAt ℝ s (X t₀ u) := QS.IsodynamicJoin.diffAt_of_smooth hV hs hy.1
  have hs' := hsd.hasFDerivAt.comp_hasDerivAt t₀ hγ
  have hs1 : HasDerivAt (fun t => s (X t u)) 1 t₀ := by
    have hev : (fun t => s (X t u)) =ᶠ[𝓝 t₀] id := by
      filter_upwards [hI.mem_nhds ht₀] with t ht
      exact (QS.IsodynamicJoin.chart_mem (hfam.chart t ht) u).2
    exact (hasDerivAt_id t₀).congr_of_eventuallyEq hev
  have hone : inner ℝ (gradient s (X t₀ u)) (fderiv ℝ (Function.uncurry X) (t₀, u) (1, 0)) = 1 := by
    rw [← fderiv_eq_inner_gradient]; exact hs'.unique hs1
  rw [hGl _ hy, real_inner_smul_left, hone, mul_one]

/-- **The `E`-term of the first variation on the join.** `R ω = 0` on `S₀`. `R` is tangent to the
leaf (`⟨G, Z⟩ = 0`, `Z = R`), so `R⟨B, Z⟩ = 0` and `RF = 0` (`∇F, ∇⟨B, Z⟩ ∥ ∇s`); `Rρ = 0` and
`R|G|² = 0` (Lagrange, `DZ = DR`, `⟨R, e × R⟩ = 0`). -/
theorem leaf_Romega {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → E3} {M N : ℤ} {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3} {t₀ : ℝ}
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e)
    (hjet : HasFluxStrengthJet B X t₀ 1) {w A : ℝ} (hw : w ≠ 0)
    (hGl : ∀ y ∈ leaf V s t₀, cross (B y) (Z y) = w • gradient s y)
    (hAl : ∀ y ∈ leaf V s t₀, angularPairing B Z y = A) {y : E3} (hy : y ∈ leaf V s t₀)
    (hρ : 0 < ‖rotationField o e y‖) :
    fderiv ℝ (advanceDensity B Z o e) y (rotationField o e y) = 0 := by
  have hV : IsOpen V := hset.band.label.isOpen
  have hs : ContDiffOn ℝ ∞ s V := hset.band.label.smooth
  have hreg : ∀ x ∈ V, gradient s x ≠ 0 := hset.band.label.regular
  have hI : IsOpen I := hset.band.label.interval_open
  have hB : ContDiffOn ℝ ∞ B V := hset.band.equilibrium.field_smooth
  have hZs : ContDiffOn ℝ ∞ Z V := hset.translation.action.generator_smooth
  have hfam := hset.translation.family
  have ht₀ := hset.mem
  obtain ⟨hZR, hDZR⟩ := QS.IsodynamicJoin.rot_eq_on_join hset hknown y hy
  have hBd : DifferentiableAt ℝ B y := QS.IsodynamicJoin.diffAt_of_smooth hV hB hy.1
  have hZd : DifferentiableAt ℝ Z y := QS.IsodynamicJoin.diffAt_of_smooth hV hZs hy.1
  have hGd : DifferentiableAt ℝ (fun y => cross (B y) (Z y)) y :=
    QS.ZeroMoment.differentiableAt_cross hBd hZd
  have hRd : DifferentiableAt ℝ (rotationField o e) y :=
    (QS.IsodynamicJoin.hasFDerivAt_rot o e y).differentiableAt
  have hFsm : ContDiffOn ℝ ∞ (strengthSq B) V := by
    have : strengthSq B = fun y => ‖B y‖ ^ 2 := rfl
    rw [this]; exact hB.norm_sq ℝ
  have hgF := QS.IsodynamicJoin.gradient_eq_deriv_smul hV hs hreg hI ht₀ hfam hFsm
    (fun u u' => by simpa [iteratedDeriv_zero] using hjet 0 (Nat.zero_le 1) u u')
    (fun u u' => by simpa [iteratedDeriv_one] using hjet 1 le_rfl u u') y hy
  have hgA := leaf_gradient_pairing hset hAl hy
  have hAsm : ContDiffOn ℝ ∞ (angularPairing B Z) V := by
    have : angularPairing B Z = fun y => inner ℝ (B y) (Z y) := rfl
    rw [this]; exact hB.inner ℝ hZs
  have hFd := (QS.IsodynamicJoin.diffAt_of_smooth hV hFsm hy.1).hasFDerivAt
  have hAd := (QS.IsodynamicJoin.diffAt_of_smooth hV hAsm hy.1).hasFDerivAt
  have hRne : rotationField o e y ≠ 0 := norm_pos_iff.1 hρ
  have hGne : cross (B y) (Z y) ≠ 0 := by
    rw [hGl y hy]; exact smul_ne_zero hw (hreg y hy.1)
  have hg : 0 < ‖cross (B y) (Z y)‖ := norm_pos_iff.2 hGne
  have hρd := (hRd.norm ℝ hRne).hasFDerivAt
  have hgd := (hGd.norm ℝ hGne).hasFDerivAt
  have hden : ‖rotationField o e y‖ * ‖cross (B y) (Z y)‖ ≠ 0 := (mul_pos hρ hg).ne'
  -- `R` is tangent to the leaf and `⟨R, DR R⟩ = 0`
  have hsR : inner ℝ (gradient s y) (rotationField o e y) = 0 := by
    have h0 : inner ℝ (cross (B y) (Z y)) (Z y) = 0 := by
      simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two]; ring
    rw [hGl y hy, real_inner_smul_left, hZR] at h0
    exact (mul_eq_zero.1 h0).resolve_left hw
  have hRR : inner ℝ (rotationField o e y) (crossLeftCLM e (rotationField o e y)) = 0 := by
    rw [crossLeftCLM_apply]
    simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two]; ring
  have hDA : fderiv ℝ (angularPairing B Z) y (rotationField o e y) = 0 := by
    rw [fderiv_eq_inner_gradient, hgA, real_inner_smul_left, hsR, mul_zero]
  have hDF : fderiv ℝ (strengthSq B) y (rotationField o e y) = 0 := by
    rw [fderiv_eq_inner_gradient, hgF, real_inner_smul_left, hsR, mul_zero]
  have hDρ : fderiv ℝ (fun y => ‖rotationField o e y‖) y (rotationField o e y) = 0 := by
    have h := fderiv_norm_sq_eq_mul hRd hRne (v := rotationField o e y)
    rw [(QS.IsodynamicJoin.hasFDerivAt_rot o e y).norm_sq.fderiv] at h
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, hRR, smul_zero] at h
    exact ((mul_eq_zero.1 h.symm).resolve_left (mul_pos two_pos hρ).ne')
  have hDg : fderiv ℝ (fun y => ‖cross (B y) (Z y)‖) y (rotationField o e y) = 0 := by
    have h := fderiv_norm_sq_eq_mul hGd hGne (v := rotationField o e y)
    have hlag : (fun y => ‖cross (B y) (Z y)‖ ^ 2) =
        fun y => strengthSq B y * ‖Z y‖ ^ 2 - angularPairing B Z y ^ 2 := by
      funext y'; rw [norm_cross_sq_eq]; rfl
    have hall : HasFDerivAt (fun y => strengthSq B y * ‖Z y‖ ^ 2 - angularPairing B Z y ^ 2) _ y :=
      (hFd.mul hZd.hasFDerivAt.norm_sq).sub (hAd.pow 2)
    rw [hlag, hall.fderiv] at h
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul, hDA, hDF] at h
    rw [hZR, hDZR, (QS.IsodynamicJoin.hasFDerivAt_rot o e y).fderiv, hRR] at h
    simp only [smul_zero, mul_zero, add_zero, sub_zero] at h
    exact ((mul_eq_zero.1 h.symm).resolve_left (by rw [← hZR]; exact (mul_pos two_pos hg).ne'))
  have hinv : HasFDerivAt (fun y => (‖rotationField o e y‖ * ‖cross (B y) (Z y)‖)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (-((‖rotationField o e y‖ * ‖cross (B y) (Z y)‖) ^ 2)⁻¹)).comp
        (‖rotationField o e y‖ • fderiv ℝ (fun y => ‖cross (B y) (Z y)‖) y +
          ‖cross (B y) (Z y)‖ • fderiv ℝ (fun y => ‖rotationField o e y‖) y)) y :=
    (hasFDerivAt_inv hden).comp y (hρd.mul hgd)
  have hω : advanceDensity B Z o e = fun y => angularPairing B Z y *
      (‖rotationField o e y‖ * ‖cross (B y) (Z y)‖)⁻¹ := by
    funext y'; rw [advanceDensity, div_eq_mul_inv]
  have hall : HasFDerivAt (fun y => angularPairing B Z y *
      (‖rotationField o e y‖ * ‖cross (B y) (Z y)‖)⁻¹) _ y := hAd.mul hinv
  rw [hω, hall.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    hDA, hDρ, hDg]
  ring

/-- The frame `(d_⊥, e × d, e)` of a unit axis. -/
theorem axis_frame (d e : E3) (he : ‖e‖ = 1) :
    inner ℝ (d - inner ℝ d e • e) e = 0 ∧ inner ℝ (cross e d) e = 0 ∧
      inner ℝ (d - inner ℝ d e • e) (cross e d) = 0 ∧
      cross e (d - inner ℝ d e • e) = cross e d ∧
      cross e (cross e d) = -(d - inner ℝ d e • e) ∧
      ‖d - inner ℝ d e • e‖ ^ 2 = ‖cross e d‖ ^ 2 ∧ cross e e = 0 := by
  have he2 : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 1 := by rw [← norm_sq_eq_sum3, he]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [inner_eq_sum3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-(d 0 * e 0 + d 1 * e 1 + d 2 * e 2)) * he2
  · simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two]; ring
  · simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · apply E3.ext3 <;>
      simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, inner_eq_sum3] <;> ring
  · apply E3.ext3
    · simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.sub_apply,
        PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, inner_eq_sum3]
      linear_combination (-d 0) * he2
    · simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.sub_apply,
        PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, inner_eq_sum3]
      linear_combination (-d 1) * he2
    · simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.sub_apply,
        PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, inner_eq_sum3]
      linear_combination (-d 2) * he2
  · simp only [norm_sq_eq_sum3, inner_eq_sum3, cross_apply_zero, cross_apply_one,
      cross_apply_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination ((d 0 * e 0 + d 1 * e 1 + d 2 * e 2) ^ 2 - (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)) * he2
  · exact cross_self_eq_zero e

/-- A vector orthogonal to `e`, `d_⊥` and `e × d` vanishes when `e × d ≠ 0`. -/
theorem eq_zero_of_frame {W d e : E3} (he : ‖e‖ = 1) (hq : cross e d ≠ 0)
    (h1 : inner ℝ W e = 0) (h2 : inner ℝ W (d - inner ℝ d e • e) = 0)
    (h3 : inner ℝ W (cross e d) = 0) : W = 0 := by
  have hL : ‖W‖ ^ 2 * ‖cross e d‖ ^ 2 = inner ℝ W (cross e d) ^ 2 + ‖cross W (cross e d)‖ ^ 2 := by
    simp only [norm_sq_eq_sum3, inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two]
    ring
  have hX : cross W (cross e d) = inner ℝ W d • e - inner ℝ W e • d := by
    apply E3.ext3 <;>
      simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, inner_eq_sum3] <;> ring
  have h2' : inner ℝ W d = 0 := by
    rw [inner_sub_right, real_inner_smul_right, h1, mul_zero, sub_zero] at h2; exact h2
  rw [hX, h1, h2', h3, zero_smul, zero_smul, sub_zero, norm_zero] at hL
  have hq2 : 0 < ‖cross e d‖ ^ 2 := by positivity
  have : ‖W‖ ^ 2 = 0 := by nlinarith
  simpa using this

/-- The rotation orbit in Rodrigues form: a curve with `ζ' = R(ζ)` and `ζ(0) = y` is
`o + cos v d_⊥ + sin v (e × d) + ⟨d, e⟩ e`, `d = y - o`. -/
theorem rot_orbit_eq {ζ : ℝ → E3} {o e y : E3} (he : ‖e‖ = 1)
    (hvel : ∀ v, HasDerivAt ζ (rotationField o e (ζ v)) v) (h0 : ζ 0 = y) (v : ℝ) :
    ζ v = o + (Real.cos v • (y - o - inner ℝ (y - o) e • e) + Real.sin v • cross e (y - o) +
      inner ℝ (y - o) e • e) := by
  obtain ⟨-, -, -, h4, h5, -, h7⟩ := axis_frame (y - o) e he
  have hρ : ∀ v, HasDerivAt (fun v => o + (Real.cos v • (y - o - inner ℝ (y - o) e • e) +
      Real.sin v • cross e (y - o) + inner ℝ (y - o) e • e))
      (rotationField o e (o + (Real.cos v • (y - o - inner ℝ (y - o) e • e) +
      Real.sin v • cross e (y - o) + inner ℝ (y - o) e • e))) v := by
    intro v
    have h := ((((Real.hasDerivAt_cos v).smul_const (y - o - inner ℝ (y - o) e • e)).add
      ((Real.hasDerivAt_sin v).smul_const (cross e (y - o)))).add_const
      (inner ℝ (y - o) e • e)).const_add o
    convert h using 1
    simp only [rotationField, add_sub_cancel_left, cross_add_right', cross_smul_right, h4, h5, h7,
      smul_zero, add_zero, neg_smul, smul_neg]
    abel
  have hE : ∀ v, HasDerivAt (fun v => ‖ζ v - (o + (Real.cos v • (y - o - inner ℝ (y - o) e • e) +
      Real.sin v • cross e (y - o) + inner ℝ (y - o) e • e))‖ ^ 2) 0 v := by
    intro v
    have h := ((hvel v).sub (hρ v)).norm_sq
    convert h using 1
    simp only [Pi.sub_apply]
    generalize ζ v = a
    generalize o + (Real.cos v • (y - o - inner ℝ (y - o) e • e) +
      Real.sin v • cross e (y - o) + inner ℝ (y - o) e • e) = b
    simp only [rotationField, inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two,
      PiLp.sub_apply]
    ring
  have hc := is_const_of_deriv_eq_zero (fun v => (hE v).differentiableAt) (fun v => (hE v).deriv)
    v 0
  simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, h0] at hc
  have h00 : y - (o + (y - o - inner ℝ (y - o) e • e + inner ℝ (y - o) e • e)) = 0 := by abel
  rw [h00, norm_zero, zero_pow two_ne_zero] at hc
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hc))

/-- `‖αa + βb‖² = α²‖a‖² + 2αβ⟨a, b⟩ + β²‖b‖²`. -/
theorem norm_sq_comb (a b : E3) (α β : ℝ) :
    ‖α • a + β • b‖ ^ 2 = α ^ 2 * ‖a‖ ^ 2 + 2 * α * β * inner ℝ a b + β ^ 2 * ‖b‖ ^ 2 := by
  simp only [norm_sq_eq_sum3, inner_eq_sum3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A point `(c, s)` of the unit circle is `(cos θ, sin θ)`. -/
theorem exists_angle {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = α ∧ Real.sin θ = β := by
  have h1 : -1 ≤ α := by nlinarith [sq_nonneg β, sq_nonneg (α + 1)]
  have h2 : α ≤ 1 := by nlinarith [sq_nonneg β, sq_nonneg (α - 1)]
  have h3 : 1 - α ^ 2 = β ^ 2 := by linarith
  rcases le_or_gt 0 β with hβ | hβ
  · refine ⟨Real.arccos α, Real.cos_arccos h1 h2, ?_⟩
    rw [Real.sin_arccos, h3, Real.sqrt_sq hβ]
  · refine ⟨-Real.arccos α, by rw [Real.cos_neg, Real.cos_arccos h1 h2], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos, h3, Real.sqrt_sq_eq_abs, abs_of_neg hβ, neg_neg]

/-- **One orbit for equal `(ρ, z)`** (the 3D half of the first return in `meridian_loop`). If
`γ(ϑ₁) = X t₀ (u₀ + ϑ₁ k')` and `γ(0)` have the same distance to the axis and the same height,
then `γ(ϑ₁) = Φ_θ γ(0) = X t₀ (u₀ + θ k)` for an angle `θ` (the `Z`-orbit is the `R`-orbit,
`rot_orbit_eq`), and `det(k', k) = 1` with the fibres of `X t₀` gives `ϑ₁ ∈ 2πℤ`. -/
theorem meridian_same_orbit (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e)
    (u₀ : ℝ × ℝ) (i j : ℤ) (hij : i * M - j * N = 1) (ϑ₁ : ℝ)
    (hr : 0 < ‖rotationField o e (X t₀ u₀)‖)
    (hx : ‖rotationField o e (X t₀ (u₀ + ϑ₁ • ((i : ℝ), (j : ℝ))))‖ ^ 2 =
      ‖rotationField o e (X t₀ u₀)‖ ^ 2)
    (hz : inner ℝ (X t₀ (u₀ + ϑ₁ • ((i : ℝ), (j : ℝ))) - o) e = inner ℝ (X t₀ u₀ - o) e) :
    ∃ m : ℤ, ϑ₁ = m * (2 * Real.pi) := by
  have ht₀ := hset.mem
  have hch := hset.translation.family.chart t₀ ht₀
  have hmem : ∀ u, X t₀ u ∈ leaf V s t₀ := JointBoozer.chart_mem hch
  have hZR := QS.IsodynamicJoin.rot_eq_on_join hset hknown
  have he : ‖e‖ = 1 := hset.unit
  have horb := hset.translation.orbit t₀ ht₀
  have hact := hset.translation.action
  set y := X t₀ u₀ with hy
  set y' := X t₀ (u₀ + ϑ₁ • ((i : ℝ), (j : ℝ))) with hy'
  have hyV : y ∈ V := (hmem u₀).1
  have hΦ : ∀ v, Φ v y = X t₀ (u₀ + v • ((N : ℝ), (M : ℝ))) := by
    intro v; have h := (horb u₀).2 v; simpa using h
  -- the orbit of `y` is the rotation orbit
  have hvel : ∀ v, HasDerivAt (fun w => Φ w y) (rotationField o e (Φ v y)) v := by
    intro v
    have h := hact.velocity y hyV v
    rwa [(hZR _ (by rw [hΦ v]; exact hmem _)).1] at h
  have hrod := rot_orbit_eq he hvel (hact.zero y hyV)
  obtain ⟨f1, f2, f3, -, -, f6, -⟩ := axis_frame (y - o) e he
  obtain ⟨g1, -, -, -, -, g6, -⟩ := axis_frame (y' - o) e he
  set c := inner ℝ (y - o) e with hc
  set pp := y - o - c • e with hpp
  set q := cross e (y - o) with hq
  have hqR : q = rotationField o e y := rfl
  have hq0 : q ≠ 0 := by rw [hqR]; exact norm_pos_iff.1 hr
  have hq2 : 0 < ‖q‖ ^ 2 := by rw [hqR]; positivity
  set pp' := y' - o - c • e with hpp'
  have hpp'e : inner ℝ pp' e = 0 := by rw [hpp', ← hz]; exact g1
  have hpp'n : ‖pp'‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [hpp', ← hz, g6, hqR]; exact hx
  set α := inner ℝ pp' pp / ‖q‖ ^ 2 with hα
  set β := inner ℝ pp' q / ‖q‖ ^ 2 with hβ
  have hppn : ‖pp‖ ^ 2 = ‖q‖ ^ 2 := f6
  have hW : pp' - (α • pp + β • q) = 0 := by
    apply eq_zero_of_frame he hq0
    · change inner ℝ (pp' - (α • pp + β • q)) e = 0
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hpp'e,
        f1, f2]; ring
    · change inner ℝ (pp' - (α • pp + β • q)) pp = 0
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm pp q, f3, hppn, hα]
      field_simp; ring
    · change inner ℝ (pp' - (α • pp + β • q)) q = 0
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, f3, hβ]
      field_simp; ring
  have hpp'eq : pp' = α • pp + β • q := sub_eq_zero.1 hW
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    have h := norm_sq_comb pp q α β
    rw [← hpp'eq, f3, hpp'n, hppn] at h
    have : ‖q‖ ^ 2 * (α ^ 2 + β ^ 2 - 1) = 0 := by linear_combination -h
    have := (mul_eq_zero.1 this).resolve_left hq2.ne'
    linarith
  obtain ⟨θ, hcos, hsin⟩ := exists_angle hαβ
  have hyy : y' = X t₀ (u₀ + θ • ((N : ℝ), (M : ℝ))) := by
    rw [← hΦ θ, hrod θ, hcos, hsin, ← hpp'eq, hpp']; abel
  rw [hy', hch.fibers] at hyy
  obtain ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩ := hyy
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hm₁ hm₂
  refine ⟨m₁ * M - m₂ * N, ?_⟩
  have hij' : (i : ℝ) * M - j * N = 1 := by exact_mod_cast hij
  push_cast
  linear_combination (-ϑ₁) * hij' + (M : ℝ) * hm₁ - (N : ℝ) * hm₂

/-! ### The advance on a known leaf -/

/-- Frame identities for the winding about a unit axis `e`, with `p ⊥ e` and `q = e × p`:
`⟨d, p⟩⟨d', q⟩ - ⟨d, q⟩⟨d', p⟩ = |p|² ⟨d', e × d⟩` and `⟨d, p⟩² + ⟨d, q⟩² = |p|² |e × d|²`. -/
theorem winding_frame (d d' p e : E3) (he : ‖e‖ = 1) (hpe : inner ℝ p e = 0) :
    inner ℝ d p * inner ℝ d' (cross e p) - inner ℝ d (cross e p) * inner ℝ d' p =
        ‖p‖ ^ 2 * inner ℝ d' (cross e d) ∧
      inner ℝ d p ^ 2 + inner ℝ d (cross e p) ^ 2 = ‖p‖ ^ 2 * ‖cross e d‖ ^ 2 := by
  constructor
  · have k1 : inner ℝ d p * inner ℝ d' (cross e p) - inner ℝ d (cross e p) * inner ℝ d' p -
        ‖p‖ ^ 2 * inner ℝ d' (cross e d) = -(inner ℝ (cross d d') p) * inner ℝ p e := by
      simp only [inner_eq_sum3, norm_sq_eq_sum3, cross_apply_zero, cross_apply_one,
        cross_apply_two]
      ring
    rw [hpe, mul_zero] at k1
    linarith
  · have k2 : inner ℝ d p ^ 2 + inner ℝ d (cross e p) ^ 2 - ‖p‖ ^ 2 * ‖cross e d‖ ^ 2 =
        -(inner ℝ d p) ^ 2 * (‖e‖ ^ 2 - 1) +
          (2 * inner ℝ d e * inner ℝ d p - ‖d‖ ^ 2 * inner ℝ p e) * inner ℝ p e := by
      simp only [inner_eq_sum3, norm_sq_eq_sum3, cross_apply_zero, cross_apply_one,
        cross_apply_two]
      ring
    rw [hpe, he] at k2
    norm_num at k2
    linarith

/-- **The winding about the axis.** A closed `C¹` loop off the axis has
`∫₀^{2π} ⟨γ', R(γ)⟩/|R(γ)|² ∈ 2πℤ` (azimuth lift of its projection to the plane `⊥ e`). -/
theorem winding_integral {γ : ℝ → E3} {o e : E3} (he : ‖e‖ = 1) (hγ : ContDiff ℝ 1 γ)
    (hR : ∀ ϑ, rotationField o e (γ ϑ) ≠ 0) (hper : γ (2 * Real.pi) = γ 0) :
    ∃ n : ℤ, ∫ ϑ in (0 : ℝ)..(2 * Real.pi),
      inner ℝ (deriv γ ϑ) (rotationField o e (γ ϑ)) / ‖rotationField o e (γ ϑ)‖ ^ 2 =
        2 * Real.pi * n := by
  obtain ⟨f1, -, -, -, -, f6, -⟩ := axis_frame (γ 0 - o) e he
  obtain ⟨p, hp⟩ : ∃ p : E3, p = γ 0 - o - inner ℝ (γ 0 - o) e • e := ⟨_, rfl⟩
  rw [← hp] at f1 f6
  have hp0 : 0 < ‖p‖ ^ 2 := by rw [f6]; exact pow_pos (norm_pos_iff.2 (hR 0)) 2
  have hγd : ∀ ϑ, HasDerivAt γ (deriv γ ϑ) ϑ := fun ϑ =>
    ((hγ.differentiable one_ne_zero) ϑ).hasDerivAt
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ → ℂ, Γ = fun ϑ => ((inner ℝ (γ ϑ - o) p : ℝ) : ℂ) +
      ((inner ℝ (γ ϑ - o) (cross e p) : ℝ) : ℂ) * Complex.I := ⟨_, rfl⟩
  have hX1 : ∀ (w : E3) ϑ, HasDerivAt (fun ϑ => inner ℝ (γ ϑ - o) w) (inner ℝ (deriv γ ϑ) w) ϑ :=
    fun w ϑ => by simpa using ((hγd ϑ).sub_const o).inner ℝ (hasDerivAt_const ϑ w)
  have hΓd : ∀ ϑ, HasDerivAt Γ (((inner ℝ (deriv γ ϑ) p : ℝ) : ℂ) +
      ((inner ℝ (deriv γ ϑ) (cross e p) : ℝ) : ℂ) * Complex.I) ϑ := by
    intro ϑ; rw [hΓ]
    exact ((hX1 p ϑ).ofReal_comp).add (((hX1 (cross e p) ϑ).ofReal_comp).mul_const Complex.I)
  have hX1c : ∀ w : E3, ContDiff ℝ 1 (fun ϑ => inner ℝ (γ ϑ - o) w) := fun w =>
    (hγ.sub contDiff_const).inner ℝ contDiff_const
  have hΓc : ContDiff ℝ 1 Γ := by
    rw [hΓ]
    exact (Complex.ofRealCLM.contDiff.comp (hX1c p)).add
      ((Complex.ofRealCLM.contDiff.comp (hX1c (cross e p))).mul contDiff_const)
  have hnorm : ∀ ϑ, inner ℝ (γ ϑ - o) p ^ 2 + inner ℝ (γ ϑ - o) (cross e p) ^ 2 =
      ‖p‖ ^ 2 * ‖rotationField o e (γ ϑ)‖ ^ 2 := fun ϑ =>
    (winding_frame (γ ϑ - o) 0 p e he f1).2
  have hRpos : ∀ ϑ, 0 < ‖rotationField o e (γ ϑ)‖ ^ 2 := fun ϑ =>
    pow_pos (norm_pos_iff.2 (hR ϑ)) 2
  have hΓ0 : ∀ ϑ, Γ ϑ ≠ 0 := by
    intro ϑ h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [hΓ, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      add_zero, zero_add, Complex.zero_re, Complex.zero_im] at hre him
    have h2 := hnorm ϑ
    rw [hre, him] at h2
    have := mul_pos hp0 (hRpos ϑ)
    nlinarith
  obtain ⟨φ, hφΓ, hφ'⟩ := QS.exists_azimuth_lift hΓc hΓ0
  have hφ'' : ∀ ϑ, HasDerivAt φ
      (inner ℝ (deriv γ ϑ) (rotationField o e (γ ϑ)) / ‖rotationField o e (γ ϑ)‖ ^ 2) ϑ := by
    intro ϑ
    convert hφ' ϑ using 1
    rw [(hΓd ϑ).deriv, Complex.div_im, Complex.normSq_apply]
    simp only [hΓ, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      add_zero, zero_add]
    have h1 := (winding_frame (γ ϑ - o) (deriv γ ϑ) p e he f1).1
    have h2 := hnorm ϑ
    have hden : inner ℝ (γ ϑ - o) p * inner ℝ (γ ϑ - o) p +
        inner ℝ (γ ϑ - o) (cross e p) * inner ℝ (γ ϑ - o) (cross e p) =
          ‖p‖ ^ 2 * ‖rotationField o e (γ ϑ)‖ ^ 2 := by rw [← h2]; ring
    rw [div_sub_div_same, hden]
    have hnum : inner ℝ (deriv γ ϑ) (cross e p) * inner ℝ (γ ϑ - o) p -
        inner ℝ (deriv γ ϑ) p * inner ℝ (γ ϑ - o) (cross e p) =
          ‖p‖ ^ 2 * inner ℝ (deriv γ ϑ) (rotationField o e (γ ϑ)) := by
      rw [show rotationField o e (γ ϑ) = cross e (γ ϑ - o) from rfl, ← h1]; ring
    rw [hnum, mul_div_mul_left _ _ hp0.ne']
  have hRc : Continuous (fun ϑ => rotationField o e (γ ϑ)) :=
    (continuous_iff_continuousAt.2 fun y =>
      (QS.IsodynamicJoin.hasFDerivAt_rot o e y).continuousAt).comp hγ.continuous
  have hcont : Continuous (fun ϑ =>
      inner ℝ (deriv γ ϑ) (rotationField o e (γ ϑ)) / ‖rotationField o e (γ ϑ)‖ ^ 2) :=
    ((hγ.continuous_deriv le_rfl).inner hRc).div (hRc.norm.pow 2) fun ϑ => (hRpos ϑ).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hφ'' x)
    (hcont.intervalIntegrable _ _)]
  have hΓper : Γ (2 * Real.pi) = Γ 0 := by rw [hΓ]; simp only [hper]
  have hexp : Complex.exp ((φ (2 * Real.pi) : ℂ) * Complex.I) =
      Complex.exp ((φ 0 : ℂ) * Complex.I) := by
    have h2 : ((‖Γ 0‖ : ℝ) : ℂ) * Complex.exp ((φ (2 * Real.pi) : ℂ) * Complex.I) =
        ((‖Γ 0‖ : ℝ) : ℂ) * Complex.exp ((φ 0 : ℂ) * Complex.I) := by
      rw [← hφΓ 0, ← hΓper, ← hφΓ (2 * Real.pi)]
    exact mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 (hΓ0 0)) h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re, mul_zero, mul_one,
    zero_mul, add_zero, sub_zero, zero_add, Complex.re_ofNat, Complex.im_ofNat] at him
  exact ⟨n, by linarith⟩

/-- A tangent vector on which the second form vanishes is parallel to `B`. -/
theorem eq_smul_of_cross {Bv v n : E3} (hn : n ≠ 0) (hB : Bv ≠ 0) (hBn : inner ℝ Bv n = 0)
    (hvn : inner ℝ n v = 0) (hc : inner ℝ n (cross Bv v) = 0) :
    v = (inner ℝ Bv v / ‖Bv‖ ^ 2) • Bv := by
  have hL : ‖cross Bv v‖ ^ 2 * ‖n‖ ^ 2 =
      inner ℝ (cross Bv v) n ^ 2 + ‖cross (cross Bv v) n‖ ^ 2 := by
    simp only [norm_sq_eq_sum3, inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two]
    ring
  have hX : cross (cross Bv v) n = inner ℝ Bv n • v - inner ℝ v n • Bv := by
    apply E3.ext3 <;>
      simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, inner_eq_sum3] <;> ring
  have hvn' : inner ℝ v n = 0 := by rw [real_inner_comm]; exact hvn
  have hc' : inner ℝ (cross Bv v) n = 0 := by rw [real_inner_comm]; exact hc
  rw [hX, hBn, hvn', zero_smul, zero_smul, sub_zero, norm_zero, hc'] at hL
  have hn2 : 0 < ‖n‖ ^ 2 := pow_pos (norm_pos_iff.2 hn) 2
  have hcr : cross Bv v = 0 := by
    have : ‖cross Bv v‖ ^ 2 = 0 := by nlinarith
    simpa using this
  have hBB : cross Bv (cross Bv v) = inner ℝ Bv v • Bv - ‖Bv‖ ^ 2 • v := by
    apply E3.ext3 <;>
      simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, inner_eq_sum3, norm_sq_eq_sum3] <;> ring
  rw [hcr, cross_zero_right] at hBB
  have hB2 : ‖Bv‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hB)
  have h3 : ‖Bv‖ ^ 2 • v = inner ℝ Bv v • Bv := (sub_eq_zero.1 hBB.symm).symm
  rw [div_eq_inv_mul, mul_smul, ← h3, smul_smul, inv_mul_cancel₀ hB2, one_smul]

/-- `⟨R, e × (μB + νR)⟩ = μ ⟨B × R, e⟩`. -/
theorem inner_rot_cross_decomp (e R B : E3) (μ ν : ℝ) :
    inner ℝ R (cross e (μ • B + ν • R)) = μ * inner ℝ (cross B R) e := by
  simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- `⟨(e × B) × R + B × (e × R), e⟩ = 0` (Jacobi). -/
theorem inner_jacobi_axis (e R B : E3) :
    inner ℝ (cross (cross e B) R + cross B (cross e R)) e = 0 := by
  simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.add_apply]
  ring

/-- `|v|² - ⟨R, v⟩²/|R|² = μ² (|B|²|R|² - ⟨B, R⟩²)/|R|²` for `v = μB + νR`. -/
theorem meridian_speed_sq (R B : E3) (μ ν : ℝ) (hR : ‖R‖ ≠ 0) :
    ‖μ • B + ν • R‖ ^ 2 - inner ℝ R (μ • B + ν • R) ^ 2 / ‖R‖ ^ 2 =
      μ ^ 2 * (‖B‖ ^ 2 * ‖R‖ ^ 2 - inner ℝ B R ^ 2) / ‖R‖ ^ 2 := by
  have h2 : ‖R‖ ^ 2 ≠ 0 := pow_ne_zero 2 hR
  field_simp
  simp only [norm_sq_eq_sum3, inner_eq_sum3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `b(t)(k' + q_B k)`, the first row on the field direction `k' + q_B k` of a leaf
(`y = τ₀ (k' + q_B k)`). Its sign is `ς`. -/
noncomputable def lineRow (B : E3 → E3) (s : E3 → ℝ) (X : ℝ → ℝ × ℝ → E3) (k k' : ℝ × ℝ)
    (t : ℝ) : ℝ :=
  JointBoozer.rowB B (X t) k' + rotationNumber B s X k k' t * JointBoozer.rowB B (X t) k

/-- **Advance on one known leaf.** For `t < t₀` with `c(t)(k) ≠ 0`, `Z = R` on `S_t`, so
`DX k = R`, and `DX(k' + q_B k) = (β/|B|²) B` with `β = lineRow ≠ 0` (the second row vanishes on
`k' + q_B k`). Then `γ_t' = DX k' = (β/|B|²) B - q_B R`, `|π_⊥ γ_t'| = |β| |B × R|/(|B|² ρ)`, and
`|β| ω |π_⊥ γ_t'| = β (⟨γ_t', R⟩/ρ² + q_B)`. The winding of the closed loop `γ_t` is an integer:
`|β| Θ(t) = 2π β (q_B(t) + n)`. -/
theorem advance_known_leaf (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e)
    (u₀ : ℝ × ℝ) (i j : ℤ) (hij : i * M - j * N = 1) {t : ℝ} (ht : t ∈ I) (htt : t < t₀)
    (hc : boozerRow B s X ((N : ℝ), (M : ℝ)) t ≠ 0) :
    lineRow B s X ((N : ℝ), (M : ℝ)) ((i : ℝ), (j : ℝ)) t ≠ 0 ∧
      ∃ n : ℤ, |lineRow B s X ((N : ℝ), (M : ℝ)) ((i : ℝ), (j : ℝ)) t| *
          advance B Z X o e u₀ ((i : ℝ), (j : ℝ)) t =
        lineRow B s X ((N : ℝ), (M : ℝ)) ((i : ℝ), (j : ℝ)) t *
          (2 * Real.pi * (rotationNumber B s X ((N : ℝ), (M : ℝ)) ((i : ℝ), (j : ℝ)) t + n)) := by
  set k' : ℝ × ℝ := ((i : ℝ), (j : ℝ)) with hk'
  set k : ℝ × ℝ := ((N : ℝ), (M : ℝ)) with hk
  have hch := hset.translation.family.chart t ht
  have hF := JointBoozer.frameHyp_of_band hset.band
  have he : ‖e‖ = 1 := hset.unit
  have hmem : ∀ u, X t u ∈ leaf V s t := JointBoozer.chart_mem hch
  have hZR : ∀ u, Z (X t u) = rotationField o e (X t u) := fun u =>
    hknown t ⟨ht, htt⟩ (hmem u)
  have hZk : ∀ u, fderiv ℝ (X t) u k = rotationField o e (X t u) := by
    intro u
    have h : Z (X t u) = fderiv ℝ (X t) u k := by
      simpa using ((hset.translation.orbit t ht) u).1
    rw [← h, hZR u]
  obtain ⟨bθ, bφ, cθ, cφ, h1, h2⟩ := hch.coefficients
  have hdv : ∀ u (v : ℝ × ℝ), fderiv ℝ (X t) u v =
      v.1 • fderiv ℝ (X t) u (1, 0) + v.2 • fderiv ℝ (X t) u (0, 1) := by
    intro u v
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hb : ∀ u (v : ℝ × ℝ), inner ℝ (B (X t u)) (fderiv ℝ (X t) u v) = v.1 * bθ + v.2 * bφ := by
    intro u v
    rw [hdv, inner_add_right, real_inner_smul_right, real_inner_smul_right, (h1 u).1, (h2 u).1]
  have hcf : ∀ u (v : ℝ × ℝ),
      inner ℝ (gradient s (X t u)) (cross (B (X t u)) (fderiv ℝ (X t) u v)) /
        ‖gradient s (X t u)‖ ^ 2 = v.1 * cθ + v.2 * cφ := by
    intro u v
    rw [hdv, cross_add_right', cross_smul_right, cross_smul_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, add_div, mul_div_assoc, mul_div_assoc,
      (h1 u).2, (h2 u).2]
  have hck : boozerRow B s X k t = k.1 * cθ + k.2 * cφ := hcf 0 k
  have hck' : boozerRow B s X k' t = k'.1 * cθ + k'.2 * cφ := hcf 0 k'
  have hbk : JointBoozer.rowB B (X t) k = k.1 * bθ + k.2 * bφ := hb 0 k
  have hbk' : JointBoozer.rowB B (X t) k' = k'.1 * bθ + k'.2 * bφ := hb 0 k'
  set q := rotationNumber B s X k k' t with hq
  set β := lineRow B s X k k' t with hβ
  set v : ℝ × ℝ := k' + q • k with hv
  have hc0 : k.1 * cθ + k.2 * cφ ≠ 0 := by rw [← hck]; exact hc
  have hcv : v.1 * cθ + v.2 * cφ = 0 := by
    simp only [hv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have key : ∀ x : ℝ, x * (k.1 * cθ + k.2 * cφ) = -(k'.1 * cθ + k'.2 * cφ) →
        (k'.1 + x * k.1) * cθ + (k'.2 + x * k.2) * cφ = 0 := by
      intro x hx; linear_combination hx
    apply key
    rw [hq, rotationNumber, hck, hck']
    exact div_mul_cancel₀ _ hc0
  have hβv : ∀ u, inner ℝ (B (X t u)) (fderiv ℝ (X t) u v) = β := by
    intro u
    rw [hb u v, hβ, lineRow, hbk, hbk', ← hq]
    simp only [hv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hDXv : ∀ u, fderiv ℝ (X t) u v = (β / ‖B (X t u)‖ ^ 2) • B (X t u) := by
    intro u
    have hy := (hmem u).1
    have hnum : inner ℝ (gradient s (X t u)) (cross (B (X t u)) (fderiv ℝ (X t) u v)) = 0 := by
      have h := hcf u v
      rw [hcv, div_eq_zero_iff] at h
      exact h.resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 (hF.regular _ hy)))
    rw [← hβv u]
    exact eq_smul_of_cross (hF.regular _ hy) (hF.nonzero _ hy) (hF.tangent _ hy)
      (JointBoozer.chart_tangent hF hch u v) hnum
  have hdk' : ∀ u, fderiv ℝ (X t) u k' =
      (β / ‖B (X t u)‖ ^ 2) • B (X t u) + (-q) • rotationField o e (X t u) := by
    intro u
    have : k' = v - q • k := by simp [hv]
    rw [this, map_sub, map_smul, hDXv u, hZk u, neg_smul, sub_eq_add_neg]
  have hβ0 : β ≠ 0 := by
    intro h0
    have hv0 : fderiv ℝ (X t) 0 v = 0 := by rw [hDXv 0, h0, zero_div, zero_smul]
    have hvz : v = 0 := hch.immersion 0 (by rw [hv0, map_zero])
    have e1 : (i : ℝ) = -(q * N) := by
      have := congrArg Prod.fst hvz; simp [hv, hk', hk] at this; linarith
    have e2 : (j : ℝ) = -(q * M) := by
      have := congrArg Prod.snd hvz; simp [hv, hk', hk] at this; linarith
    have hij' : (i : ℝ) * M - j * N = 1 := by exact_mod_cast hij
    rw [e1, e2] at hij'
    ring_nf at hij'
    norm_num at hij'
  have hBR0 : ∀ u, cross (B (X t u)) (rotationField o e (X t u)) ≠ 0 := by
    intro u h0
    apply hc0
    rw [← hcf u k, hZk u, h0, inner_zero_right, zero_div]
  have hR0 : ∀ u, rotationField o e (X t u) ≠ 0 := fun u h0 =>
    hBR0 u (by rw [h0, cross_zero_right])
  have hLag : ∀ a b : E3, ‖a‖ ^ 2 * ‖b‖ ^ 2 - inner ℝ a b ^ 2 = ‖cross a b‖ ^ 2 := by
    intro a b
    simp only [norm_sq_eq_sum3, inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two]
    ring
  -- the integrand, pointwise
  have hpt : ∀ u, |β| * (advanceDensity B Z o e (X t u) *
      meridianSpeed o e (X t u) (fderiv ℝ (X t) u k')) =
      β * (inner ℝ (fderiv ℝ (X t) u k') (rotationField o e (X t u)) /
        ‖rotationField o e (X t u)‖ ^ 2 + q) := by
    intro u
    have hy := (hmem u).1
    have hF0 : 0 < ‖B (X t u)‖ ^ 2 := pow_pos (norm_pos_iff.2 (hF.nonzero _ hy)) 2
    have hRn : 0 < ‖rotationField o e (X t u)‖ := norm_pos_iff.2 (hR0 u)
    have hBRn : 0 < ‖cross (B (X t u)) (rotationField o e (X t u))‖ := norm_pos_iff.2 (hBR0 u)
    unfold advanceDensity angularPairing meridianSpeed
    rw [hZR u, hdk' u, meridian_speed_sq _ _ _ _ hRn.ne', hLag, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    generalize ‖B (X t u)‖ ^ 2 = F at hF0 ⊢
    generalize inner ℝ (B (X t u)) (rotationField o e (X t u)) = A' at ⊢
    generalize ‖cross (B (X t u)) (rotationField o e (X t u))‖ = c at hBRn ⊢
    generalize ‖rotationField o e (X t u)‖ = r at hRn ⊢
    have hsq : (|β| / F * c / r) ^ 2 = (β / F) ^ 2 * c ^ 2 / r ^ 2 := by
      rw [show (β / F) ^ 2 = (|β| / F) ^ 2 by rw [div_pow, div_pow, sq_abs]]; ring
    have hs : Real.sqrt ((β / F) ^ 2 * c ^ 2 / r ^ 2) = |β| / F * c / r := by
      rw [← hsq]
      exact Real.sqrt_sq (div_nonneg (mul_nonneg (div_nonneg (abs_nonneg β) hF0.le) hBRn.le)
        hRn.le)
    rw [hs]
    have hab : |β| * |β| = β * β := by rw [← sq, ← sq, sq_abs]
    calc |β| * (A' / (r * c) * (|β| / F * c / r)) = (|β| * |β|) * A' / (F * r ^ 2) := by
          field_simp
      _ = (β * β) * A' / (F * r ^ 2) := by rw [hab]
      _ = β * ((β / F * A' + -q * r ^ 2) / r ^ 2 + q) := by field_simp; ring
  -- the loop and its winding
  have hγd : ∀ ϑ, HasDerivAt (fun ϑ : ℝ => X t (u₀ + ϑ • k'))
      (fderiv ℝ (X t) (u₀ + ϑ • k') k') ϑ := by
    intro ϑ
    have hX : HasFDerivAt (X t) (fderiv ℝ (X t) (u₀ + ϑ • k')) (u₀ + ϑ • k') :=
      ((hch.contDiff.differentiable one_ne_zero) _).hasFDerivAt
    have hl : HasDerivAt (fun ϑ : ℝ => u₀ + ϑ • k') k' ϑ := by
      simpa using ((hasDerivAt_id ϑ).smul_const k').const_add u₀
    exact hX.comp_hasDerivAt ϑ hl
  have hγc : ContDiff ℝ 1 (fun ϑ : ℝ => X t (u₀ + ϑ • k')) :=
    hch.contDiff.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hper : X t (u₀ + (2 * Real.pi) • k') = X t (u₀ + (0 : ℝ) • k') := by
    rw [hch.fibers]
    constructor
    · exact ⟨i, by simp [hk']; ring⟩
    · exact ⟨j, by simp [hk']; ring⟩
  obtain ⟨n, hn⟩ := winding_integral (γ := fun ϑ : ℝ => X t (u₀ + ϑ • k')) he hγc
    (fun ϑ => hR0 _) hper
  refine ⟨hβ0, n, ?_⟩
  have hRc : Continuous (fun ϑ : ℝ => rotationField o e (X t (u₀ + ϑ • k'))) :=
    (continuous_iff_continuousAt.2 fun y =>
      (QS.IsodynamicJoin.hasFDerivAt_rot o e y).continuousAt).comp hγc.continuous
  have hcont : Continuous (fun ϑ : ℝ =>
      inner ℝ (deriv (fun ϑ : ℝ => X t (u₀ + ϑ • k')) ϑ)
          (rotationField o e (X t (u₀ + ϑ • k'))) /
        ‖rotationField o e (X t (u₀ + ϑ • k'))‖ ^ 2) :=
    ((hγc.continuous_deriv le_rfl).inner hRc).div (hRc.norm.pow 2) fun ϑ =>
      pow_ne_zero 2 (norm_ne_zero_iff.2 (hR0 _))
  unfold advance
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr (g := fun ϑ : ℝ => β *
      (inner ℝ (deriv (fun ϑ : ℝ => X t (u₀ + ϑ • k')) ϑ)
          (rotationField o e (X t (u₀ + ϑ • k'))) /
        ‖rotationField o e (X t (u₀ + ϑ • k'))‖ ^ 2 + q))
      (fun ϑ _ => by simp only; rw [(hγd ϑ).deriv]; exact hpt _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hcont.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, hn, smul_eq_mul]
  ring

/-- Factor the cubic at the join using its three roots and a Vandermonde argument. -/
theorem cubic_factor {F₀ A K P x₀ a b : ℝ} (hx₀a : x₀ < a) (hab : a < b)
    (hroots : ∀ r, cubic F₀ A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b) (r : ℝ) :
    cubic F₀ A K P r = P ^ 2 / 4 * ((r - x₀) * (r - a) * (b - r)) := by
  have hc : ∀ r, cubic F₀ A K P r = r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2 := cubic_eq F₀ A K P
  have hE : ∀ r, cubic F₀ A K P r + P ^ 2 / 4 * ((r - x₀) * (r - a) * (r - b)) =
      (K * P - P ^ 2 / 4 * (x₀ + a + b)) * r ^ 2 +
        (F₀ - K ^ 2 + P ^ 2 / 4 * (x₀ * a + x₀ * b + a * b)) * r +
        (-A ^ 2 - P ^ 2 / 4 * (x₀ * a * b)) := by
    intro r; rw [hc]; ring
  generalize K * P - P ^ 2 / 4 * (x₀ + a + b) = α at hE
  generalize F₀ - K ^ 2 + P ^ 2 / 4 * (x₀ * a + x₀ * b + a * b) = β at hE
  generalize -A ^ 2 - P ^ 2 / 4 * (x₀ * a * b) = γ at hE
  have e0 : α * x₀ ^ 2 + β * x₀ + γ = 0 := by
    rw [← hE, (hroots x₀).2 (Or.inl rfl)]; ring
  have ea : α * a ^ 2 + β * a + γ = 0 := by
    rw [← hE, (hroots a).2 (Or.inr (Or.inl rfl))]; ring
  have eb : α * b ^ 2 + β * b + γ = 0 := by
    rw [← hE, (hroots b).2 (Or.inr (Or.inr rfl))]; ring
  have hx₀a' : x₀ - a ≠ 0 := by linarith
  have hab' : a - b ≠ 0 := by linarith
  have hx₀b : x₀ - b ≠ 0 := by linarith
  have l1 : α * (x₀ + a) + β = 0 := by
    have : (x₀ - a) * (α * (x₀ + a) + β) = 0 := by linear_combination e0 - ea
    exact (mul_eq_zero.1 this).resolve_left hx₀a'
  have l2 : α * (a + b) + β = 0 := by
    have : (a - b) * (α * (a + b) + β) = 0 := by linear_combination ea - eb
    exact (mul_eq_zero.1 this).resolve_left hab'
  have hα0 : α = 0 := by
    have : (x₀ - b) * α = 0 := by linear_combination l1 - l2
    exact (mul_eq_zero.1 this).resolve_left hx₀b
  have hβ0 : β = 0 := by rw [hα0] at l1; linarith
  have hγ0 : γ = 0 := by rw [hα0, hβ0] at e0; linarith
  have := hE r
  rw [hα0, hβ0, hγ0] at this
  linear_combination this

/-- The derivative of the factored cubic. -/
theorem cubic_deriv_factor {F₀ A K P x₀ a b : ℝ} (hx₀a : x₀ < a) (hab : a < b)
    (hroots : ∀ r, cubic F₀ A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b) (r : ℝ) :
    F₀ - (K - P * r / 2) ^ 2 + r * P * (K - P * r / 2) =
      P ^ 2 / 4 * ((r - a) * (b - r) + (r - x₀) * (b - r) - (r - x₀) * (r - a)) := by
  have h1 := QS.IsodynamicJoin.hasDerivAt_cubic F₀ A K P r
  have hfun : (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) =
      fun r => P ^ 2 / 4 * ((r - x₀) * (r - a) * (b - r)) := by
    funext r; rw [← cubic_eq]; exact cubic_factor hx₀a hab hroots r
  rw [hfun] at h1
  have h2 : HasDerivAt (fun r : ℝ => P ^ 2 / 4 * ((r - x₀) * (r - a) * (b - r)))
      (P ^ 2 / 4 * ((r - a) * (b - r) + (r - x₀) * (b - r) - (r - x₀) * (r - a))) r := by
    have h := ((((hasDerivAt_id r).sub_const x₀).mul ((hasDerivAt_id r).sub_const a)).mul
      ((hasDerivAt_const r b).sub (hasDerivAt_id r))).const_mul (P ^ 2 / 4)
    convert h using 1
    · funext y; simp only [Pi.mul_apply, Pi.sub_apply, id]
    · simp only [Pi.mul_apply, Pi.sub_apply, id]; ring
  exact h1.unique h2

/-- **The meridian loop of the join**. Along `γ(ϑ) = X t₀ (u₀ + ϑ k')`, `f = x ∘ γ` and
`g = ⟨B × Z, e⟩ ∘ γ` solve the planar system of `IsodynamicJoinGeometry` with a constant time
change `μ`. The Boozer rows give `DX k' = μB + νR` on `S₀` with constants `μ, ν`
(`tangent_decomp`, `Z = R`), and `μ ≠ 0` because `det(k', k) ≠ 0`. Then `f' = 2μg`
(`⟨R, e × B⟩ = ⟨B × R, e⟩`), `g' = μ c'(x)` (`inner_fderiv_G_B` along `B`; along `R` the
derivative vanishes by `[Z, B] = 0` and `DZ = DR` on the join), `g² = c(x)`, and
`|π_⊥ γ'| = |μ| |π_⊥ B| = |μ| √(x F₀ - A²)/√x`. The first return: the height `z = ⟨γ - o, e⟩`
has `z' = -μ(K - P x/2)`, so it returns with `(f, g)` (`loop_return_height`), and equal
`(ρ, z)` force `ϑ ∈ 2πℤ` (`meridian_same_orbit`). -/
theorem meridian_loop (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e)
    (hjet : HasFluxStrengthJet B X t₀ 1)
    (w P A F₀ K x₀ a b : ℝ) (hw : w ≠ 0) (hP : P ≠ 0) (hA : A ≠ 0) (hF₀ : 0 < F₀)
    (hS : ∀ y ∈ leaf V s t₀, 0 < ‖rotationField o e y‖ ∧
      cross (B y) (Z y) = w • gradient s y ∧
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y) ∧
      angularPairing B Z y = A ∧ strengthSq B y = F₀ ∧
      inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ∧
      inner ℝ (cross (B y) (Z y)) e ^ 2 =
        ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2 -
          ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2)
    (hx₀ : x₀ < 0) (ha : 0 < a) (hab : a < b)
    (hroots : ∀ r, cubic F₀ A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b)
    (himg : (fun y => ‖rotationField o e y‖ ^ 2) '' leaf V s t₀ = Set.Icc a b)
    (u₀ : ℝ × ℝ) (i j : ℤ) (hij : i * M - j * N = 1)
    (f : ℝ → ℝ) (hfdef : ∀ ϑ, f ϑ = ‖rotationField o e (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ))))‖ ^ 2) :
    ∃ μ : ℝ, μ ≠ 0 ∧ ∃ g : ℝ → ℝ,
      (∀ ϑ, HasDerivAt f (2 * μ * g ϑ) ϑ) ∧
      (∀ ϑ, HasDerivAt g
        (μ * (F₀ - (K - P * f ϑ / 2) ^ 2 + f ϑ * P * (K - P * f ϑ / 2))) ϑ) ∧
      (∀ ϑ, g ϑ ^ 2 = cubic F₀ A K P (f ϑ)) ∧ g (2 * Real.pi) = g 0 ∧
      (∀ ϑ ∈ Set.Ioo 0 (2 * Real.pi), ¬ (f ϑ = f 0 ∧ g ϑ = g 0)) ∧
      (∀ ϑ, meridianSpeed o e (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ))))
          (fderiv ℝ (X t₀) (u₀ + ϑ • ((i : ℝ), (j : ℝ))) ((i : ℝ), (j : ℝ))) =
        |μ| * Real.sqrt (f ϑ * F₀ - A ^ 2) / Real.sqrt (f ϑ)) ∧
      (∀ ϑ, g ϑ = inner ℝ (cross (B (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ)))))
        (Z (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ)))))) e) ∧
      (∀ ϑ, HasDerivAt (fun ϑ => inner ℝ (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ))) - o) e)
        (-(K - P * f ϑ / 2) * μ) ϑ) ∧
      ∃ ν : ℝ, ∀ u, fderiv ℝ (X t₀) u ((i : ℝ), (j : ℝ)) =
        μ • B (X t₀ u) + ν • rotationField o e (X t₀ u) := by
  set k' : ℝ × ℝ := ((i : ℝ), (j : ℝ)) with hk'
  have ht₀ := hset.mem
  have hch := hset.translation.family.chart t₀ ht₀
  have hF := JointBoozer.frameHyp_of_band hset.band
  have hV : IsOpen V := hset.band.label.isOpen
  have hmem : ∀ u, X t₀ u ∈ leaf V s t₀ := JointBoozer.chart_mem hch
  have hZR := QS.IsodynamicJoin.rot_eq_on_join hset hknown
  obtain ⟨bθ, bφ, cθ, cφ, h1, h2⟩ := hch.coefficients
  set ck : ℝ := (i : ℝ) * cθ + (j : ℝ) * cφ with hck
  set bk : ℝ := (i : ℝ) * bθ + (j : ℝ) * bφ with hbk
  set μ : ℝ := (bk - ck / w * A) / F₀ with hμ
  set ν : ℝ := ck / w with hν
  have hk'dec : k' = (i : ℝ) • ((1 : ℝ), (0 : ℝ)) + (j : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [hk']
  -- the decomposition `DX k' = μB + νR` on the join
  have hdec : ∀ u, fderiv ℝ (X t₀) u k' = μ • B (X t₀ u) + ν • rotationField o e (X t₀ u) := by
    intro u
    have hy := hmem u
    obtain ⟨-, hG, -, hAy, hFy, -, -⟩ := hS _ hy
    have hb1 : inner ℝ (B (X t₀ u)) (fderiv ℝ (X t₀) u (1, 0)) = bθ := (h1 u).1
    have hb2 : inner ℝ (B (X t₀ u)) (fderiv ℝ (X t₀) u (0, 1)) = bφ := (h2 u).1
    have hc1 : inner ℝ (gradient s (X t₀ u)) (cross (B (X t₀ u)) (fderiv ℝ (X t₀) u (1, 0))) /
        ‖gradient s (X t₀ u)‖ ^ 2 = cθ := (h1 u).2
    have hc2 : inner ℝ (gradient s (X t₀ u)) (cross (B (X t₀ u)) (fderiv ℝ (X t₀) u (0, 1))) /
        ‖gradient s (X t₀ u)‖ ^ 2 = cφ := (h2 u).2
    have hb : inner ℝ (B (X t₀ u)) (fderiv ℝ (X t₀) u k') = bk := by
      rw [hk'dec, map_add, map_smul, map_smul, inner_add_right, inner_smul_right,
        inner_smul_right, hb1, hb2]
    have hc : inner ℝ (gradient s (X t₀ u)) (cross (B (X t₀ u)) (fderiv ℝ (X t₀) u k')) /
        ‖gradient s (X t₀ u)‖ ^ 2 = ck := by
      rw [hk'dec, map_add, map_smul, map_smul, cross_add_right', cross_smul_right,
        cross_smul_right, inner_add_right, inner_smul_right, inner_smul_right, add_div,
        mul_div_assoc, mul_div_assoc, hc1, hc2]
    have hv : inner ℝ (gradient s (X t₀ u)) (fderiv ℝ (X t₀) u k') = 0 :=
      JointBoozer.chart_tangent hF hch u k'
    have hN : cross (B (X t₀ u)) (rotationField o e (X t₀ u)) = w • gradient s (X t₀ u) := by
      rw [← (hZR _ hy).1]; exact hG
    have hBR : inner ℝ (B (X t₀ u)) (rotationField o e (X t₀ u)) = A := by
      rw [← (hZR _ hy).1]; exact hAy
    exact QS.IsodynamicJoin.tangent_decomp hw (hset.band.label.regular _ hy.1) hF₀ hN hFy hBR
      hv hb hc
  -- `μ ≠ 0`
  have hμ0 : μ ≠ 0 := by
    intro hμz
    have hd0 := hdec 0
    rw [hμz, zero_smul, zero_add, ← (hZR _ (hmem 0)).1] at hd0
    have hZ0 : Z (X t₀ 0) = fderiv ℝ (X t₀) 0 ((N : ℝ), (M : ℝ)) := by
      have h := ((hset.translation.orbit t₀ ht₀) 0).1
      simpa using h
    rw [hZ0, ← map_smul, ← sub_eq_zero, ← map_sub] at hd0
    have hkk : k' - ν • ((N : ℝ), (M : ℝ)) = 0 :=
      hch.immersion 0 (by rw [hd0, map_zero])
    have e1 : (i : ℝ) = ν * N := by
      have := congrArg Prod.fst hkk; simp [hk'] at this; linarith
    have e2 : (j : ℝ) = ν * M := by
      have := congrArg Prod.snd hkk; simp [hk'] at this; linarith
    have hij' : (i : ℝ) * M - j * N = 1 := by exact_mod_cast hij
    rw [e1, e2] at hij'
    ring_nf at hij'
    norm_num at hij'
  -- the loop and its derivative
  have hγd : ∀ ϑ, HasDerivAt (fun ϑ : ℝ => X t₀ (u₀ + ϑ • k'))
      (fderiv ℝ (X t₀) (u₀ + ϑ • k') k') ϑ := by
    intro ϑ
    have hX : HasFDerivAt (X t₀) (fderiv ℝ (X t₀) (u₀ + ϑ • k')) (u₀ + ϑ • k') :=
      ((hch.contDiff.differentiable one_ne_zero) _).hasFDerivAt
    have hl : HasDerivAt (fun ϑ : ℝ => u₀ + ϑ • k') k' ϑ := by
      simpa using ((hasDerivAt_id ϑ).smul_const k').const_add u₀
    exact hX.comp_hasDerivAt ϑ hl
  have hper : X t₀ (u₀ + (2 * Real.pi) • k') = X t₀ (u₀ + (0 : ℝ) • k') := by
    rw [hch.fibers]
    constructor
    · exact ⟨i, by simp [hk']; ring⟩
    · exact ⟨j, by simp [hk']; ring⟩
  have key : (∀ ϑ, HasDerivAt f
        (2 * μ * inner ℝ (cross (B (X t₀ (u₀ + ϑ • k'))) (Z (X t₀ (u₀ + ϑ • k')))) e) ϑ) ∧
      (∀ ϑ, HasDerivAt
        (fun ϑ => inner ℝ (cross (B (X t₀ (u₀ + ϑ • k'))) (Z (X t₀ (u₀ + ϑ • k')))) e)
        (μ * (F₀ - (K - P * f ϑ / 2) ^ 2 + f ϑ * P * (K - P * f ϑ / 2))) ϑ) ∧
      (∀ ϑ, inner ℝ (cross (B (X t₀ (u₀ + ϑ • k'))) (Z (X t₀ (u₀ + ϑ • k')))) e ^ 2 =
        cubic F₀ A K P (f ϑ)) ∧
      inner ℝ (cross (B (X t₀ (u₀ + (2 * Real.pi) • k'))) (Z (X t₀ (u₀ + (2 * Real.pi) • k'))))
        e = inner ℝ (cross (B (X t₀ (u₀ + (0 : ℝ) • k'))) (Z (X t₀ (u₀ + (0 : ℝ) • k')))) e := by
   refine ⟨?_, ?_, ?_, ?_⟩
   · -- `f' = 2μg`
     intro ϑ
     have hy := hmem (u₀ + ϑ • k')
     have hfun : f = fun ϑ => ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2 := funext hfdef
     rw [hfun]
     have hR := (QS.IsodynamicJoin.hasFDerivAt_rot o e (X t₀ (u₀ + ϑ • k'))).comp_hasDerivAt ϑ
       (hγd ϑ)
     convert hR.norm_sq using 1
     · rfl
     rw [crossLeftCLM_apply, hdec, Function.comp_apply, inner_rot_cross_decomp]
     try beta_reduce
     rw [(hZR _ hy).1]
     ring
   · -- `g' = μ c'(x)`
     intro ϑ
     have hy := hmem (u₀ + ϑ • k')
     have hBd : DifferentiableAt ℝ B (X t₀ (u₀ + ϑ • k')) :=
       QS.IsodynamicJoin.diffAt_of_smooth hV hset.band.equilibrium.field_smooth hy.1
     have hZd : DifferentiableAt ℝ Z (X t₀ (u₀ + ϑ • k')) :=
       QS.IsodynamicJoin.diffAt_of_smooth hV hset.translation.action.generator_smooth hy.1
     have hcd : DifferentiableAt ℝ (fun y => cross (B y) (Z y)) (X t₀ (u₀ + ϑ • k')) :=
       (ZeroMoment.hasFDerivAt_cross hBd.hasFDerivAt hZd.hasFDerivAt).differentiableAt
     have hc := hcd.hasFDerivAt.comp_hasDerivAt ϑ (hγd ϑ)
     have hi := hc.inner ℝ (hasDerivAt_const ϑ e)
     convert hi using 1
     · rfl
     have hGB := (QS.IsodynamicJoin.inner_fderiv_G_B hset hknown hjet P F₀ K
       (fun y hy => (hS y hy).2.2.1) (fun y hy => (hS y hy).2.2.2.2.1)
       (fun y hy => (hS y hy).2.2.2.2.2.1) hy).2
     obtain ⟨hZy, hDZ⟩ := hZR _ hy
     have hbr := QS.IsodynamicJoin.bracket_on_join hset hjet _ hy
     rw [inner_zero_right, zero_add, hdec, map_add, map_smul, map_smul, inner_add_left,
       real_inner_smul_left, real_inner_smul_left, hGB, ZeroMoment.fderiv_cross_apply hBd hZd,
       ← hZy, hbr, hDZ, QS.IsodynamicJoin.fderiv_rot_apply, QS.IsodynamicJoin.fderiv_rot_apply, hZy,
       inner_jacobi_axis, hfdef]
     ring
   · intro ϑ
     have hy := hmem (u₀ + ϑ • k')
     rw [cubic_eq, hfdef]
     exact (hS _ hy).2.2.2.2.2.2
   · show inner ℝ (cross (B (X t₀ (u₀ + (2 * Real.pi) • k'))) (Z (X t₀ (u₀ + (2 * Real.pi) • k'))))
         e = inner ℝ (cross (B (X t₀ (u₀ + (0 : ℝ) • k'))) (Z (X t₀ (u₀ + (0 : ℝ) • k')))) e
     rw [hper]
  obtain ⟨hfd, hgd, hgc, hgper⟩ := key
  have hzd : ∀ ϑ, HasDerivAt (fun ϑ => inner ℝ (X t₀ (u₀ + ϑ • k') - o) e)
      (-(K - P * f ϑ / 2) * μ) ϑ := by
    intro ϑ
    have hy := hmem (u₀ + ϑ • k')
    have hBe := (QS.IsodynamicJoin.inner_fderiv_G_B hset hknown hjet P F₀ K
      (fun y hy => (hS y hy).2.2.1) (fun y hy => (hS y hy).2.2.2.2.1)
      (fun y hy => (hS y hy).2.2.2.2.2.1) hy).1
    have hRe := (axis_frame (X t₀ (u₀ + ϑ • k') - o) e hset.unit).2.1
    have hi := ((hγd ϑ).sub_const o).inner ℝ (hasDerivAt_const ϑ e)
    convert hi using 1
    all_goals try rfl
    rw [inner_zero_right, zero_add, hdec, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hBe, hfdef,
      show rotationField o e (X t₀ (u₀ + ϑ • k')) = cross e (X t₀ (u₀ + ϑ • k') - o) from rfl,
      hRe]
    ring
  refine ⟨μ, hμ0, fun ϑ => inner ℝ (cross (B (X t₀ (u₀ + ϑ • k'))) (Z (X t₀ (u₀ + ϑ • k')))) e,
    hfd, hgd, hgc, hgper, ?_, ?_, fun _ => rfl, hzd, ν, hdec⟩
  · -- the first return
    intro ϑ₁ hϑ₁ hc
    have hfab : ∀ ϑ, f ϑ ∈ Set.Icc a b := by
      intro ϑ
      have h := Set.mem_image_of_mem (fun y => ‖rotationField o e y‖ ^ 2) (hmem (u₀ + ϑ • k'))
      rw [himg] at h
      rw [hfdef]; exact h
    have hfper : f (2 * Real.pi) = f 0 := by rw [hfdef, hfdef, hper]
    have hzper : inner ℝ (X t₀ (u₀ + (2 * Real.pi) • k') - o) e =
        inner ℝ (X t₀ (u₀ + (0 : ℝ) • k') - o) e := by rw [hper]
    have hzr := loop_return_height (f := f)
      (g := fun ϑ => inner ℝ (cross (B (X t₀ (u₀ + ϑ • k'))) (Z (X t₀ (u₀ + ϑ • k')))) e)
      (l := fun _ => μ) (z := fun ϑ => inner ℝ (X t₀ (u₀ + ϑ • k') - o) e) hP (by linarith) hab
      continuous_const (fun _ => hμ0) hfd
      (fun ϑ => by rw [← cubic_deriv_factor (by linarith) hab hroots]; exact hgd ϑ)
      (fun ϑ => (hgc ϑ).trans (cubic_factor (by linarith) hab hroots (f ϑ))) hfab
      (fun x => -(K - P * x / 2)) (by fun_prop) hzd ⟨hfper, hgper, hzper⟩ hc
    have h0 : u₀ + (0 : ℝ) • k' = u₀ := by simp
    obtain ⟨m, hm⟩ := meridian_same_orbit V B p s I X M N Φ Z o e t₀ hset hknown u₀ i j hij ϑ₁
      (hS _ (hmem u₀)).1 (by have h := hc.1; rw [hfdef, hfdef, h0] at h; exact h)
      (by have h := hzr; simp only [h0] at h; exact h)
    have hπ := Real.pi_pos
    have h1 := hϑ₁.1
    have h2 := hϑ₁.2
    rw [hm] at h1 h2
    have hm0 : (0 : ℝ) < m := by nlinarith
    have hm1 : (m : ℝ) < 1 := by nlinarith
    have : (0 : ℤ) < m := by exact_mod_cast hm0
    have : m < (1 : ℤ) := by exact_mod_cast hm1
    omega
  · intro ϑ
    have hy := hmem (u₀ + ϑ • k')
    obtain ⟨hρ, -, -, hAy, hFy, -, -⟩ := hS _ hy
    have hBR : inner ℝ (B (X t₀ (u₀ + ϑ • k'))) (rotationField o e (X t₀ (u₀ + ϑ • k'))) = A := by
      rw [← (hZR _ hy).1]; exact hAy
    have hFy' : ‖B (X t₀ (u₀ + ϑ • k'))‖ ^ 2 = F₀ := hFy
    unfold meridianSpeed
    rw [hdec, meridian_speed_sq _ _ μ ν hρ.ne', hBR, hFy', ← hfdef]
    have hf0 : 0 < f ϑ := by rw [hfdef]; positivity
    rw [Real.sqrt_div' _ hf0.le, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq_eq_abs]
    ring_nf

/-- **Integrals over the meridian of the join**, from `meridian_loop` and `loop_integral`:
`∫ h(x) dl = ∫_a^b h G/(2ρ√c) dx` on each of the two arcs, and `dx/√c = -(2/|P|) dt/√(x - x₀)`
for `x = meridianX a b t`. -/
theorem meridian_integral (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e)
    (hjet : HasFluxStrengthJet B X t₀ 1)
    (w P A F₀ K x₀ a b : ℝ) (hw : w ≠ 0) (hP : P ≠ 0) (hA : A ≠ 0) (hF₀ : 0 < F₀)
    (hS : ∀ y ∈ leaf V s t₀, 0 < ‖rotationField o e y‖ ∧
      cross (B y) (Z y) = w • gradient s y ∧
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y) ∧
      angularPairing B Z y = A ∧ strengthSq B y = F₀ ∧
      inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ∧
      inner ℝ (cross (B y) (Z y)) e ^ 2 =
        ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2 -
          ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2)
    (hx₀ : x₀ < 0) (ha : 0 < a) (hab : a < b)
    (hroots : ∀ r, cubic F₀ A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b)
    (himg : (fun y => ‖rotationField o e y‖ ^ 2) '' leaf V s t₀ = Set.Icc a b)
    (u₀ : ℝ × ℝ) (i j : ℤ) (hij : i * M - j * N = 1)
    (h : ℝ → ℝ) (hh : ContinuousOn h (Set.Icc a b)) :
    ∫ ϑ in (0 : ℝ)..(2 * Real.pi),
        h (‖rotationField o e (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ))))‖ ^ 2) *
          meridianSpeed o e (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ))))
            (fderiv ℝ (X t₀) (u₀ + ϑ • ((i : ℝ), (j : ℝ))) ((i : ℝ), (j : ℝ))) =
      2 / |P| * ∫ t in (0 : ℝ)..Real.pi, h (meridianX a b t) *
        Real.sqrt (meridianX a b t * F₀ - A ^ 2) /
          (Real.sqrt (meridianX a b t) * Real.sqrt (meridianX a b t - x₀)) := by
  set f : ℝ → ℝ := fun ϑ => ‖rotationField o e (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ))))‖ ^ 2 with hfd
  have hx₀a : x₀ < a := by linarith
  obtain ⟨μ, hμ, g, hfder, hgder, hgc, hgper, hret, hspeed, -⟩ :=
    meridian_loop V B p s I X M N Φ Z o e t₀ hset hknown hjet w P A F₀ K x₀ a b hw hP hA hF₀ hS
      hx₀ ha hab hroots himg u₀ i j hij f (fun ϑ => rfl)
  set l : ℝ → ℝ := fun _ => μ with hl_def
  have hl : Continuous l := continuous_const
  have hl0 : ∀ ϑ, l ϑ ≠ 0 := fun _ => hμ
  have ht₀ := hset.mem
  have hch := hset.translation.family.chart t₀ ht₀
  have hfab : ∀ ϑ, f ϑ ∈ Set.Icc a b := by
    intro ϑ
    rw [← himg]
    exact ⟨_, JointBoozer.chart_mem hch _, rfl⟩
  have hfper : f (2 * Real.pi) = f 0 := by
    have hX : X t₀ (u₀ + (2 * Real.pi) • ((i : ℝ), (j : ℝ))) = X t₀ (u₀ + (0 : ℝ) • ((i : ℝ), (j : ℝ))) := by
      rw [hch.fibers]
      constructor
      · exact ⟨i, by simp; ring⟩
      · exact ⟨j, by simp; ring⟩
    simp only [hfd]
    rw [hX]
  set Hf : ℝ → ℝ := fun x => h x * Real.sqrt (x * F₀ - A ^ 2) / Real.sqrt x with hHf
  have hHc : ContinuousOn Hf (Set.Icc a b) := by
    refine ContinuousOn.div (hh.mul (by fun_prop)) (by fun_prop) fun x hx => ?_
    exact (Real.sqrt_pos.2 (lt_of_lt_of_le ha hx.1)).ne'
  have hL := loop_integral hP hx₀a hab hl hl0 hfder
    (fun ϑ => by rw [← cubic_deriv_factor hx₀a hab hroots]; exact hgder ϑ)
    (fun ϑ => by rw [hgc ϑ, cubic_factor hx₀a hab hroots]) hfab ⟨hfper, hgper⟩ hret Hf hHc
  have hlhs : ∀ ϑ, h (f ϑ) * meridianSpeed o e (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ))))
      (fderiv ℝ (X t₀) (u₀ + ϑ • ((i : ℝ), (j : ℝ))) ((i : ℝ), (j : ℝ))) = Hf (f ϑ) * |l ϑ| := by
    intro ϑ; rw [hspeed ϑ]; simp only [hHf]; ring
  rw [intervalIntegral.integral_congr (fun ϑ _ => hlhs ϑ), hL]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [hHf]
  rw [div_div]

/-- `Z = R` on the join. -/
theorem rot_eq_on_join' {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → E3} {M N : ℤ} {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3} {t₀ : ℝ}
    (h : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hm : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e) :
    ∀ y ∈ leaf V s t₀, Z y = rotationField o e y := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h.band.label.interval_open t₀ h.mem
  have hmatch : MatchesRotationOn V s (Set.Ioo (t₀ - ε) t₀) Z o e := by
    intro t ht
    refine hm t ⟨hball ?_, ht.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hall := matchesRotationToAllOrders_of_below h.band.label.isOpen h.band.label.smooth
    h.band.label.regular h.translation.action.generator_smooth (by linarith : t₀ - ε < t₀) hmatch
  intro y hy
  have h0 := congrArg (fun L => L (fun _ => (0 : E3))) (hall y hy 0)
  simp only [iteratedFDeriv_zero_apply, Pi.sub_apply] at h0
  exact sub_eq_zero.1 (by simpa using h0)

/-- `A² < a F₀`: at a point of the join with `x = a`, `0 < |B × Z|² = F₀ a - A²`. -/
theorem sq_lt_left {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → E3} {M N : ℤ} {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3} {t₀ : ℝ}
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e) {w A F₀ a b : ℝ} (hw : w ≠ 0)
    (hS : ∀ y ∈ leaf V s t₀, cross (B y) (Z y) = w • gradient s y ∧
      angularPairing B Z y = A ∧ strengthSq B y = F₀)
    (hab : a ≤ b) (himg : (fun y => ‖rotationField o e y‖ ^ 2) '' leaf V s t₀ = Set.Icc a b) :
    A ^ 2 < a * F₀ := by
  have ha : a ∈ (fun y => ‖rotationField o e y‖ ^ 2) '' leaf V s t₀ := by
    rw [himg]; exact ⟨le_rfl, hab⟩
  obtain ⟨y, hy, hya⟩ := ha
  obtain ⟨hG, hAy, hFy⟩ := hS y hy
  have hZ := rot_eq_on_join' hset hknown y hy
  have hreg : gradient s y ≠ 0 := hset.band.label.regular y hy.1
  have hpos : 0 < ‖cross (B y) (Z y)‖ ^ 2 := by
    rw [hG, norm_smul]
    have : 0 < ‖gradient s y‖ := norm_pos_iff.2 hreg
    have : 0 < ‖w‖ := norm_pos_iff.2 hw
    positivity
  have hlag : ‖cross (B y) (Z y)‖ ^ 2 = ‖B y‖ ^ 2 * ‖Z y‖ ^ 2 - inner ℝ (B y) (Z y) ^ 2 := by
    simp only [norm_sq_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two, inner_eq_sum3]
    ring
  have hFy' : ‖B y‖ ^ 2 = F₀ := hFy
  have hAy' : inner ℝ (B y) (Z y) = A := hAy
  simp only at hya
  rw [hlag, hFy', hAy', hZ, hya] at hpos
  linarith

/-! ### First variation on the join in the parameter plane

The loop `γ_t(ϑ) = X t (u₀ + ϑ k')` is reduced to the meridian half-plane: `φ₁ = ρ ∘ Γ`,
`φ₂ = z ∘ Γ` (`z = ⟨· - o, e⟩`), `Ω = ω ∘ Γ` with `Γ(t, ϑ) = γ_t(ϑ)`; then `|π_⊥ γ'| = |∂_ϑ φ|`
(`meridianSpeed_eq`) and the first variation is the plane identity `fv_plane` (in
`IsodynamicJoinShearFV`) together with three facts at `t₀`:
`Dω(∂_t γ) = β̃ Dω(γ') + (w/G²) Dω(G)` (the rest is along `R`, `leaf_Romega`),
`⟨G, ∂_t γ⟩ = w` (`leaf_alpha`), and the curvature identity
`G_r ∂²_ϑ φ₁ + G_z ∂²_ϑ φ₂ = G² ℓk |∂_ϑ φ|²` (`curv_point`), with `∂_ϑ φ = (-μ/ρ)(-G_z, G_r)`
(`decomp_2d`; `G_r = ⟨r⊥, G⟩/ρ = ρU`, `G_z = g`, orientation from `meridian_loop`). -/


/-- The frame `(r⊥, R, e)` off the axis: `⟨G, V⟩ = ⟨r⊥,G⟩⟨r⊥,V⟩/ρ² + ⟨G,R⟩⟨V,R⟩/ρ² + ⟨G,e⟩⟨V,e⟩`. -/
private theorem join_frame_expand {o e y : E3} (he : ‖e‖ = 1) (hR : rotationField o e y ≠ 0) (G V : E3) :
    inner ℝ G V = inner ℝ (QS.IsodynamicJoin.rperp o e y) G *
        inner ℝ (QS.IsodynamicJoin.rperp o e y) V / ‖rotationField o e y‖ ^ 2 +
      inner ℝ G (rotationField o e y) * inner ℝ V (rotationField o e y) /
        ‖rotationField o e y‖ ^ 2 + inner ℝ G e * inner ℝ V e := by
  set r := QS.IsodynamicJoin.rperp o e y with hr
  set R := rotationField o e y with hRdef
  have hρ : 0 < ‖R‖ := norm_pos_iff.2 hR
  have hrr : inner ℝ r r = ‖R‖ ^ 2 := QS.IsodynamicJoin.inner_rperp_self he y
  have hre : inner ℝ r e = 0 := QS.IsodynamicJoin.inner_rperp_axis he y
  have hrR : inner ℝ r R = 0 := QS.IsodynamicJoin.inner_rperp_rot o e y
  have hRe : inner ℝ R e = 0 := (axis_frame (y - o) e he).2.1
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hRR : inner ℝ R R = ‖R‖ ^ 2 := real_inner_self_eq_norm_sq R
  set W := ‖R‖ ^ 2 • V - inner ℝ r V • r - inner ℝ R V • R - (‖R‖ ^ 2 * inner ℝ V e) • e with hW
  have hW0 : W = 0 := by
    apply eq_zero_of_frame he hR
    · rw [hW]
      simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hre, hRe, hee]
      ring
    · show inner ℝ W r = 0
      rw [hW]
      simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hrr, real_inner_comm r e,
        hre, real_inner_comm r R, hrR, real_inner_comm r V]
      ring
    · show inner ℝ W R = 0
      rw [hW]
      simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hrR, hRR, real_inner_comm R e,
        hRe, real_inner_comm R V]
      ring
  have h := congrArg (inner ℝ G) hW0
  rw [hW, inner_zero_right] at h
  simp only [inner_sub_right, inner_smul_right] at h
  have hρ2 : ‖R‖ ^ 2 ≠ 0 := by positivity
  field_simp
  rw [real_inner_comm V R, real_inner_comm r G] at h
  linear_combination h

/-- `|π_⊥ v| = √((⟨r⊥, v⟩/ρ)² + ⟨v, e⟩²)`: the speed of the projection to the `(ρ, z)` plane. -/
private theorem meridianSpeed_eq {o e y v : E3} (he : ‖e‖ = 1) (hR : rotationField o e y ≠ 0) :
    meridianSpeed o e y v = Real.sqrt ((inner ℝ (QS.IsodynamicJoin.rperp o e y) v /
      ‖rotationField o e y‖) ^ 2 + inner ℝ v e ^ 2) := by
  unfold meridianSpeed
  congr 1
  have h := join_frame_expand he hR v v
  rw [real_inner_self_eq_norm_sq] at h
  have hρ2 : ‖rotationField o e y‖ ^ 2 ≠ 0 := by positivity
  rw [h, real_inner_comm (rotationField o e y) v]
  field_simp
  ring

theorem curv_identity {f gsq μ F₀ A K P r : ℝ} (hr : 0 < r) (hf : f = r ^ 2)
    (hH : f * F₀ - A ^ 2 ≠ 0)
    (hg2 : gsq = f * F₀ - A ^ 2 - f * (K - P * f / 2) ^ 2) :
    r * (K - P * f / 2) * (μ ^ 2 * ((F₀ - (K - P * f / 2) ^ 2 + f * P * (K - P * f / 2)) * f - gsq) /
        (f * r)) + μ ^ 2 * P * gsq =
      (f * F₀ - A ^ 2) * (P * f / (f * F₀ - A ^ 2) + A ^ 2 * (K - P * f / 2) / (f * F₀ - A ^ 2) ^ 2) *
        (μ ^ 2 * gsq / r ^ 2 + ((K - P * f / 2) * μ) ^ 2) := by
  subst hg2
  subst hf
  have hr2 : r ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem decomp_2d {a1 a2 b1 b2 c1 c2 Gr Gz l S0 : ℝ} (hl : l ≠ 0) (hH : 0 < Gr ^ 2 + Gz ^ 2)
    (hb1 : b1 = -l * Gz) (hb2 : b2 = l * Gr) (hS : S0 ^ 2 = b1 ^ 2 + b2 ^ 2) :
    -(a1 * c1 + a2 * c2) + (a1 * b1 + a2 * b2) * (b1 * c1 + b2 * c2) / S0 ^ 2 =
        -((Gr * a1 + Gz * a2) / (Gr ^ 2 + Gz ^ 2)) * (Gr * c1 + Gz * c2) ∧
      a1 - (a1 * b1 + a2 * b2) / S0 ^ 2 * b1 - (Gr * a1 + Gz * a2) / (Gr ^ 2 + Gz ^ 2) * Gr = 0 ∧
      a2 - (a1 * b1 + a2 * b2) / S0 ^ 2 * b2 - (Gr * a1 + Gz * a2) / (Gr ^ 2 + Gz ^ 2) * Gz = 0 := by
  rw [hS, hb1, hb2]
  have hH' : Gr ^ 2 + Gz ^ 2 ≠ 0 := hH.ne'
  have hH'' : Gz ^ 2 + Gr ^ 2 ≠ 0 := by rw [add_comm]; exact hH'
  have h2 : (-l * Gz) ^ 2 + (l * Gr) ^ 2 ≠ 0 := by
    have : (-l * Gz) ^ 2 + (l * Gr) ^ 2 = l ^ 2 * (Gr ^ 2 + Gz ^ 2) := by ring
    rw [this]; positivity
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring


/-- The algebra in the first variation: `F' - Q' = w (X ω - ℓk ω) S` from the decomposition of
`∂_t c` and the curvature identity. -/
theorem fv_algebra {o1 o2 Ω0 DG a1 a2 b1 b2 c1 c2 m1 m2 S0 w H lk : ℝ} (hS0 : 0 < S0)
    (hH : H ≠ 0)
    (hE1 : o1 = (a1 * b1 + a2 * b2) / S0 ^ 2 * o2 + w / H * DG)
    (hdec : -(a1 * c1 + a2 * c2) + (a1 * b1 + a2 * b2) * (b1 * c1 + b2 * c2) / S0 ^ 2 =
      -(w / H) * (H * lk * S0 ^ 2)) :
    o2 * (a1 * b1 + a2 * b2) / S0 +
        Ω0 * ((m1 * b1 + a1 * c1 + m2 * b2 + a2 * c2) / S0 -
          (a1 * b1 + a2 * b2) * (b1 * c1 + b2 * c2) / S0 ^ 3) =
      o1 * S0 + Ω0 * (b1 * m1 + b2 * m2) / S0 - w * ((DG / H - Ω0 * lk) * S0) := by
  have hS0' : S0 ≠ 0 := hS0.ne'
  have key : (o1 * S0 + Ω0 * (b1 * m1 + b2 * m2) / S0 - w * ((DG / H - Ω0 * lk) * S0)) -
      (o2 * (a1 * b1 + a2 * b2) / S0 +
        Ω0 * ((m1 * b1 + a1 * c1 + m2 * b2 + a2 * c2) / S0 -
          (a1 * b1 + a2 * b2) * (b1 * c1 + b2 * c2) / S0 ^ 3)) =
      S0 * (o1 - ((a1 * b1 + a2 * b2) / S0 ^ 2 * o2 + w / H * DG)) +
        Ω0 / S0 * ((-(a1 * c1 + a2 * c2) + (a1 * b1 + a2 * b2) * (b1 * c1 + b2 * c2) / S0 ^ 2) -
          (-(w / H) * (H * lk * S0 ^ 2))) := by
    field_simp
    ring
  have h1 : o1 - ((a1 * b1 + a2 * b2) / S0 ^ 2 * o2 + w / H * DG) = 0 := by rw [hE1]; ring
  have h2 : (-(a1 * c1 + a2 * c2) + (a1 * b1 + a2 * b2) * (b1 * c1 + b2 * c2) / S0 ^ 2) -
      (-(w / H) * (H * lk * S0 ^ 2)) = 0 := by rw [hdec]; ring
  rw [h1, h2, mul_zero, mul_zero, add_zero] at key
  exact (sub_eq_zero.1 key).symm

/-- The curvature identity on the meridian loop in the variables of the plane (`f = ρ²`,
`g² = cubic`). -/
theorem curv_point {ρ μ g P K F₀ A : ℝ} (hρ : 0 < ρ) (hH : ρ ^ 2 * F₀ - A ^ 2 ≠ 0)
    (hg2 : g ^ 2 = ρ ^ 2 * F₀ - A ^ 2 - ρ ^ 2 * (K - P * ρ ^ 2 / 2) ^ 2) :
    ρ * (K - P * ρ ^ 2 / 2) * ((μ * (μ * (F₀ - (K - P * ρ ^ 2 / 2) ^ 2 +
        ρ ^ 2 * P * (K - P * ρ ^ 2 / 2))) * ρ - μ * g * (2 * μ * g / (2 * ρ))) / ρ ^ 2) +
        g * (μ ^ 2 * P * g) =
      ((ρ * (K - P * ρ ^ 2 / 2)) ^ 2 + g ^ 2) *
        (P * ρ ^ 2 / (ρ ^ 2 * F₀ - A ^ 2) +
          A ^ 2 * (K - P * ρ ^ 2 / 2) / (ρ ^ 2 * F₀ - A ^ 2) ^ 2) *
        ((μ * g / ρ) ^ 2 + (-(K - P * ρ ^ 2 / 2) * μ) ^ 2) := by
  have hci := curv_identity (r := ρ) (f := ρ ^ 2) (gsq := g ^ 2) (μ := μ) (F₀ := F₀) (A := A)
    (K := K) (P := P) hρ rfl hH hg2
  have hHq : (ρ * (K - P * ρ ^ 2 / 2)) ^ 2 + g ^ 2 = ρ ^ 2 * F₀ - A ^ 2 := by rw [hg2]; ring
  rw [hHq]
  have hρ0 : ρ ≠ 0 := hρ.ne'
  linear_combination (norm := skip) hci
  field_simp
  ring

/-- `ρ ∘ Γ` with `Γ(t, ϑ) = X t (u₀ + ϑ k')`. -/
noncomputable def fvRho (X : ℝ → ℝ × ℝ → E3) (o e : E3) (u₀ k' : ℝ × ℝ) (q : ℝ × ℝ) : ℝ :=
  ‖rotationField o e (X q.1 (u₀ + q.2 • k'))‖

/-- `z ∘ Γ`, the height over the axis. -/
noncomputable def fvHeight (X : ℝ → ℝ × ℝ → E3) (o e : E3) (u₀ k' : ℝ × ℝ) (q : ℝ × ℝ) : ℝ :=
  inner ℝ (X q.1 (u₀ + q.2 • k') - o) e

/-- `ω ∘ Γ`. -/
noncomputable def fvOmega (B Z : E3 → E3) (X : ℝ → ℝ × ℝ → E3) (o e : E3) (u₀ k' : ℝ × ℝ)
    (q : ℝ × ℝ) : ℝ :=
  advanceDensity B Z o e (X q.1 (u₀ + q.2 • k'))

/-- The periodic function `Q = ω ⟨∂_t c, ∂_ϑ c⟩/|∂_ϑ c|` of first variation, `c = (ρ, z) ∘ Γ`. -/
noncomputable def fvQ (B Z : E3 → E3) (X : ℝ → ℝ × ℝ → E3) (o e : E3) (u₀ k' : ℝ × ℝ) (t₀ : ℝ)
    (ϑ : ℝ) : ℝ :=
  fvOmega B Z X o e u₀ k' (t₀, ϑ) *
    (fderiv ℝ (fvRho X o e u₀ k') (t₀, ϑ) (1, 0) * fderiv ℝ (fvRho X o e u₀ k') (t₀, ϑ) (0, 1) +
      fderiv ℝ (fvHeight X o e u₀ k') (t₀, ϑ) (1, 0) * fderiv ℝ (fvHeight X o e u₀ k') (t₀, ϑ) (0, 1)) /
    Real.sqrt (fderiv ℝ (fvRho X o e u₀ k') (t₀, ϑ) (0, 1) ^ 2 +
      fderiv ℝ (fvHeight X o e u₀ k') (t₀, ϑ) (0, 1) ^ 2)

/-- The integrand `(Xω - ℓk ω) |π_⊥ γ'|` of first variation on the join. -/
noncomputable def fvDensity (B Z : E3 → E3) (X : ℝ → ℝ × ℝ → E3) (o e : E3) (P A F₀ K : ℝ)
    (u₀ k' : ℝ × ℝ) (t₀ ϑ : ℝ) : ℝ :=
  (fderiv ℝ (advanceDensity B Z o e) (X t₀ (u₀ + ϑ • k'))
      (cross (B (X t₀ (u₀ + ϑ • k'))) (Z (X t₀ (u₀ + ϑ • k')))) /
      ‖cross (B (X t₀ (u₀ + ϑ • k'))) (Z (X t₀ (u₀ + ϑ • k')))‖ ^ 2 -
    advanceDensity B Z o e (X t₀ (u₀ + ϑ • k')) *
      (P * ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2 /
          (‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2 * F₀ - A ^ 2) +
        A ^ 2 * (K - P * ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2 / 2) /
          (‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2 * F₀ - A ^ 2) ^ 2)) *
    meridianSpeed o e (X t₀ (u₀ + ϑ • k')) (fderiv ℝ (X t₀) (u₀ + ϑ • k') k')

/-- Smoothness and partial derivatives of `Γ`, `ρ ∘ Γ`, `z ∘ Γ` at `(t, ϑ)` with `t ∈ I`. -/
private theorem fv_partials (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀) (u₀ k' : ℝ × ℝ) {t ϑ : ℝ} (ht : t ∈ I) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => X q.1 (u₀ + q.2 • k')) (t, ϑ) ∧
    fderiv ℝ (fun q : ℝ × ℝ => X q.1 (u₀ + q.2 • k')) (t, ϑ) (0, 1) =
      fderiv ℝ (X t) (u₀ + ϑ • k') k' ∧
    fderiv ℝ (fun q : ℝ × ℝ => X q.1 (u₀ + q.2 • k')) (t, ϑ) (1, 0) =
      fderiv ℝ (Function.uncurry X) (t, u₀ + ϑ • k') (1, 0) ∧
    ContDiffAt ℝ 2 (fvHeight X o e u₀ k') (t, ϑ) ∧
    (∀ v, fderiv ℝ (fvHeight X o e u₀ k') (t, ϑ) v =
      inner ℝ (fderiv ℝ (fun q : ℝ × ℝ => X q.1 (u₀ + q.2 • k')) (t, ϑ) v) e) ∧
    (rotationField o e (X t (u₀ + ϑ • k')) ≠ 0 →
      ContDiffAt ℝ 2 (fvRho X o e u₀ k') (t, ϑ) ∧
      ∀ v, fderiv ℝ (fvRho X o e u₀ k') (t, ϑ) v =
        inner ℝ (QS.IsodynamicJoin.rperp o e (X t (u₀ + ϑ • k')))
          (fderiv ℝ (fun q : ℝ × ℝ => X q.1 (u₀ + q.2 • k')) (t, ϑ) v) /
          ‖rotationField o e (X t (u₀ + ϑ • k'))‖) := by
  have hI : IsOpen I := hset.band.label.interval_open
  have hfam := hset.translation.family
  have he : ‖e‖ = 1 := hset.unit
  have hg : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.1, u₀ + q.2 • k')) :=
    contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.smul contDiff_const))
  have hΓ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => X q.1 (u₀ + q.2 • k')) (t, ϑ) := by
    have h := (JointBoozer.family_contDiffAt hI hfam ht (u₀ + ϑ • k')).comp (t, ϑ) hg.contDiffAt
    exact h
  have hΓd : DifferentiableAt ℝ (fun q : ℝ × ℝ => X q.1 (u₀ + q.2 • k')) (t, ϑ) :=
    hΓ.differentiableAt (by simp)
  have hθ : HasDerivAt (fun ϑ : ℝ => (t, ϑ)) ((0 : ℝ), (1 : ℝ)) ϑ :=
    (hasDerivAt_const ϑ t).prodMk (hasDerivAt_id ϑ)
  have htt : HasDerivAt (fun t : ℝ => (t, ϑ)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t ϑ)
  have h01 : fderiv ℝ (fun q : ℝ × ℝ => X q.1 (u₀ + q.2 • k')) (t, ϑ) (0, 1) =
      fderiv ℝ (X t) (u₀ + ϑ • k') k' := by
    have h1 : HasDerivAt (fun ϑ => X t (u₀ + ϑ • k'))
        (fderiv ℝ (fun q : ℝ × ℝ => X q.1 (u₀ + q.2 • k')) (t, ϑ) (0, 1)) ϑ :=
      hΓd.hasFDerivAt.comp_hasDerivAt ϑ hθ
    have hX : HasFDerivAt (X t) (fderiv ℝ (X t) (u₀ + ϑ • k')) (u₀ + ϑ • k') :=
      (((hfam.chart t ht).contDiff.differentiable one_ne_zero) _).hasFDerivAt
    have hl : HasDerivAt (fun ϑ : ℝ => u₀ + ϑ • k') k' ϑ := by
      simpa using ((hasDerivAt_id ϑ).smul_const k').const_add u₀
    exact h1.unique (hX.comp_hasDerivAt ϑ hl)
  have h10 : fderiv ℝ (fun q : ℝ × ℝ => X q.1 (u₀ + q.2 • k')) (t, ϑ) (1, 0) =
      fderiv ℝ (Function.uncurry X) (t, u₀ + ϑ • k') (1, 0) := by
    have h1 : HasDerivAt (fun t => X t (u₀ + ϑ • k'))
        (fderiv ℝ (fun q : ℝ × ℝ => X q.1 (u₀ + q.2 • k')) (t, ϑ) (1, 0)) t := by
      have h := hΓd.hasFDerivAt.comp_hasDerivAt t htt
      exact h
    have hU : DifferentiableAt ℝ (Function.uncurry X) (t, u₀ + ϑ • k') :=
      (JointBoozer.family_contDiffAt hI hfam ht (u₀ + ϑ • k')).differentiableAt (by simp)
    have hpair : HasDerivAt (fun t : ℝ => (t, u₀ + ϑ • k')) ((1 : ℝ), (0 : ℝ × ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
    have h2 : HasDerivAt (fun t => X t (u₀ + ϑ • k'))
        (fderiv ℝ (Function.uncurry X) (t, u₀ + ϑ • k') (1, 0)) t := by
      have h := hU.hasFDerivAt.comp_hasDerivAt t hpair
      exact h
    exact h1.unique h2
  have hzf : fvHeight X o e u₀ k' = fun q : ℝ × ℝ => inner ℝ (X q.1 (u₀ + q.2 • k') - o) e := rfl
  have hz : ContDiffAt ℝ 2 (fvHeight X o e u₀ k') (t, ϑ) := by
    rw [hzf]
    exact ((hΓ.sub contDiffAt_const).inner ℝ contDiffAt_const).of_le (by simp)
  have hzd : ∀ v, fderiv ℝ (fvHeight X o e u₀ k') (t, ϑ) v =
      inner ℝ (fderiv ℝ (fun q : ℝ × ℝ => X q.1 (u₀ + q.2 • k')) (t, ϑ) v) e := by
    intro v
    rw [hzf]
    have h := ((hΓd.hasFDerivAt.sub_const o).inner ℝ (hasFDerivAt_const e (t, ϑ)))
    rw [h.fderiv]
    simp
  refine ⟨hΓ, h01, h10, hz, hzd, fun hR => ?_⟩
  have hρf : fvRho X o e u₀ k' = (fun y => ‖rotationField o e y‖) ∘
      (fun q : ℝ × ℝ => X q.1 (u₀ + q.2 • k')) := rfl
  have hρs : ContDiffAt ℝ ∞ (fun y => ‖rotationField o e y‖) (X t (u₀ + ϑ • k')) :=
    (QS.contDiff_rotationField o e).contDiffAt.norm ℝ hR
  refine ⟨?_, fun v => ?_⟩
  · rw [hρf]
    exact (hρs.comp (t, ϑ) hΓ).of_le (by simp)
  · rw [hρf, fderiv_comp (t, ϑ) (hρs.differentiableAt (by simp)) hΓd,
      ContinuousLinearMap.comp_apply]
    exact QS.IsodynamicJoin.fderiv_rho_apply he hR _

/-- The `ϑ`-partials of `ρ ∘ Γ` and `z ∘ Γ` along the loop at `t₀`: `μ g/ρ` and `-μ U`. -/
theorem fv_loop_partials (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀) (u₀ k' : ℝ × ℝ) (μ K P : ℝ)
    (f g : ℝ → ℝ) (hfdef : ∀ ϑ : ℝ, f ϑ = ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2)
    (hR : ∀ ϑ : ℝ, rotationField o e (X t₀ (u₀ + ϑ • k')) ≠ 0)
    (hfd : ∀ ϑ : ℝ, HasDerivAt f (2 * μ * g ϑ) ϑ)
    (hzd : ∀ ϑ : ℝ, HasDerivAt (fun ϑ => inner ℝ (X t₀ (u₀ + ϑ • k') - o) e)
      (-(K - P * f ϑ / 2) * μ) ϑ) :
    (fun ϑ => fderiv ℝ (fvRho X o e u₀ k') (t₀, ϑ) (0, 1)) = (fun ϑ => μ * g ϑ / Real.sqrt (f ϑ)) ∧
    (fun ϑ => fderiv ℝ (fvHeight X o e u₀ k') (t₀, ϑ) (0, 1)) =
      (fun ϑ => -(K - P * f ϑ / 2) * μ) := by
  have ht₀ := hset.mem
  constructor
  · funext ϑ
    obtain ⟨-, -, -, -, -, hρ⟩ := fv_partials V B p s I X M N Φ Z o e t₀ hset u₀ k' (ϑ := ϑ) ht₀
    have hd := ((hρ (hR ϑ)).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt ϑ
      ((hasDerivAt_const ϑ t₀).prodMk (hasDerivAt_id ϑ))
    have hf0 : 0 < f ϑ := by rw [hfdef]; exact pow_pos (norm_pos_iff.2 (hR ϑ)) 2
    have hfun : (fvRho X o e u₀ k') ∘ (fun ϑ : ℝ => (t₀, ϑ)) = fun ϑ => Real.sqrt (f ϑ) := by
      funext ϑ'
      simp only [Function.comp_apply, fvRho, hfdef]
      rw [Real.sqrt_sq (norm_nonneg _)]
    rw [hfun] at hd
    have h2 := (hfd ϑ).sqrt hf0.ne'
    have := hd.unique h2
    rw [this]
    have hs := Real.sqrt_pos.2 hf0
    field_simp
  · funext ϑ
    obtain ⟨-, -, -, hz, -, -⟩ := fv_partials V B p s I X M N Φ Z o e t₀ hset u₀ k' (ϑ := ϑ) ht₀
    have hd := (hz.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt ϑ
      ((hasDerivAt_const ϑ t₀).prodMk (hasDerivAt_id ϑ))
    exact hd.unique (hzd ϑ)

/-- **First variation on the join, pointwise.** The `t`-derivative of
the integrand of `Θ` is `w (Xω - ℓk ω)|π_⊥ γ'| + ∂_ϑ Q`. -/
theorem fv_point (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e)
    (hjet : HasFluxStrengthJet B X t₀ 1)
    (w P A F₀ K : ℝ) (hw : w ≠ 0)
    (hS : ∀ y ∈ leaf V s t₀, 0 < ‖rotationField o e y‖ ∧
      cross (B y) (Z y) = w • gradient s y ∧
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y) ∧
      angularPairing B Z y = A ∧ strengthSq B y = F₀ ∧
      inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ∧
      inner ℝ (cross (B y) (Z y)) e ^ 2 =
        ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2 -
          ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2)
    (u₀ k' : ℝ × ℝ) (μ : ℝ) (hμ : μ ≠ 0) (f g : ℝ → ℝ)
    (hfdef : ∀ ϑ : ℝ, f ϑ = ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2)
    (hfd : ∀ ϑ : ℝ, HasDerivAt f (2 * μ * g ϑ) ϑ)
    (hgd : ∀ ϑ : ℝ, HasDerivAt g
      (μ * (F₀ - (K - P * f ϑ / 2) ^ 2 + f ϑ * P * (K - P * f ϑ / 2))) ϑ)
    (hgc : ∀ ϑ : ℝ, g ϑ ^ 2 = cubic F₀ A K P (f ϑ))
    (hgG : ∀ ϑ : ℝ, g ϑ = inner ℝ (cross (B (X t₀ (u₀ + ϑ • k'))) (Z (X t₀ (u₀ + ϑ • k')))) e)
    (hzd : ∀ ϑ : ℝ, HasDerivAt (fun ϑ => inner ℝ (X t₀ (u₀ + ϑ • k') - o) e)
      (-(K - P * f ϑ / 2) * μ) ϑ)
    (ϑ₀ : ℝ) :
    HasDerivAt (fvQ B Z X o e u₀ k' t₀)
      (deriv (fun t => advanceDensity B Z o e (X t (u₀ + ϑ₀ • k')) *
          meridianSpeed o e (X t (u₀ + ϑ₀ • k')) (fderiv ℝ (X t) (u₀ + ϑ₀ • k') k')) t₀ -
        w * fvDensity B Z X o e P A F₀ K u₀ k' t₀ ϑ₀) ϑ₀ := by
  have ht₀ : t₀ ∈ I := hset.mem
  have hI : IsOpen I := hset.band.label.interval_open
  have hV : IsOpen V := hset.band.label.isOpen
  have he : ‖e‖ = 1 := hset.unit
  have hfam := hset.translation.family
  have hch := hfam.chart t₀ ht₀
  have hmem : ∀ v, X t₀ v ∈ leaf V s t₀ := JointBoozer.chart_mem hch
  have hRall : ∀ ϑ : ℝ, rotationField o e (X t₀ (u₀ + ϑ • k')) ≠ 0 := fun ϑ =>
    norm_pos_iff.1 (hS _ (hmem _)).1
  have hyl : X t₀ (u₀ + ϑ₀ • k') ∈ leaf V s t₀ := hmem _
  obtain ⟨hρ, hGs, -, hAy, hFy, hK, -⟩ := hS _ hyl
  have hRne : rotationField o e (X t₀ (u₀ + ϑ₀ • k')) ≠ 0 := hRall ϑ₀
  obtain ⟨hZR, -⟩ := QS.IsodynamicJoin.rot_eq_on_join hset hknown _ hyl
  obtain ⟨hΓ, h01, h10, hz2, hzD, hρ'⟩ :=
    fv_partials V B p s I X M N Φ Z o e t₀ hset u₀ k' (ϑ := ϑ₀) ht₀
  obtain ⟨hρ2, hρD⟩ := hρ' hRne
  obtain ⟨hb1f, hb2f⟩ :=
    fv_loop_partials V B p s I X M N Φ Z o e t₀ hset u₀ k' μ K P f g hfdef hRall hfd hzd
  -- `ω` is differentiable at `y`
  have hB : ContDiffOn ℝ ∞ B V := hset.band.equilibrium.field_smooth
  have hZs : ContDiffOn ℝ ∞ Z V := hset.translation.action.generator_smooth
  have hBd : DifferentiableAt ℝ B (X t₀ (u₀ + ϑ₀ • k')) :=
    QS.IsodynamicJoin.diffAt_of_smooth hV hB hyl.1
  have hZd : DifferentiableAt ℝ Z (X t₀ (u₀ + ϑ₀ • k')) :=
    QS.IsodynamicJoin.diffAt_of_smooth hV hZs hyl.1
  have hGd : DifferentiableAt ℝ (fun y => cross (B y) (Z y)) (X t₀ (u₀ + ϑ₀ • k')) :=
    QS.ZeroMoment.differentiableAt_cross hBd hZd
  have hAsm : ContDiffOn ℝ ∞ (angularPairing B Z) V := by
    have : angularPairing B Z = fun y => inner ℝ (B y) (Z y) := rfl
    rw [this]; exact hB.inner ℝ hZs
  have hAd := QS.IsodynamicJoin.diffAt_of_smooth hV hAsm hyl.1
  have hGne : cross (B (X t₀ (u₀ + ϑ₀ • k'))) (Z (X t₀ (u₀ + ϑ₀ • k'))) ≠ 0 := by
    rw [hGs]; exact smul_ne_zero hw (hset.band.label.regular _ hyl.1)
  have hωd : DifferentiableAt ℝ (advanceDensity B Z o e) (X t₀ (u₀ + ϑ₀ • k')) := by
    have h : advanceDensity B Z o e = fun y => angularPairing B Z y *
        (‖rotationField o e y‖ * ‖cross (B y) (Z y)‖)⁻¹ := by
      funext y'; rw [advanceDensity, div_eq_mul_inv]
    rw [h]
    have hden : DifferentiableAt ℝ (fun y => ‖rotationField o e y‖ * ‖cross (B y) (Z y)‖)
        (X t₀ (u₀ + ϑ₀ • k')) :=
      (QS.IsodynamicJoin.differentiableAt_rho hRne).mul (hGd.norm ℝ hGne)
    exact hAd.mul (hden.inv (mul_pos hρ (norm_pos_iff.2 hGne)).ne')
  have hΓd : DifferentiableAt ℝ (fun q : ℝ × ℝ => X q.1 (u₀ + q.2 • k')) (t₀, ϑ₀) :=
    hΓ.differentiableAt (by simp)
  have hΩf : fvOmega B Z X o e u₀ k' =
      advanceDensity B Z o e ∘ (fun q : ℝ × ℝ => X q.1 (u₀ + q.2 • k')) := rfl
  have hΩ : DifferentiableAt ℝ (fvOmega B Z X o e u₀ k') (t₀, ϑ₀) := by
    rw [hΩf]; exact hωd.comp (t₀, ϑ₀) hΓd
  have hΩD : ∀ v, fderiv ℝ (fvOmega B Z X o e u₀ k') (t₀, ϑ₀) v =
      fderiv ℝ (advanceDensity B Z o e) (X t₀ (u₀ + ϑ₀ • k'))
        (fderiv ℝ (fun q : ℝ × ℝ => X q.1 (u₀ + q.2 • k')) (t₀, ϑ₀) v) := by
    intro v
    rw [hΩf, fderiv_comp (t₀, ϑ₀) hωd hΓd, ContinuousLinearMap.comp_apply]
  -- the values at `(t₀, ϑ₀)`
  set y := X t₀ (u₀ + ϑ₀ • k') with hy
  set Vv := fderiv ℝ (Function.uncurry X) (t₀, u₀ + ϑ₀ • k') (1, 0) with hVv
  set Wv := fderiv ℝ (X t₀) (u₀ + ϑ₀ • k') k' with hWv
  set G := cross (B y) (Z y) with hG
  set r := QS.IsodynamicJoin.rperp o e y with hr
  set ρ := ‖rotationField o e y‖ with hρdef
  set U := K - P * f ϑ₀ / 2 with hU
  have hf0 : f ϑ₀ = ρ ^ 2 := hfdef ϑ₀
  have hsf : Real.sqrt (f ϑ₀) = ρ := by rw [hf0, Real.sqrt_sq (norm_nonneg _)]
  have hUρ : U = K - P * ρ ^ 2 / 2 := by rw [hU, hf0]
  have ha1 : fderiv ℝ (fvRho X o e u₀ k') (t₀, ϑ₀) (1, 0) = inner ℝ r Vv / ρ := by
    rw [hρD, h10]
  have ha2 : fderiv ℝ (fvHeight X o e u₀ k') (t₀, ϑ₀) (1, 0) = inner ℝ Vv e := by
    rw [hzD, h10]
  have hb1 : fderiv ℝ (fvRho X o e u₀ k') (t₀, ϑ₀) (0, 1) = μ * g ϑ₀ / ρ := by
    rw [congrFun hb1f ϑ₀, hsf]
  have hb1' : fderiv ℝ (fvRho X o e u₀ k') (t₀, ϑ₀) (0, 1) = inner ℝ r Wv / ρ := by
    rw [hρD, h01]
  have hb2 : fderiv ℝ (fvHeight X o e u₀ k') (t₀, ϑ₀) (0, 1) = -U * μ := congrFun hb2f ϑ₀
  have hb2' : fderiv ℝ (fvHeight X o e u₀ k') (t₀, ϑ₀) (0, 1) = inner ℝ Wv e := by
    rw [hzD, h01]
  have ho1 : fderiv ℝ (fvOmega B Z X o e u₀ k') (t₀, ϑ₀) (1, 0) =
      fderiv ℝ (advanceDensity B Z o e) y Vv := by rw [hΩD, h10]
  have ho2 : fderiv ℝ (fvOmega B Z X o e u₀ k') (t₀, ϑ₀) (0, 1) =
      fderiv ℝ (advanceDensity B Z o e) y Wv := by rw [hΩD, h01]
  -- second `ϑ`-partials
  have hc1 : fderiv ℝ (fderiv ℝ (fvRho X o e u₀ k')) (t₀, ϑ₀) (0, 1) (0, 1) =
      (μ * (μ * (F₀ - U ^ 2 + f ϑ₀ * P * U)) * Real.sqrt (f ϑ₀) -
        μ * g ϑ₀ * (2 * μ * g ϑ₀ / (2 * Real.sqrt (f ϑ₀)))) / Real.sqrt (f ϑ₀) ^ 2 := by
    have h := (mixed_partials hρ2).2.2
    rw [hb1f] at h
    have hfp : 0 < f ϑ₀ := by rw [hf0]; positivity
    exact h.unique (((hgd ϑ₀).const_mul μ).div ((hfd ϑ₀).sqrt hfp.ne')
      (Real.sqrt_pos.2 hfp).ne')
  have hc2 : fderiv ℝ (fderiv ℝ (fvHeight X o e u₀ k')) (t₀, ϑ₀) (0, 1) (0, 1) =
      μ ^ 2 * P * g ϑ₀ := by
    have h := (mixed_partials hz2).2.2
    rw [hb2f] at h
    have h2 : HasDerivAt (fun ϑ => -(K - P * f ϑ / 2) * μ) (μ ^ 2 * P * g ϑ₀) ϑ₀ := by
      have := (((hfd ϑ₀).const_mul (P / 2)).const_sub K).neg.mul_const μ
      have e1 : (fun ϑ => -(K - P * f ϑ / 2) * μ) = (fun ϑ => -(K - P / 2 * f ϑ) * μ) := by
        funext ϑ; ring
      rw [e1]
      exact this.congr_deriv (by ring)
    exact h.unique h2

  -- `⟨G, R⟩ = 0`, `⟨r⊥, G⟩ = ρ² U`, `⟨G, e⟩ = g`
  have hGR : inner ℝ G (rotationField o e y) = 0 := by
    show inner ℝ (cross (B y) (Z y)) (rotationField o e y) = 0
    rw [hZR]; exact inner_cross_self_right _ _
  have hrG : inner ℝ r G = ρ ^ 2 * (K - P * f ϑ₀ / 2) := by
    have h1 : inner ℝ r G / ρ = ρ * (K - P * f ϑ₀ / 2) := by
      rw [← QS.IsodynamicJoin.fderiv_rho_apply he hRne G, fderiv_eq_inner_gradient, real_inner_comm,
        hK, hf0]
    have hρ0 : ρ ≠ 0 := hρ.ne'
    field_simp at h1
    linear_combination h1 / 2
  have hGe : inner ℝ G e = g ϑ₀ := (hgG ϑ₀).symm
  -- `α = w/G`: `ρ U a₁ + g a₂ = w`
  have hα : ρ * (K - P * f ϑ₀ / 2) * (inner ℝ r Vv / ρ) + g ϑ₀ * inner ℝ Vv e = w := by
    have hw' : inner ℝ G Vv = w := (leaf_alpha hset (fun y hy => (hS y hy).2.1) (u₀ + ϑ₀ • k')).2
    have hfr := join_frame_expand he hRne G Vv
    rw [hw', hGR, hGe, hrG, ← hr, ← hρdef] at hfr
    rw [hfr]
    have hρ0 : ρ ≠ 0 := hρ.ne'
    field_simp
    ring
  -- Lagrange: `|G|² = x F₀ - A² = (ρU)² + g²`
  have hH : ‖G‖ ^ 2 = ρ ^ 2 * F₀ - A ^ 2 := by
    show ‖cross (B y) (Z y)‖ ^ 2 = ρ ^ 2 * F₀ - A ^ 2
    rw [norm_cross_sq_eq, hZR, ← hFy, ← hAy, ← hZR]
    simp only [strengthSq, angularPairing]
    rw [hZR, ← hρdef]
    ring
  have hHpos : 0 < ρ ^ 2 * F₀ - A ^ 2 := by rw [← hH]; exact pow_pos (norm_pos_iff.2 hGne) 2
  have hH2 : (ρ * (K - P * f ϑ₀ / 2)) ^ 2 + g ϑ₀ ^ 2 = ρ ^ 2 * F₀ - A ^ 2 := by
    rw [hgc, cubic_eq, hf0]; ring
  -- the `ϑ`-speed
  set S0 := Real.sqrt ((μ * g ϑ₀ / ρ) ^ 2 + (-(K - P * f ϑ₀ / 2) * μ) ^ 2) with hS0
  have hSsum : 0 < (μ * g ϑ₀ / ρ) ^ 2 + (-(K - P * f ϑ₀ / 2) * μ) ^ 2 := by
    have : (μ * g ϑ₀ / ρ) ^ 2 + (-(K - P * f ϑ₀ / 2) * μ) ^ 2 =
        μ ^ 2 * ((ρ * (K - P * f ϑ₀ / 2)) ^ 2 + g ϑ₀ ^ 2) / ρ ^ 2 := by
      field_simp; ring
    rw [this, hH2]; positivity
  have hS0p : 0 < S0 := Real.sqrt_pos.2 hSsum
  have hS0sq : S0 ^ 2 = (μ * g ϑ₀ / ρ) ^ 2 + (-(K - P * f ϑ₀ / 2) * μ) ^ 2 := Real.sq_sqrt hSsum.le
  -- the decomposition of `∂_t c` in the plane
  have hl : -μ / ρ ≠ 0 := div_ne_zero (neg_ne_zero.2 hμ) hρ.ne'
  have hHp' : 0 < (ρ * (K - P * f ϑ₀ / 2)) ^ 2 + g ϑ₀ ^ 2 := by rw [hH2]; exact hHpos
  obtain ⟨hd1, hd2, hd3⟩ := decomp_2d (a1 := inner ℝ r Vv / ρ) (a2 := inner ℝ Vv e)
    (c1 := (μ * (μ * (F₀ - (K - P * f ϑ₀ / 2) ^ 2 + f ϑ₀ * P * (K - P * f ϑ₀ / 2))) *
        Real.sqrt (f ϑ₀) - μ * g ϑ₀ * (2 * μ * g ϑ₀ / (2 * Real.sqrt (f ϑ₀)))) /
        Real.sqrt (f ϑ₀) ^ 2) (c2 := μ ^ 2 * P * g ϑ₀)
    (b1 := μ * g ϑ₀ / ρ) (b2 := -(K - P * f ϑ₀ / 2) * μ)
    (Gr := ρ * (K - P * f ϑ₀ / 2)) (Gz := g ϑ₀) (l := -μ / ρ) (S0 := S0) hl hHp'
    (by field_simp) (by field_simp) hS0sq
  rw [hα] at hd1 hd2 hd3
  -- `Dω(∂_t γ) = β̃ Dω(γ') + (w/G²) Dω(G)` since the rest is along `R` (`leaf_Romega`)
  set β := (inner ℝ r Vv / ρ * (μ * g ϑ₀ / ρ) + inner ℝ Vv e * (-(K - P * f ϑ₀ / 2) * μ)) /
    S0 ^ 2 with hβ
  set Hq := (ρ * (K - P * f ϑ₀ / 2)) ^ 2 + g ϑ₀ ^ 2 with hHq
  have hWr : inner ℝ Wv r = μ * g ϑ₀ := by
    have h := hb1'.symm.trans hb1
    have hρ0 : ρ ≠ 0 := hρ.ne'
    rw [real_inner_comm]
    field_simp at h
    linear_combination h
  have hWe : inner ℝ Wv e = -(K - P * f ϑ₀ / 2) * μ := hb2'.symm.trans hb2
  have hE1 : fderiv ℝ (advanceDensity B Z o e) y Vv =
      β * fderiv ℝ (advanceDensity B Z o e) y Wv + w / Hq * fderiv ℝ (advanceDensity B Z o e) y G := by
    set Yv := Vv - β • Wv - (w / Hq) • G with hYv
    have hYe : inner ℝ Yv e = 0 := by
      rw [hYv, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, hWe, hGe]
      simp only [RCLike.conj_to_real]
      linear_combination hd3
    have hYr : inner ℝ Yv r = 0 := by
      rw [hYv, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, hWr,
        real_inner_comm r G, hrG, real_inner_comm r Vv]
      simp only [RCLike.conj_to_real]
      have hρ0 : ρ ≠ 0 := hρ.ne'
      have h := hd2
      field_simp at h ⊢
      linear_combination h
    set c := inner ℝ Yv (rotationField o e y) / ρ ^ 2 with hc
    have hY0 : Yv - c • rotationField o e y = 0 := by
      have hRe : inner ℝ (rotationField o e y) e = 0 := (axis_frame (y - o) e he).2.1
      have hrR : inner ℝ r (rotationField o e y) = 0 := QS.IsodynamicJoin.inner_rperp_rot o e y
      have hρ0 : ρ ^ 2 ≠ 0 := by positivity
      apply eq_zero_of_frame he hRne
      · rw [inner_sub_left, inner_smul_left, hYe, hRe]; simp
      · show inner ℝ (Yv - c • rotationField o e y) r = 0
        rw [inner_sub_left, inner_smul_left, hYr, real_inner_comm, hrR]; simp
      · show inner ℝ (Yv - c • rotationField o e y) (rotationField o e y) = 0
        rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hc]
        simp only [RCLike.conj_to_real]
        field_simp
        ring
    have hYR : Yv = c • rotationField o e y := sub_eq_zero.1 hY0
    have hRω := leaf_Romega hset hknown hjet hw (fun y hy => (hS y hy).2.1)
      (fun y hy => (hS y hy).2.2.2.1) hyl hρ
    have h := congrArg (fderiv ℝ (advanceDensity B Z o e) y) hYR
    rw [map_smul, hRω, smul_zero, hYv, map_sub, map_sub, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul] at h
    linear_combination h

  -- The curvature identity at `ϑ₀`
  have hHne : ρ ^ 2 * F₀ - A ^ 2 ≠ 0 := hHpos.ne'
  have hHqne : Hq ≠ 0 := hHp'.ne'
  have hg2' : g ϑ₀ ^ 2 = ρ ^ 2 * F₀ - A ^ 2 - ρ ^ 2 * (K - P * ρ ^ 2 / 2) ^ 2 := by
    rw [hgc, cubic_eq, hf0]
  have hcurv : ρ * (K - P * f ϑ₀ / 2) *
      ((μ * (μ * (F₀ - (K - P * f ϑ₀ / 2) ^ 2 + f ϑ₀ * P * (K - P * f ϑ₀ / 2))) *
        Real.sqrt (f ϑ₀) - μ * g ϑ₀ * (2 * μ * g ϑ₀ / (2 * Real.sqrt (f ϑ₀)))) /
        Real.sqrt (f ϑ₀) ^ 2) + g ϑ₀ * (μ ^ 2 * P * g ϑ₀) =
      Hq * (P * ρ ^ 2 / (ρ ^ 2 * F₀ - A ^ 2) +
          A ^ 2 * (K - P * ρ ^ 2 / 2) / (ρ ^ 2 * F₀ - A ^ 2) ^ 2) * S0 ^ 2 := by
    rw [hHq, hS0sq, hsf, hf0]
    have h := curv_point (μ := μ) hρ hHne hg2'
    linear_combination h
  rw [hcurv] at hd1
  -- the first variation in the plane
  have hS0' : Real.sqrt (fderiv ℝ (fvRho X o e u₀ k') (t₀, ϑ₀) (0, 1) ^ 2 +
      fderiv ℝ (fvHeight X o e u₀ k') (t₀, ϑ₀) (0, 1) ^ 2) = S0 := by rw [hb1, hb2]
  have hSpos : 0 < fderiv ℝ (fvRho X o e u₀ k') (t₀, ϑ₀) (0, 1) ^ 2 +
      fderiv ℝ (fvHeight X o e u₀ k') (t₀, ϑ₀) (0, 1) ^ 2 := by rw [hb1, hb2]; exact hSsum
  obtain ⟨hF, hQ⟩ := fv_plane hΩ hρ2 hz2 hSpos
  have hcont : ContinuousAt (fun t => rotationField o e (X t (u₀ + ϑ₀ • k'))) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => X t (u₀ + ϑ₀ • k')) t₀ :=
      hΓ.continuousAt.comp (f := fun t : ℝ => (t, ϑ₀))
        (continuousAt_id.prodMk continuousAt_const)
    exact (QS.contDiff_rotationField o e).continuous.continuousAt.comp h1
  have hev : (fun t => advanceDensity B Z o e (X t (u₀ + ϑ₀ • k')) *
      meridianSpeed o e (X t (u₀ + ϑ₀ • k')) (fderiv ℝ (X t) (u₀ + ϑ₀ • k') k')) =ᶠ[nhds t₀]
      (fun t => fvOmega B Z X o e u₀ k' (t, ϑ₀) *
        Real.sqrt (fderiv ℝ (fvRho X o e u₀ k') (t, ϑ₀) (0, 1) ^ 2 +
          fderiv ℝ (fvHeight X o e u₀ k') (t, ϑ₀) (0, 1) ^ 2)) := by
    filter_upwards [hI.mem_nhds ht₀, hcont.eventually_ne hRne] with t ht hRt
    obtain ⟨-, h01t, -, -, hzDt, hρt⟩ :=
      fv_partials V B p s I X M N Φ Z o e t₀ hset u₀ k' (ϑ := ϑ₀) ht
    rw [hzDt, (hρt hRt).2, h01t, meridianSpeed_eq he hRt]
    rfl
  rw [(hF.congr_of_eventuallyEq hev).deriv]
  have hQ' : HasDerivAt (fvQ B Z X o e u₀ k' t₀) _ ϑ₀ := hQ
  refine hQ'.congr_deriv ?_
  have hms : meridianSpeed o e y Wv = S0 := by
    rw [meridianSpeed_eq he hRne]
    show Real.sqrt ((inner ℝ r Wv / ρ) ^ 2 + inner ℝ Wv e ^ 2) = S0
    rw [← hb1', ← hb2', hb1, hb2]
  have hDens : fvDensity B Z X o e P A F₀ K u₀ k' t₀ ϑ₀ =
      (fderiv ℝ (advanceDensity B Z o e) y G / Hq - fvOmega B Z X o e u₀ k' (t₀, ϑ₀) *
        (P * ρ ^ 2 / (ρ ^ 2 * F₀ - A ^ 2) +
          A ^ 2 * (K - P * ρ ^ 2 / 2) / (ρ ^ 2 * F₀ - A ^ 2) ^ 2)) * S0 := by
    show (fderiv ℝ (advanceDensity B Z o e) y G / ‖G‖ ^ 2 - advanceDensity B Z o e y *
        (P * ρ ^ 2 / (ρ ^ 2 * F₀ - A ^ 2) +
          A ^ 2 * (K - P * ρ ^ 2 / 2) / (ρ ^ 2 * F₀ - A ^ 2) ^ 2)) *
        meridianSpeed o e y Wv = _
    rw [hms, hH, hH2]
    rfl
  rw [hDens, hS0', ho1, ho2, ha1, ha2, hb1, hb2, hc1, hc2]
  exact fv_algebra hS0p hHqne hE1 hd1

/-- `X t` is `2π`-periodic along the loop direction `k' = (i, j)`. -/
theorem fv_periodic (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀) (u₀ : ℝ × ℝ) (i j : ℤ) {t : ℝ}
    (ht : t ∈ I) (ϑ : ℝ) :
    X t (u₀ + (ϑ + 2 * Real.pi) • ((i : ℝ), (j : ℝ))) = X t (u₀ + ϑ • ((i : ℝ), (j : ℝ))) := by
  have hch := hset.translation.family.chart t ht
  rw [hch.fibers]
  constructor
  · exact ⟨i, by simp; ring⟩
  · exact ⟨j, by simp; ring⟩

/-- The `β`-term of first variation is periodic: `Q(2π) = Q(0)`. -/
theorem fvQ_periodic (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀) (u₀ : ℝ × ℝ) (i j : ℤ) :
    fvQ B Z X o e u₀ ((i : ℝ), (j : ℝ)) t₀ (2 * Real.pi) =
      fvQ B Z X o e u₀ ((i : ℝ), (j : ℝ)) t₀ 0 := by
  set k' : ℝ × ℝ := ((i : ℝ), (j : ℝ)) with hk'
  have hI : IsOpen I := hset.band.label.interval_open
  have ht₀ : t₀ ∈ I := hset.mem
  have hd : ∀ φ : E3 → ℝ, fderiv ℝ (fun q : ℝ × ℝ => φ (X q.1 (u₀ + q.2 • k'))) (t₀, 2 * Real.pi) =
      fderiv ℝ (fun q : ℝ × ℝ => φ (X q.1 (u₀ + q.2 • k'))) (t₀, 0) := by
    intro φ
    have hsh : (fun q : ℝ × ℝ => φ (X (q + ((0 : ℝ), 2 * Real.pi)).1
        (u₀ + (q + ((0 : ℝ), 2 * Real.pi)).2 • k'))) =ᶠ[𝓝 (t₀, (0 : ℝ))]
        (fun q : ℝ × ℝ => φ (X q.1 (u₀ + q.2 • k'))) := by
      filter_upwards [(hI.preimage continuous_fst).mem_nhds ht₀] with q hq
      simp only [Prod.fst_add, Prod.snd_add, add_zero]
      rw [fv_periodic V B p s I X M N Φ Z o e t₀ hset u₀ i j hq q.2]
    rw [← hsh.fderiv_eq]
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun q : ℝ × ℝ => φ (X q.1 (u₀ + q.2 • k')))
      (x := ((t₀ : ℝ), (0 : ℝ))) ((0 : ℝ), 2 * Real.pi)
    simp only [Prod.mk_add_mk, add_zero, zero_add] at h2
    exact h2.symm
  have hR : fderiv ℝ (fvRho X o e u₀ k') (t₀, 2 * Real.pi) = fderiv ℝ (fvRho X o e u₀ k') (t₀, 0) :=
    hd (fun y => ‖rotationField o e y‖)
  have hz : fderiv ℝ (fvHeight X o e u₀ k') (t₀, 2 * Real.pi) =
      fderiv ℝ (fvHeight X o e u₀ k') (t₀, 0) :=
    hd (fun y => inner ℝ (y - o) e)
  have hval : X t₀ (u₀ + (2 * Real.pi) • k') = X t₀ (u₀ + (0 : ℝ) • k') := by
    have h := fv_periodic V B p s I X M N Φ Z o e t₀ hset u₀ i j ht₀ 0
    rw [zero_add] at h
    exact h
  have hΩ : fvOmega B Z X o e u₀ k' (t₀, 2 * Real.pi) = fvOmega B Z X o e u₀ k' (t₀, 0) := by
    show advanceDensity B Z o e (X t₀ (u₀ + (2 * Real.pi) • k')) =
      advanceDensity B Z o e (X t₀ (u₀ + (0 : ℝ) • k'))
    rw [hval]
  unfold fvQ
  rw [hR, hz, hΩ]

/-- **Integrated first variation on the join.** The `t`-derivative of the integrand of `Θ` at
`t₀`, integrated over the loop, is `w ∫₀^{2π} (Xω - ℓk ω)(γ_{t₀}) |π_⊥ γ_{t₀}'| dϑ` with
`X = G/|G|²`, `G = B × Z` (`= ∇Ψ` on the join) and `ℓk = P x/G² + A² U/G⁴`, `U = K - P x/2`,
`G² = x F₀ - A²`, `x = ρ²` (F3). Proof in the meridian half-plane: pointwise
`∂_t(ω |π_⊥ γ'|) = ∂_ϑ Q + w (Xω - ℓk ω) |π_⊥ γ'|` (`fv_point`: `α = w/G` from `leaf_alpha`,
the `E`-term `0` from `leaf_Romega`, (F3) as `curv_point`), then the fundamental theorem of
calculus with `Q(2π) = Q(0)` (`fvQ_periodic`). Integrability: `advance_hasDerivAt_integral`
for the left side, continuity of `shearDensity x · |π_⊥ γ'|` (`leaf_Xomega`, `meridian_loop`)
for the right side. -/
theorem advance_first_variation_frame (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e)
    (hjet : HasFluxStrengthJet B X t₀ 1)
    (w P A F₀ K x₀ a b : ℝ) (hw : w ≠ 0) (hP : P ≠ 0) (hA : A ≠ 0) (hF₀ : 0 < F₀)
    (hS : ∀ y ∈ leaf V s t₀, 0 < ‖rotationField o e y‖ ∧
      cross (B y) (Z y) = w • gradient s y ∧
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y) ∧
      angularPairing B Z y = A ∧ strengthSq B y = F₀ ∧
      inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ∧
      inner ℝ (cross (B y) (Z y)) e ^ 2 =
        ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2 -
          ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2)
    (hx₀ : x₀ < 0) (ha : 0 < a) (hab : a < b)
    (hroots : ∀ r, cubic F₀ A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b)
    (himg : (fun y => ‖rotationField o e y‖ ^ 2) '' leaf V s t₀ = Set.Icc a b)
    (u₀ : ℝ × ℝ) (i j : ℤ) (hij : i * M - j * N = 1) :
    ∫ ϑ in (0 : ℝ)..(2 * Real.pi), deriv (fun t =>
        advanceDensity B Z o e (X t (u₀ + ϑ • ((i : ℝ), (j : ℝ)))) *
          meridianSpeed o e (X t (u₀ + ϑ • ((i : ℝ), (j : ℝ))))
            (fderiv ℝ (X t) (u₀ + ϑ • ((i : ℝ), (j : ℝ))) ((i : ℝ), (j : ℝ)))) t₀ =
      w * ∫ ϑ in (0 : ℝ)..(2 * Real.pi),
        (fderiv ℝ (advanceDensity B Z o e) (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ))))
            (cross (B (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ)))))
              (Z (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ)))))) /
            ‖cross (B (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ)))))
              (Z (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ)))))‖ ^ 2 -
          advanceDensity B Z o e (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ)))) *
            (P * ‖rotationField o e (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ))))‖ ^ 2 /
                (‖rotationField o e (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ))))‖ ^ 2 * F₀ - A ^ 2) +
              A ^ 2 * (K - P * ‖rotationField o e (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ))))‖ ^ 2 / 2) /
                (‖rotationField o e (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ))))‖ ^ 2 * F₀ - A ^ 2) ^ 2)) *
          meridianSpeed o e (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ))))
            (fderiv ℝ (X t₀) (u₀ + ϑ • ((i : ℝ), (j : ℝ))) ((i : ℝ), (j : ℝ))) := by
  set k' : ℝ × ℝ := ((i : ℝ), (j : ℝ)) with hk'
  have ht₀ := hset.mem
  have hch := hset.translation.family.chart t₀ ht₀
  have hmem : ∀ u, X t₀ u ∈ leaf V s t₀ := JointBoozer.chart_mem hch
  set f : ℝ → ℝ := fun ϑ => ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2 with hfdef
  obtain ⟨μ, hμ0, g, hfd, hgd, hgc, -, -, hsp, hgG, hzd, -⟩ := meridian_loop V B p s I X M N Φ Z
    o e t₀ hset hknown hjet w P A F₀ K x₀ a b hw hP hA hF₀ hS hx₀ ha hab hroots himg u₀ i j hij
    f (fun _ => rfl)
  have hA2 : A ^ 2 < a * F₀ := sq_lt_left hset hknown hw
    (fun y hy => ⟨(hS y hy).2.1, (hS y hy).2.2.2.1, (hS y hy).2.2.2.2.1⟩) hab.le himg
  have hfpos : ∀ ϑ, 0 < f ϑ := fun ϑ => pow_pos (hS _ (hmem _)).1 2
  have hfa : ∀ ϑ, a ≤ f ϑ := by
    intro ϑ
    have h := Set.mem_image_of_mem (fun y => ‖rotationField o e y‖ ^ 2) (hmem (u₀ + ϑ • k'))
    rw [himg] at h
    exact h.1
  have hGpos : ∀ ϑ, 0 < f ϑ * F₀ - A ^ 2 := fun ϑ => by nlinarith [hfa ϑ]
  -- the hypotheses of `advance_hasDerivAt_integral`
  have hgood : ∀ ϑ : ℝ, rotationField o e (X t₀ (u₀ + ϑ • k')) ≠ 0 ∧
      cross (B (X t₀ (u₀ + ϑ • k'))) (Z (X t₀ (u₀ + ϑ • k'))) ≠ 0 ∧
      0 < ‖fderiv ℝ (X t₀) (u₀ + ϑ • k') k'‖ ^ 2 * ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2 -
        inner ℝ (rotationField o e (X t₀ (u₀ + ϑ • k'))) (fderiv ℝ (X t₀) (u₀ + ϑ • k') k') ^ 2 := by
    intro ϑ
    have hy := hmem (u₀ + ϑ • k')
    obtain ⟨hρ, hG, -⟩ := hS _ hy
    refine ⟨norm_pos_iff.1 hρ, ?_, ?_⟩
    · rw [hG]; exact smul_ne_zero hw (hset.band.label.regular _ hy.1)
    · have hR2 : 0 < ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2 := pow_pos hρ 2
      have hpos : 0 < meridianSpeed o e (X t₀ (u₀ + ϑ • k')) (fderiv ℝ (X t₀) (u₀ + ϑ • k') k') := by
        rw [hsp ϑ]
        exact div_pos (mul_pos (abs_pos.2 hμ0) (Real.sqrt_pos.2 (hGpos ϑ))) (Real.sqrt_pos.2 hR2)
      unfold meridianSpeed at hpos
      have h2 := Real.sqrt_pos.1 hpos
      have : ‖fderiv ℝ (X t₀) (u₀ + ϑ • k') k'‖ ^ 2 *
            ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2 -
          inner ℝ (rotationField o e (X t₀ (u₀ + ϑ • k'))) (fderiv ℝ (X t₀) (u₀ + ϑ • k') k') ^ 2 =
          (‖fderiv ℝ (X t₀) (u₀ + ϑ • k') k'‖ ^ 2 -
            inner ℝ (rotationField o e (X t₀ (u₀ + ϑ • k'))) (fderiv ℝ (X t₀) (u₀ + ϑ • k') k') ^ 2 /
              ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2) *
            ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2 := by
        field_simp
      rw [this]
      exact mul_pos h2 hR2
  have hD := (advance_hasDerivAt_integral V B p s I X M N Φ Z o e t₀ hset u₀ k' hgood).2
  -- the first variation integrand is continuous (it is `shearDensity x · |π_⊥ γ'|`)
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun ϑ => (hfd ϑ).continuousAt
  have hC : Continuous (fun ϑ => fvDensity B Z X o e P A F₀ K u₀ k' t₀ ϑ) := by
    have heq : (fun ϑ => fvDensity B Z X o e P A F₀ K u₀ k' t₀ ϑ) = fun ϑ =>
        shearDensity F₀ (deriv (fun t => strengthSq B (X t 0)) t₀ / w) K P A
          (deriv (fun t => angularPairing B Z (X t 0)) t₀ / w) (f ϑ) *
          (|μ| * Real.sqrt (f ϑ * F₀ - A ^ 2) / Real.sqrt (f ϑ)) := by
      funext ϑ
      unfold fvDensity
      rw [leaf_Xomega hset hknown hjet hw hA hS (hmem _), hsp ϑ]
    rw [heq]
    have h1 : Continuous fun ϑ => Real.sqrt (f ϑ) := hfc.sqrt
    have h2 : Continuous fun ϑ => Real.sqrt (f ϑ * F₀ - A ^ 2) :=
      ((hfc.mul continuous_const).sub continuous_const).sqrt
    have hN : Continuous fun ϑ => shearNumerator F₀ (deriv (fun t => strengthSq B (X t 0)) t₀ / w)
        K P A (deriv (fun t => angularPairing B Z (X t 0)) t₀ / w) (f ϑ) := by
      unfold shearNumerator; fun_prop
    unfold shearDensity
    exact ((h1.mul hN).div (h2.pow 5)
      (fun ϑ => pow_ne_zero 5 (Real.sqrt_pos.2 (hGpos ϑ)).ne')).mul
      ((continuous_const.mul h2).div h1 (fun ϑ => (Real.sqrt_pos.2 (hfpos ϑ)).ne'))
  have hCi := (hC.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)).const_mul w
  -- First variation pointwise, then the fundamental theorem and periodicity of `Q`
  have hpt := fun ϑ => fv_point V B p s I X M N Φ Z o e t₀ hset hknown hjet w P A F₀ K hw hS u₀ k'
    μ hμ0 f g (fun _ => rfl) hfd hgd hgc hgG hzd ϑ
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ϑ _ => hpt ϑ) (hD.sub hCi)
  rw [fvQ_periodic V B p s I X M N Φ Z o e t₀ hset u₀ i j, sub_self,
    intervalIntegral.integral_sub hD hCi, intervalIntegral.integral_const_mul] at hFTC
  exact sub_eq_zero.1 hFTC

/-- **First variation on the join in `x`.** The `t`-derivative of the integrand of `Θ` at `t₀`,
integrated over the loop. Write `Ψ = τ ∘ s` with `τ' = w`, `G = |∇Ψ|`, `N = ∇Ψ/G`,
`X = ∇Ψ/G²`, `ℓ = 1/G`, `T = E × N`, `k = ⟨D_T T, N⟩`; on the join `∇Ψ = B × Z`. The first
variation (with `λ = τ`; `∂_t γ = αN + βT + εE`, `α = w/G`, the `β`-term a `ϑ`-derivative of a
periodic function, the `E`-term `0` since `R ω = 0` on the join) gives
`w ∫₀^{2π} (Xω - ℓkω)(γ_{t₀}) |π_⊥ γ_{t₀}'| dϑ`. On the join from the geometry, continuity and
the flux jet of order one: `X x = 2xU/G²`, `X(G²) = F₀ X x + x Φ₁ - 2 A A₁`,
`ℓk = P x/G² + A² U/G⁴` with `U = K - P x/2`, `G² = x F₀ - A²`, `X F = Φ₁`, `X ⟨B, Z⟩ = A₁`.
Algebra (`field_simp; ring`) turns `Xω - ℓkω` into `shearDensity` of `x`. -/
theorem advance_first_variation (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e)
    (hjet : HasFluxStrengthJet B X t₀ 1)
    (w P A F₀ K x₀ a b : ℝ) (hw : w ≠ 0) (hP : P ≠ 0) (hA : A ≠ 0) (hF₀ : 0 < F₀)
    (hS : ∀ y ∈ leaf V s t₀, 0 < ‖rotationField o e y‖ ∧
      cross (B y) (Z y) = w • gradient s y ∧
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y) ∧
      angularPairing B Z y = A ∧ strengthSq B y = F₀ ∧
      inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ∧
      inner ℝ (cross (B y) (Z y)) e ^ 2 =
        ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2 -
          ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2)
    (hx₀ : x₀ < 0) (ha : 0 < a) (hab : a < b)
    (hroots : ∀ r, cubic F₀ A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b)
    (himg : (fun y => ‖rotationField o e y‖ ^ 2) '' leaf V s t₀ = Set.Icc a b)
    (u₀ : ℝ × ℝ) (i j : ℤ) (hij : i * M - j * N = 1) :
    ∫ ϑ in (0 : ℝ)..(2 * Real.pi), deriv (fun t =>
        advanceDensity B Z o e (X t (u₀ + ϑ • ((i : ℝ), (j : ℝ)))) *
          meridianSpeed o e (X t (u₀ + ϑ • ((i : ℝ), (j : ℝ))))
            (fderiv ℝ (X t) (u₀ + ϑ • ((i : ℝ), (j : ℝ))) ((i : ℝ), (j : ℝ)))) t₀ =
      w * ∫ ϑ in (0 : ℝ)..(2 * Real.pi),
        shearDensity F₀ (deriv (fun t => strengthSq B (X t 0)) t₀ / w) K P A
            (deriv (fun t => angularPairing B Z (X t 0)) t₀ / w)
            (‖rotationField o e (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ))))‖ ^ 2) *
          meridianSpeed o e (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ))))
            (fderiv ℝ (X t₀) (u₀ + ϑ • ((i : ℝ), (j : ℝ))) ((i : ℝ), (j : ℝ))) := by
  rw [advance_first_variation_frame V B p s I X M N Φ Z o e t₀ hset hknown hjet w P A F₀ K x₀ a b
    hw hP hA hF₀ hS hx₀ ha hab hroots himg u₀ i j hij]
  congr 1
  apply intervalIntegral.integral_congr
  intro ϑ _
  have hy := QS.IsodynamicJoin.chart_mem (hset.translation.family.chart t₀ hset.mem)
    (u₀ + ϑ • ((i : ℝ), (j : ℝ)))
  simp only
  rw [leaf_Xomega hset hknown hjet hw hA hS hy]

/-- **First variation of the advance at the join**: `advance_hasDerivAt_integral` (differentiation
under the integral; `ρ`, `|B × Z| = |w| |∇s|` and `|π_⊥ γ'| = |μ| √(x F₀ - A²)/√x` do not
vanish along `γ_{t₀}`) and `advance_first_variation`. -/
theorem advance_hasDerivAt_density (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e)
    (hjet : HasFluxStrengthJet B X t₀ 1)
    (w P A F₀ K x₀ a b : ℝ) (hw : w ≠ 0) (hP : P ≠ 0) (hA : A ≠ 0) (hF₀ : 0 < F₀)
    (hS : ∀ y ∈ leaf V s t₀, 0 < ‖rotationField o e y‖ ∧
      cross (B y) (Z y) = w • gradient s y ∧
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y) ∧
      angularPairing B Z y = A ∧ strengthSq B y = F₀ ∧
      inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ∧
      inner ℝ (cross (B y) (Z y)) e ^ 2 =
        ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2 -
          ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2)
    (hx₀ : x₀ < 0) (ha : 0 < a) (hab : a < b)
    (hroots : ∀ r, cubic F₀ A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b)
    (himg : (fun y => ‖rotationField o e y‖ ^ 2) '' leaf V s t₀ = Set.Icc a b)
    (u₀ : ℝ × ℝ) (i j : ℤ) (hij : i * M - j * N = 1) :
    HasDerivAt (advance B Z X o e u₀ ((i : ℝ), (j : ℝ)))
      (w * ∫ ϑ in (0 : ℝ)..(2 * Real.pi),
        shearDensity F₀ (deriv (fun t => strengthSq B (X t 0)) t₀ / w) K P A
            (deriv (fun t => angularPairing B Z (X t 0)) t₀ / w)
            (‖rotationField o e (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ))))‖ ^ 2) *
          meridianSpeed o e (X t₀ (u₀ + ϑ • ((i : ℝ), (j : ℝ))))
            (fderiv ℝ (X t₀) (u₀ + ϑ • ((i : ℝ), (j : ℝ))) ((i : ℝ), (j : ℝ)))) t₀ := by
  set k' : ℝ × ℝ := ((i : ℝ), (j : ℝ)) with hk'
  have ht₀ := hset.mem
  have hch := hset.translation.family.chart t₀ ht₀
  have hmem : ∀ u, X t₀ u ∈ leaf V s t₀ := JointBoozer.chart_mem hch
  obtain ⟨μ, hμ0, g, -, -, -, -, -, hsp, -⟩ := meridian_loop V B p s I X M N Φ Z o e t₀ hset hknown
    hjet w P A F₀ K x₀ a b hw hP hA hF₀ hS hx₀ ha hab hroots himg u₀ i j hij
    (fun ϑ => ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2) (fun _ => rfl)
  have hA2 : A ^ 2 < a * F₀ := sq_lt_left hset hknown hw
    (fun y hy => ⟨(hS y hy).2.1, (hS y hy).2.2.2.1, (hS y hy).2.2.2.2.1⟩) hab.le himg
  have hgood : ∀ ϑ : ℝ, rotationField o e (X t₀ (u₀ + ϑ • k')) ≠ 0 ∧
      cross (B (X t₀ (u₀ + ϑ • k'))) (Z (X t₀ (u₀ + ϑ • k'))) ≠ 0 ∧
      0 < ‖fderiv ℝ (X t₀) (u₀ + ϑ • k') k'‖ ^ 2 * ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2 -
        inner ℝ (rotationField o e (X t₀ (u₀ + ϑ • k'))) (fderiv ℝ (X t₀) (u₀ + ϑ • k') k') ^ 2 := by
    intro ϑ
    have hy := hmem (u₀ + ϑ • k')
    obtain ⟨hρ, hG, -⟩ := hS _ hy
    refine ⟨norm_pos_iff.1 hρ, ?_, ?_⟩
    · rw [hG]; exact smul_ne_zero hw (hset.band.label.regular _ hy.1)
    · have hx : a ≤ ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2 := by
        have h := Set.mem_image_of_mem (fun y => ‖rotationField o e y‖ ^ 2) hy
        rw [himg] at h
        exact h.1
      have hR2 : 0 < ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2 := pow_pos hρ 2
      have hpos : 0 < meridianSpeed o e (X t₀ (u₀ + ϑ • k')) (fderiv ℝ (X t₀) (u₀ + ϑ • k') k') := by
        rw [hsp ϑ]
        have h1 : 0 < ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2 * F₀ - A ^ 2 := by nlinarith
        exact div_pos (mul_pos (abs_pos.2 hμ0) (Real.sqrt_pos.2 h1)) (Real.sqrt_pos.2 hR2)
      unfold meridianSpeed at hpos
      have h2 := Real.sqrt_pos.1 hpos
      have : ‖fderiv ℝ (X t₀) (u₀ + ϑ • k') k'‖ ^ 2 *
            ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2 -
          inner ℝ (rotationField o e (X t₀ (u₀ + ϑ • k'))) (fderiv ℝ (X t₀) (u₀ + ϑ • k') k') ^ 2 =
          (‖fderiv ℝ (X t₀) (u₀ + ϑ • k') k'‖ ^ 2 -
            inner ℝ (rotationField o e (X t₀ (u₀ + ϑ • k'))) (fderiv ℝ (X t₀) (u₀ + ϑ • k') k') ^ 2 /
              ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2) *
            ‖rotationField o e (X t₀ (u₀ + ϑ • k'))‖ ^ 2 := by
        field_simp
      rw [this]
      exact mul_pos h2 hR2
  have h := (advance_hasDerivAt_integral V B p s I X M N Φ Z o e t₀ hset u₀ k' hgood).1
  rw [advance_first_variation V B p s I X M N Φ Z o e t₀ hset hknown hjet w P A F₀ K x₀ a b hw hP
    hA hF₀ hS hx₀ ha hab hroots himg u₀ i j hij] at h
  exact h

/-- **The first variation at the join**: `Θ'(t₀) = w (C_Φ)`, with
`(C_Φ) = (2/|P|) · shearIntegral`. From `advance_hasDerivAt_density` and `meridian_integral`. -/
theorem advance_hasDerivAt (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e)
    (hjet : HasFluxStrengthJet B X t₀ 1)
    (w P A F₀ K x₀ a b : ℝ) (hw : w ≠ 0) (hP : P ≠ 0) (hA : A ≠ 0) (hF₀ : 0 < F₀)
    (hS : ∀ y ∈ leaf V s t₀, 0 < ‖rotationField o e y‖ ∧
      cross (B y) (Z y) = w • gradient s y ∧
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y) ∧
      angularPairing B Z y = A ∧ strengthSq B y = F₀ ∧
      inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ∧
      inner ℝ (cross (B y) (Z y)) e ^ 2 =
        ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2 -
          ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2)
    (hx₀ : x₀ < 0) (ha : 0 < a) (hab : a < b)
    (hroots : ∀ r, cubic F₀ A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b)
    (himg : (fun y => ‖rotationField o e y‖ ^ 2) '' leaf V s t₀ = Set.Icc a b)
    (u₀ : ℝ × ℝ) (i j : ℤ) (hij : i * M - j * N = 1) :
    HasDerivAt (advance B Z X o e u₀ ((i : ℝ), (j : ℝ)))
      (w * (2 / |P|) * shearIntegral F₀ (deriv (fun t => strengthSq B (X t 0)) t₀ / w) K P A
        (deriv (fun t => angularPairing B Z (X t 0)) t₀ / w) x₀ a b) t₀ := by
  set Φ₁ := deriv (fun t => strengthSq B (X t 0)) t₀ / w
  set A₁ := deriv (fun t => angularPairing B Z (X t 0)) t₀ / w
  have hlt : A ^ 2 < a * F₀ := sq_lt_left hset hknown hw
    (fun y hy => ⟨(hS y hy).2.1, (hS y hy).2.2.2.1, (hS y hy).2.2.2.2.1⟩) hab.le himg
  have hG : ∀ x ∈ Set.Icc a b, 0 < x * F₀ - A ^ 2 := fun x hx => by nlinarith [hx.1]
  have hcont : ContinuousOn (shearDensity F₀ Φ₁ K P A A₁) (Set.Icc a b) := by
    unfold shearDensity shearNumerator
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    exact pow_ne_zero 5 (Real.sqrt_ne_zero'.2 (hG x hx))
  have h1 := advance_hasDerivAt_density V B p s I X M N Φ Z o e t₀ hset hknown hjet w P A F₀ K
    x₀ a b hw hP hA hF₀ hS hx₀ ha hab hroots himg u₀ i j hij
  rw [meridian_integral V B p s I X M N Φ Z o e t₀ hset hknown hjet w P A F₀ K x₀ a b hw hP hA hF₀
    hS hx₀ ha hab hroots himg u₀ i j hij _ hcont] at h1
  convert h1 using 1
  rw [mul_assoc]
  congr 2
  unfold shearIntegral
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hx := meridianX_mem hab.le t
  set x := meridianX a b t
  have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
  have hg := hG x hx
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hsg : 0 < Real.sqrt (x * F₀ - A ^ 2) := Real.sqrt_pos.2 hg
  have hsg2 : Real.sqrt (x * F₀ - A ^ 2) ^ 2 = x * F₀ - A ^ 2 := Real.sq_sqrt hg.le
  unfold shearDensity
  have e1 : (x * F₀ - A ^ 2) ^ 2 = Real.sqrt (x * F₀ - A ^ 2) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsg2]
  rw [e1]
  field_simp

/-! ### Assembly -/

/-- The row in the rotation direction `k = (N, M)` at `t₀` is the speed `w`: `DX k = Z` and
`B × Z = w ∇s` on the join. -/
theorem boozerRow_rotation (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (w : ℝ) (hG : ∀ y ∈ leaf V s t₀, cross (B y) (Z y) = w • gradient s y) :
    boozerRow B s X ((N : ℝ), (M : ℝ)) t₀ = w := by
  have ht₀ := hset.mem
  have hch := hset.translation.family.chart t₀ ht₀
  have hy : X t₀ 0 ∈ leaf V s t₀ := JointBoozer.chart_mem hch 0
  have hZ : Z (X t₀ 0) = fderiv ℝ (X t₀) 0 ((N : ℝ), (M : ℝ)) := by
    have h := ((hset.translation.orbit t₀ ht₀) 0).1
    simpa using h
  have hreg : gradient s (X t₀ 0) ≠ 0 := hset.band.label.regular _ hy.1
  unfold boozerRow
  rw [← hZ, hG _ hy, inner_smul_right, real_inner_self_eq_norm_sq]
  have : ‖gradient s (X t₀ 0)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hreg)
  field_simp

/-- Bézout for the primitive pair: an integral `k' = (i, j)` with `det(k', k) = i M - j N = 1`. -/
theorem exists_complement {M N : ℤ} (h : Nat.Coprime M.natAbs N.natAbs) :
    ∃ i j : ℤ, i * M - j * N = 1 := by
  refine ⟨Int.gcdA M N, -Int.gcdB M N, ?_⟩
  have h1 : (Int.gcd M N : ℤ) = 1 := by
    have : Int.gcd M N = 1 := h
    rw [this]; rfl
  have h2 := Int.gcd_eq_gcd_ab M N
  rw [h1] at h2
  linear_combination -h2

/-- On a known leaf with `c(t)(k) ≠ 0`: `Z = R` and `B × R ≠ 0` (the second row of `k`). -/
theorem known_leaf_cross_ne (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e) {t : ℝ} (ht : t ∈ I)
    (htt : t < t₀) (hc : boozerRow B s X ((N : ℝ), (M : ℝ)) t ≠ 0) (u : ℝ × ℝ) :
    cross (B (X t u)) (rotationField o e (X t u)) ≠ 0 ∧ Z (X t u) = rotationField o e (X t u) := by
  set k : ℝ × ℝ := ((N : ℝ), (M : ℝ)) with hk
  have hch := hset.translation.family.chart t ht
  have hmem : ∀ u, X t u ∈ leaf V s t := JointBoozer.chart_mem hch
  have hZR : ∀ u, Z (X t u) = rotationField o e (X t u) := fun u =>
    hknown t ⟨ht, htt⟩ (hmem u)
  have hZk : ∀ u, fderiv ℝ (X t) u k = rotationField o e (X t u) := by
    intro u
    have h : Z (X t u) = fderiv ℝ (X t) u k := by
      simpa using ((hset.translation.orbit t ht) u).1
    rw [← h, hZR u]
  obtain ⟨bθ, bφ, cθ, cφ, h1, h2⟩ := hch.coefficients
  have hdv : ∀ u (v : ℝ × ℝ), fderiv ℝ (X t) u v =
      v.1 • fderiv ℝ (X t) u (1, 0) + v.2 • fderiv ℝ (X t) u (0, 1) := by
    intro u v
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hcf : ∀ u (v : ℝ × ℝ),
      inner ℝ (gradient s (X t u)) (cross (B (X t u)) (fderiv ℝ (X t) u v)) /
        ‖gradient s (X t u)‖ ^ 2 = v.1 * cθ + v.2 * cφ := by
    intro u v
    rw [hdv, cross_add_right', cross_smul_right, cross_smul_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, add_div, mul_div_assoc, mul_div_assoc,
      (h1 u).2, (h2 u).2]
  refine ⟨fun h0 => hc ?_, hZR u⟩
  have hck : boozerRow B s X k t = k.1 * cθ + k.2 * cφ := hcf 0 k
  rw [hck, ← hcf u k, hZk u, h0, inner_zero_right, zero_div]

/-- **Continuity of the advance in `t`**. On known leaves with `c(t)(k) ≠ 0`, `ρ` and `|B × Z|` do
not vanish (`known_leaf_cross_ne`), so the integrand of `Θ` is jointly continuous in `(t, ϑ)`
(`X` is jointly smooth), and so is its integral over `[0, 2π]`. -/
theorem advance_continuousOn (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e)
    (u₀ k' : ℝ × ℝ) {D : Set ℝ} (hD : IsOpen D) (hDI : D ⊆ I ∩ Set.Iio t₀)
    (hc : ∀ t ∈ D, boozerRow B s X ((N : ℝ), (M : ℝ)) t ≠ 0) :
    ContinuousOn (advance B Z X o e u₀ k') D := by
  have hI : IsOpen I := hset.band.label.interval_open
  have hF := JointBoozer.frameHyp_of_band hset.band
  have hfam := hset.translation.family
  have hsm := hfam.smooth
  set g : ℝ × ℝ → ℝ × (ℝ × ℝ) := fun q => (q.1, u₀ + q.2 • k') with hg
  have hgc : Continuous g := by fun_prop
  have hsub : D ×ˢ (Set.univ : Set ℝ) ⊆ I ×ˢ Set.univ := fun q hq => ⟨(hDI hq.1).1, trivial⟩
  have hgm : Set.MapsTo g (I ×ˢ Set.univ) (I ×ˢ Set.univ) := fun q hq => ⟨hq.1, trivial⟩
  have hΓc : ContinuousOn (fun q : ℝ × ℝ => X q.1 (u₀ + q.2 • k')) (D ×ˢ Set.univ) :=
    (hsm.continuousOn.comp hgc.continuousOn hgm).mono hsub
  have hdf : ContinuousOn (fderiv ℝ (Function.uncurry X)) (I ×ˢ Set.univ) :=
    hsm.continuousOn_fderiv_of_isOpen (hI.prod isOpen_univ) (by simp)
  have hVc : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ (X q.1) (u₀ + q.2 • k') k')
      (D ×ˢ Set.univ) := by
    have h2 : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry X) (g q) (0, k'))
        (I ×ˢ Set.univ) :=
      (hdf.comp hgc.continuousOn hgm).clm_apply continuousOn_const
    refine (h2.mono hsub).congr fun q hq => ?_
    exact JointBoozer.fderiv_slice
      ((JointBoozer.family_contDiffAt hI hfam (hDI hq.1).1 _).differentiableAt (by simp)) k'
  have hmV : Set.MapsTo (fun q : ℝ × ℝ => X q.1 (u₀ + q.2 • k')) (D ×ˢ Set.univ) V :=
    fun q hq => (JointBoozer.chart_mem (hfam.chart q.1 (hDI hq.1).1) _).1
  have hBc : ContinuousOn (fun q : ℝ × ℝ => B (X q.1 (u₀ + q.2 • k'))) (D ×ˢ Set.univ) :=
    hF.field.continuousOn.comp hΓc hmV
  have hZc : ContinuousOn (fun q : ℝ × ℝ => Z (X q.1 (u₀ + q.2 • k'))) (D ×ˢ Set.univ) :=
    hset.translation.action.generator_smooth.continuousOn.comp hΓc hmV
  have hRc : ContinuousOn (fun q : ℝ × ℝ => rotationField o e (X q.1 (u₀ + q.2 • k')))
      (D ×ˢ Set.univ) :=
    (continuous_iff_continuousAt.2 fun y =>
      (QS.IsodynamicJoin.hasFDerivAt_rot o e y).continuousAt).comp_continuousOn hΓc
  have hne : ∀ q ∈ D ×ˢ (Set.univ : Set ℝ),
      cross (B (X q.1 (u₀ + q.2 • k'))) (rotationField o e (X q.1 (u₀ + q.2 • k'))) ≠ 0 ∧
        Z (X q.1 (u₀ + q.2 • k')) = rotationField o e (X q.1 (u₀ + q.2 • k')) := fun q hq =>
    known_leaf_cross_ne V B p s I X M N Φ Z o e t₀ hset hknown (hDI hq.1).1 (hDI hq.1).2
      (hc _ hq.1) _
  have hR0 : ∀ q ∈ D ×ˢ (Set.univ : Set ℝ),
      ‖rotationField o e (X q.1 (u₀ + q.2 • k'))‖ ≠ 0 := fun q hq h0 =>
    (hne q hq).1 (by rw [norm_eq_zero.1 h0, cross_zero_right])
  have hF' : ContinuousOn (fun q : ℝ × ℝ =>
      advanceDensity B Z o e (X q.1 (u₀ + q.2 • k')) *
        meridianSpeed o e (X q.1 (u₀ + q.2 • k')) (fderiv ℝ (X q.1) (u₀ + q.2 • k') k'))
      (D ×ˢ Set.univ) := by
    unfold advanceDensity angularPairing meridianSpeed
    have hcr : ContinuousOn (fun q : ℝ × ℝ =>
        cross (B (X q.1 (u₀ + q.2 • k'))) (Z (X q.1 (u₀ + q.2 • k')))) (D ×ˢ Set.univ) :=
      QS.JointBoozer.continuous_cross.comp_continuousOn (hBc.prodMk hZc)
    refine ((hBc.inner hZc).div (hRc.norm.mul hcr.norm) fun q hq => ?_).mul
      (Real.continuous_sqrt.comp_continuousOn ((hVc.norm.pow 2).sub
        (((hRc.inner hVc).pow 2).div (hRc.norm.pow 2) fun q hq => pow_ne_zero 2 (hR0 q hq))))
    refine mul_ne_zero (hR0 q hq) ?_
    show ‖cross (B (X q.1 (u₀ + q.2 • k'))) (Z (X q.1 (u₀ + q.2 • k')))‖ ≠ 0
    rw [(hne q hq).2]
    exact norm_ne_zero_iff.2 (hne q hq).1
  have hcont : Continuous (fun q : D × ℝ =>
      advanceDensity B Z o e (X q.1.1 (u₀ + q.2 • k')) *
        meridianSpeed o e (X q.1.1 (u₀ + q.2 • k')) (fderiv ℝ (X q.1.1) (u₀ + q.2 • k') k')) :=
    hF'.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun q => ⟨q.1.2, trivial⟩
  rw [continuousOn_iff_continuous_restrict]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (t : D) (ϑ : ℝ) => advanceDensity B Z o e (X t.1 (u₀ + ϑ • k')) *
        meridianSpeed o e (X t.1 (u₀ + ϑ • k')) (fderiv ℝ (X t.1) (u₀ + ϑ • k') k'))
    hcont 0 (2 * Real.pi)

/-- **The advance on the known side**. For `t < t₀` near `t₀`, `Z = R` on `S_t`, and
`advance_known_leaf` gives `ς(t) Θ(t) = 2π (q_B(t) + n(t))` with `ς(t) = sign b(t)(k' + q_B k)`
and an integer `n(t)`. The rows are continuous in `t` and `c(t₀)(k) = w ≠ 0`, so on a left
interval `c(t)(k) ≠ 0`, `ς` is continuous and `±1`, hence constant, and with the continuity of
`Θ` (`advance_continuousOn`) so is `n`. -/
theorem advance_eq_rotation (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e)
    (w : ℝ) (hw : w ≠ 0) (hG : ∀ y ∈ leaf V s t₀, cross (B y) (Z y) = w • gradient s y)
    (u₀ : ℝ × ℝ) (i j : ℤ) (hij : i * M - j * N = 1) :
    ∃ δ > 0, ∃ ς C : ℝ, (ς = 1 ∨ ς = -1) ∧ ∀ t ∈ Set.Ioo (t₀ - δ) t₀,
      advance B Z X o e u₀ ((i : ℝ), (j : ℝ)) t =
        2 * Real.pi * ς * rotationNumber B s X ((N : ℝ), (M : ℝ)) ((i : ℝ), (j : ℝ)) t + C := by
  have hI : IsOpen I := hset.band.label.interval_open
  have ht₀ : t₀ ∈ I := hset.mem
  have hF := JointBoozer.frameHyp_of_band hset.band
  have hfam := hset.translation.family
  set k : ℝ × ℝ := ((N : ℝ), (M : ℝ)) with hk
  set k' : ℝ × ℝ := ((i : ℝ), (j : ℝ)) with hk'
  have hcI : ∀ v, ContinuousOn (fun t => boozerRow B s X v t) I := fun v =>
    JointBoozer.continuousOn_rowC hF hI hfam v
  have hw0 : boozerRow B s X k t₀ = w := boozerRow_rotation V B p s I X M N Φ Z o e t₀ hset w hG
  -- a left interval of known leaves with `c(t)(k) ≠ 0`
  have hev : ∀ᶠ t in 𝓝 t₀, t ∈ I ∧ boozerRow B s X k t ≠ 0 := by
    have h1 := (hcI k).continuousAt (hI.mem_nhds ht₀)
    have h2 : ∀ᶠ t in 𝓝 t₀, boozerRow B s X k t ≠ 0 :=
      h1.eventually_ne (by rw [hw0]; exact hw)
    filter_upwards [hI.mem_nhds ht₀, h2] with t h h' using ⟨h, h'⟩
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 hev
  have hDmem : ∀ t ∈ Set.Ioo (t₀ - δ) t₀, t ∈ I ∧ t < t₀ ∧ boozerRow B s X k t ≠ 0 := by
    intro t ht
    have hd : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    exact ⟨(hδP hd).1, ht.2, (hδP hd).2⟩
  have hDI : Set.Ioo (t₀ - δ) t₀ ⊆ I := fun t ht => (hDmem t ht).1
  have hDo : IsOpen (Set.Ioo (t₀ - δ) t₀) := isOpen_Ioo
  have hDc : IsPreconnected (Set.Ioo (t₀ - δ) t₀) := isPreconnected_Ioo
  have ht₁ : t₀ - δ / 2 ∈ Set.Ioo (t₀ - δ) t₀ := ⟨by linarith, by linarith⟩
  have hleaf := fun t (ht : t ∈ Set.Ioo (t₀ - δ) t₀) =>
    advance_known_leaf V B p s I X M N Φ Z o e t₀ hset hknown u₀ i j hij (hDmem t ht).1
      (hDmem t ht).2.1 (hDmem t ht).2.2
  -- continuity of `q_B` and of `b(t)(k' + q_B k)`
  have hqc : ContinuousOn (fun t => rotationNumber B s X k k' t) (Set.Ioo (t₀ - δ) t₀) :=
    ((hcI k').mono hDI).neg.div ((hcI k).mono hDI) fun t ht => (hDmem t ht).2.2
  have hbc : ContinuousOn (fun t => lineRow B s X k k' t) (Set.Ioo (t₀ - δ) t₀) :=
    ((JointBoozer.continuousOn_rowB hF hI hfam k').mono hDI).add
      (hqc.mul ((JointBoozer.continuousOn_rowB hF hI hfam k).mono hDI))
  -- the sign is constant
  have hσ : ∀ t ∈ Set.Ioo (t₀ - δ) t₀, lineRow B s X k k' t / |lineRow B s X k k' t| = 1 ∨
      lineRow B s X k k' t / |lineRow B s X k k' t| = -1 := by
    intro t ht
    have h0 := (hleaf t ht).1
    rcases lt_or_gt_of_ne h0 with h | h
    · right; rw [abs_of_neg h, div_neg, div_self h0]
    · left; rw [abs_of_pos h, div_self h0]
  have hσc : ContinuousOn (fun t => lineRow B s X k k' t / |lineRow B s X k k' t|)
      (Set.Ioo (t₀ - δ) t₀) :=
    hbc.div hbc.abs fun t ht => abs_ne_zero.2 (hleaf t ht).1
  have hσconst : ∀ t ∈ Set.Ioo (t₀ - δ) t₀,
      lineRow B s X k k' t / |lineRow B s X k k' t| =
        lineRow B s X k k' (t₀ - δ / 2) / |lineRow B s X k k' (t₀ - δ / 2)| := by
    intro t ht
    refine JointBoozer.eq_of_int_valued hDo hDc hσc (fun t ht => ?_) ht₁ ht
    rcases hσ t ht with h | h
    · exact ⟨1, by rw [h]; norm_num⟩
    · exact ⟨-1, by rw [h]; norm_num⟩
  -- the per-leaf identity as `Θ = ς (2π (q_B + n))`
  have hform : ∀ t ∈ Set.Ioo (t₀ - δ) t₀, ∃ n : ℤ, advance B Z X o e u₀ k' t =
      lineRow B s X k k' t / |lineRow B s X k k' t| *
        (2 * Real.pi * (rotationNumber B s X k k' t + n)) := by
    intro t ht
    obtain ⟨h0, n, hn⟩ := hleaf t ht
    refine ⟨n, ?_⟩
    have ha : |lineRow B s X k k' t| ≠ 0 := abs_ne_zero.2 h0
    calc advance B Z X o e u₀ k' t =
        (|lineRow B s X k k' t| * advance B Z X o e u₀ k' t) / |lineRow B s X k k' t| :=
          (mul_div_cancel_left₀ _ ha).symm
      _ = (lineRow B s X k k' t * (2 * Real.pi * (rotationNumber B s X k k' t + n))) /
          |lineRow B s X k k' t| := by rw [hn]
      _ = _ := by ring
  -- the integer is constant
  have h2π : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have hΘc := advance_continuousOn V B p s I X M N Φ Z o e t₀ hset hknown u₀ k' hDo
    (fun t ht => ⟨(hDmem t ht).1, (hDmem t ht).2.1⟩) fun t ht => (hDmem t ht).2.2
  have hmc : ContinuousOn (fun t => lineRow B s X k k' t / |lineRow B s X k k' t| *
      advance B Z X o e u₀ k' t / (2 * Real.pi) - rotationNumber B s X k k' t)
      (Set.Ioo (t₀ - δ) t₀) :=
    ((hσc.mul hΘc).div_const _).sub hqc
  have hmn : ∀ t ∈ Set.Ioo (t₀ - δ) t₀, ∀ n : ℤ, advance B Z X o e u₀ k' t =
      lineRow B s X k k' t / |lineRow B s X k k' t| *
        (2 * Real.pi * (rotationNumber B s X k k' t + n)) →
      lineRow B s X k k' t / |lineRow B s X k k' t| * advance B Z X o e u₀ k' t /
        (2 * Real.pi) - rotationNumber B s X k k' t = n := by
    intro t ht n hn
    have hs : (lineRow B s X k k' t / |lineRow B s X k k' t|) *
        (lineRow B s X k k' t / |lineRow B s X k k' t|) = 1 := by
      rcases hσ t ht with h | h <;> rw [h] <;> norm_num
    rw [hn, ← mul_assoc, hs, one_mul, mul_div_cancel_left₀ _ h2π]
    ring
  have hmconst : ∀ t ∈ Set.Ioo (t₀ - δ) t₀,
      lineRow B s X k k' t / |lineRow B s X k k' t| * advance B Z X o e u₀ k' t /
          (2 * Real.pi) - rotationNumber B s X k k' t =
        lineRow B s X k k' (t₀ - δ / 2) / |lineRow B s X k k' (t₀ - δ / 2)| *
            advance B Z X o e u₀ k' (t₀ - δ / 2) / (2 * Real.pi) -
          rotationNumber B s X k k' (t₀ - δ / 2) := by
    intro t ht
    refine JointBoozer.eq_of_int_valued hDo hDc hmc (fun t ht => ?_) ht₁ ht
    obtain ⟨n, hn⟩ := hform t ht
    exact ⟨n, hmn t ht n hn⟩
  refine ⟨δ, hδ, lineRow B s X k k' (t₀ - δ / 2) / |lineRow B s X k k' (t₀ - δ / 2)|,
    2 * Real.pi * (lineRow B s X k k' (t₀ - δ / 2) / |lineRow B s X k k' (t₀ - δ / 2)|) *
      (lineRow B s X k k' (t₀ - δ / 2) / |lineRow B s X k k' (t₀ - δ / 2)| *
          advance B Z X o e u₀ k' (t₀ - δ / 2) / (2 * Real.pi) -
        rotationNumber B s X k k' (t₀ - δ / 2)), hσ _ ht₁, fun t ht => ?_⟩
  obtain ⟨n, hn⟩ := hform t ht
  have h1 := hmn t ht n hn
  rw [hmconst t ht] at h1
  rw [hn, hσconst t ht, ← h1]
  ring

/-- **The shear formula** from the two geometric lemmas: `κ = ς w³/(π |P|)`. -/
theorem shear_formula_of (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e)
    (hjet : HasFluxStrengthJet B X t₀ 1)
    (w P A F₀ K x₀ a b : ℝ) (hw : w ≠ 0) (hP : P ≠ 0) (hA : A ≠ 0) (hF₀ : 0 < F₀)
    (hS : ∀ y ∈ leaf V s t₀, 0 < ‖rotationField o e y‖ ∧
      cross (B y) (Z y) = w • gradient s y ∧
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y) ∧
      angularPairing B Z y = A ∧ strengthSq B y = F₀ ∧
      inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ∧
      inner ℝ (cross (B y) (Z y)) e ^ 2 =
        ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2 -
          ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2)
    (hx₀ : x₀ < 0) (ha : 0 < a) (hab : a < b)
    (hroots : ∀ r, cubic F₀ A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b)
    (himg : (fun y => ‖rotationField o e y‖ ^ 2) '' leaf V s t₀ = Set.Icc a b) :
    let c := fun (v : ℝ × ℝ) (t : ℝ) =>
      let y := X t 0
      inner ℝ (gradient s y) (cross (B y) (fderiv ℝ (X t) 0 v)) / ‖gradient s y‖ ^ 2
    let c₁ := c (1, 0)
    let c₂ := c (0, 1)
    ∃ κ : ℝ, κ ≠ 0 ∧ c₁ t₀ * deriv c₂ t₀ - c₂ t₀ * deriv c₁ t₀ =
      κ * shearIntegral F₀ (deriv (fun t => strengthSq B (X t 0)) t₀ / w) K P A
        (deriv (fun t => angularPairing B Z (X t 0)) t₀ / w) x₀ a b := by
  intro c c₁ c₂
  set shI := shearIntegral F₀ (deriv (fun t => strengthSq B (X t 0)) t₀ / w) K P A
    (deriv (fun t => angularPairing B Z (X t 0)) t₀ / w) x₀ a b
  have hG : ∀ y ∈ leaf V s t₀, cross (B y) (Z y) = w • gradient s y := fun y hy => (hS y hy).2.1
  have hI : IsOpen I := hset.band.label.interval_open
  have ht₀ : t₀ ∈ I := hset.mem
  have hF := JointBoozer.frameHyp_of_band hset.band
  have hfam := hset.translation.family
  -- the two rows are differentiable at `t₀`
  have hd₁ : HasDerivAt c₁ (deriv c₁ t₀) t₀ :=
    ((JointBoozer.contDiffAt_rowC hF hI hfam ht₀ (1, 0)).differentiableAt (by simp)).hasDerivAt
  have hd₂ : HasDerivAt c₂ (deriv c₂ t₀) t₀ :=
    ((JointBoozer.contDiffAt_rowC hF hI hfam ht₀ (0, 1)).differentiableAt (by simp)).hasDerivAt
  -- the complement `k'` and the rotation number
  obtain ⟨i, j, hij⟩ := exists_complement hset.translation.coprime
  have hijR : (i : ℝ) * M - (j : ℝ) * N = 1 := by exact_mod_cast hij
  have hrow : ∀ v t, boozerRow B s X v t = v.1 * c₁ t + v.2 * c₂ t := fun v t =>
    boozerRow_apply B s X v t
  have hw₀ : (N : ℝ) * c₁ t₀ + (M : ℝ) * c₂ t₀ = w := by
    have h := boozerRow_rotation V B p s I X M N Φ Z o e t₀ hset w hG
    rw [hrow] at h
    exact h
  have hq : HasDerivAt (rotationNumber B s X ((N : ℝ), (M : ℝ)) ((i : ℝ), (j : ℝ)))
      ((c₁ t₀ * deriv c₂ t₀ - c₂ t₀ * deriv c₁ t₀) / w ^ 2) t₀ := by
    have h := hasDerivAt_rotation_quotient (N : ℝ) (M : ℝ) (i : ℝ) (j : ℝ) hijR hd₁ hd₂
      (by rw [hw₀]; exact hw)
    rw [hw₀] at h
    convert h using 1
    funext t
    unfold rotationNumber
    rw [hrow, hrow]
  -- the two geometric lemmas
  have hΘ := advance_hasDerivAt V B p s I X M N Φ Z o e t₀ hset hknown hjet w P A F₀ K x₀ a b
    hw hP hA hF₀ hS hx₀ ha hab hroots himg 0 i j hij
  obtain ⟨δ, hδ, ς, C, hς, hadv⟩ :=
    advance_eq_rotation V B p s I X M N Φ Z o e t₀ hset hknown w hw hG 0 i j hij
  have hq' : HasDerivAt
      (fun t => 2 * Real.pi * ς * rotationNumber B s X ((N : ℝ), (M : ℝ)) ((i : ℝ), (j : ℝ)) t + C)
      (2 * Real.pi * ς * ((c₁ t₀ * deriv c₂ t₀ - c₂ t₀ * deriv c₁ t₀) / w ^ 2)) t₀ :=
    (hq.const_mul (2 * Real.pi * ς)).add_const C
  have heq := hasDerivAt_eq_of_eqOn_left hδ hΘ hq' hadv
  -- solve for the shear
  refine ⟨ς * w ^ 3 / (Real.pi * |P|), ?_, ?_⟩
  · have hς0 : ς ≠ 0 := by rcases hς with h | h <;> rw [h] <;> norm_num
    have hP0 : |P| ≠ 0 := abs_ne_zero.2 hP
    exact div_ne_zero (mul_ne_zero hς0 (pow_ne_zero 3 hw)) (mul_ne_zero Real.pi_ne_zero hP0)
  · have hς2 : ς * ς = 1 := by rcases hς with h | h <;> rw [h] <;> norm_num
    have hP0 : |P| ≠ 0 := abs_ne_zero.2 hP
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    generalize c₁ t₀ * deriv c₂ t₀ - c₂ t₀ * deriv c₁ t₀ = S at heq ⊢
    have h1 : 2 * Real.pi * ς * S = w ^ 2 * (w * (2 / |P|) * shI) := by
      rw [heq]; field_simp
    have h2 : S = ς * (2 * Real.pi * ς * S) / (2 * Real.pi) := by
      field_simp; linear_combination (-S) * hς2
    rw [h2, h1]
    field_simp
end QS.JoinShear
