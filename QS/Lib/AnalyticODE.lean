module

public import QS.Lib.CauchyKovalevskayaLocal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Analytic ordinary differential equations from `QS.CK.quasilinearLocal`. Take a right side
independent of the space variable and space derivative. This gives a local analytic solution of
`y' = F(t, y)`, an analytic parametric primitive `Y_t = h(t, s)` with `Y(0, ·) = 0`, and
analyticity of a primitive of an everywhere analytic function. -/

public section

namespace QS.AnalyticODE

open Set Filter Topology

/-- **Local analytic solution of an analytic ODE** `y' = F(t, y)`, `y(0) = y₀`. -/
theorem exists_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : ℝ × E → E} {y₀ : E} (hF : AnalyticAt ℝ F (0, y₀)) :
    ∃ ε > 0, ∃ y : ℝ → E, AnalyticOnNhd ℝ y (Ioo (-ε) ε) ∧ y 0 = y₀ ∧
      ∀ t ∈ Ioo (-ε) ε, HasDerivAt y (F (t, y t)) t := by
  have hG : AnalyticAt ℝ (fun p : (ℝ × ℝ) × E × E => F (p.1.1, p.2.1))
      (((0 : ℝ), (0 : ℝ)), (fun _ : ℝ => y₀) 0, deriv (fun _ : ℝ => y₀) 0) := by
    have hl : AnalyticAt ℝ (fun p : (ℝ × ℝ) × E × E => (p.1.1, p.2.1))
        (((0 : ℝ), (0 : ℝ)), (fun _ : ℝ => y₀) 0, deriv (fun _ : ℝ => y₀) 0) :=
      (analyticAt_fst.comp analyticAt_fst).prod (analyticAt_fst.comp analyticAt_snd)
    exact AnalyticAt.comp (g := F) hF hl
  obtain ⟨ε, he, η, hη, V, hV, heq, hinit⟩ :=
    CK.quasilinearLocal (G := fun p : (ℝ × ℝ) × E × E => F (p.1.1, p.2.1))
      (V₀ := fun _ => y₀) (s₀ := 0) analyticAt_const hG (fun _ _ _ _ _ => by simp)
  have hmem : ∀ t ∈ Ioo (-ε) ε, ((t, (0 : ℝ)) : ℝ × ℝ) ∈ Ioo (-ε) ε ×ˢ Ioo (0 - η) (0 + η) :=
    fun t ht => ⟨ht, by simp [hη]⟩
  refine ⟨ε, he, fun t => V (t, 0), fun t ht => ?_, ?_, fun t ht => ?_⟩
  · exact AnalyticAt.comp (g := V) (f := fun t : ℝ => ((t, (0 : ℝ)) : ℝ × ℝ))
      (hV _ (hmem t ht)) (analyticAt_id.prod analyticAt_const)
  · exact hinit 0 (by simp [hη])
  · have hd : HasFDerivAt V (fderiv ℝ V (t, 0)) (t, 0) :=
      (hV _ (hmem t ht)).differentiableAt.hasFDerivAt
    have hp : HasDerivAt (fun t : ℝ => ((t, (0 : ℝ)) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
    have := hd.comp_hasDerivAt t hp
    rw [heq _ (hmem t ht)] at this
    exact this

/-- **Analytic parametric primitive**: `Y_t = h(t, s)` with `Y(0, ·) = 0` on a box. -/
theorem exists_param_primitive {h : ℝ × ℝ → ℝ} {s₀ : ℝ} (hh : AnalyticAt ℝ h (0, s₀)) :
    ∃ ε > 0, ∃ η > 0, ∃ Y : ℝ × ℝ → ℝ,
      AnalyticOnNhd ℝ Y (Ioo (-ε) ε ×ˢ Ioo (s₀ - η) (s₀ + η)) ∧
      (∀ q ∈ Ioo (-ε) ε ×ˢ Ioo (s₀ - η) (s₀ + η), fderiv ℝ Y q (1, 0) = h q) ∧
      ∀ r ∈ Ioo (s₀ - η) (s₀ + η), Y (0, r) = 0 := by
  have hG : AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ × ℝ => h p.1)
      (((0 : ℝ), s₀), (fun _ : ℝ => (0 : ℝ)) s₀, deriv (fun _ : ℝ => (0 : ℝ)) s₀) := by
    have hl : AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ × ℝ => p.1)
        (((0 : ℝ), s₀), (fun _ : ℝ => (0 : ℝ)) s₀, deriv (fun _ : ℝ => (0 : ℝ)) s₀) :=
      analyticAt_fst
    exact AnalyticAt.comp (g := h) hh hl
  obtain ⟨ε, he, η, hη, V, hV, heq, hinit⟩ :=
    CK.quasilinearLocal (G := fun p : (ℝ × ℝ) × ℝ × ℝ => h p.1)
      (V₀ := fun _ => (0 : ℝ)) (s₀ := s₀) analyticAt_const hG (fun _ _ _ _ _ => by simp)
  exact ⟨ε, he, η, hη, V, hV, heq, hinit⟩

/-- **A primitive of an everywhere analytic function is analytic.** -/
theorem analyticAt_primitive {h : ℝ → ℝ} (hh : ∀ t, AnalyticAt ℝ h t) (a t₀ : ℝ) :
    AnalyticAt ℝ (fun t => ∫ τ in a..t, h τ) t₀ := by
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt
  have hF : AnalyticAt ℝ (fun p : ℝ × ℝ => h (p.1 + t₀)) (0, 0) :=
    AnalyticAt.comp_of_eq (g := h) (f := fun p : ℝ × ℝ => p.1 + t₀) (x := ((0 : ℝ), (0 : ℝ)))
      (hh t₀) (analyticAt_fst.add analyticAt_const) (by simp)
  obtain ⟨ε, he, y, hy, hy0, hyd⟩ := exists_solution hF
  set H : ℝ → ℝ := fun t => ∫ τ in a..t, h τ with hH
  have hHd : ∀ t, HasDerivAt H (h t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  set D : ℝ → ℝ := fun τ => H (t₀ + τ) - y τ with hD
  have hDd : ∀ τ ∈ Ioo (-ε) ε, HasDerivAt D 0 τ := by
    intro τ hτ
    have h1 : HasDerivAt (fun τ => H (t₀ + τ)) (h (t₀ + τ)) τ := by
      have h0 : HasDerivAt (fun x : ℝ => t₀ + x) 1 τ := by
        simpa using (hasDerivAt_id τ).const_add t₀
      have := (hHd (t₀ + τ)).comp τ h0
      simpa [Function.comp_def] using this
    have h2 := hyd τ hτ
    have := h1.sub h2
    simp only [add_comm τ t₀, sub_self] at this
    exact this
  have hconst : ∀ τ ∈ Ioo (-ε) ε, D τ = D 0 := fun τ hτ =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hDd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hDd x hx).deriv) hτ ⟨neg_lt_zero.mpr he, he⟩
  have hev : (fun t => H t₀ + y (t - t₀)) =ᶠ[𝓝 t₀] H := by
    have hm : ∀ᶠ t in 𝓝 t₀, t - t₀ ∈ Ioo (-ε) ε := by
      have : Tendsto (fun t => t - t₀) (𝓝 t₀) (𝓝 0) := by
        simpa using (continuous_id.sub continuous_const).tendsto t₀ (f := fun t : ℝ => t - t₀)
      exact this (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr he, he⟩)
    filter_upwards [hm] with t ht
    have := hconst _ ht
    simp only [hD, hy0, add_zero, add_sub_cancel] at this
    linarith
  have han : AnalyticAt ℝ (fun t => H t₀ + y (t - t₀)) t₀ :=
    analyticAt_const.add ((hy 0 ⟨neg_lt_zero.mpr he, he⟩).comp_of_eq
      (analyticAt_id.sub analyticAt_const) (by simp))
  exact han.congr hev

end QS.AnalyticODE
