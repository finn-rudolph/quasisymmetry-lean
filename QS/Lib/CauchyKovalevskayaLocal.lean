module

public import QS.Lib.CauchyKovalevskayaDefs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import QS.Lib.CauchyKovalevskayaUnique
import QS.Lib.CauchyKovalevskayaKernel
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected

/-! The local existence theorem behind `QS.CauchyKovalevskaya`: an analytic solution on a box
about one initial point. It is reduced here to quasilinear first-order Cauchy–Kovalevskaya
(`CK.quasilinearLocal`, reduced to the zero-data kernel `CK.quasilinearZero` of
`QS/Lib/CauchyKovalevskayaKernel.lean`) for the six unknowns (u, uₛ, uₜ, uₛₛ, uₜₛ, uₜₜ). Germ
uniqueness is proved in `QS/Lib/CauchyKovalevskayaUnique.lean`; the periodic theorem is
assembled in `QS/Lib/CauchyKovalevskayaGlue.lean`. -/

public section

namespace QS

open Filter Topology Set Metric

namespace CK

/-- For G affine in its last argument and differentiable at (x, v, w), an increment in the last
argument is given by the partial derivative there. -/
private theorem affine_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : (ℝ × ℝ) × E × E → E}
    (affine : ∀ x v w w' (c : ℝ),
      G (x, v, w + c • w') = G (x, v, w) + c • (G (x, v, w') - G (x, v, 0)))
    {x : ℝ × ℝ} {v w : E} (hd : DifferentiableAt ℝ G (x, v, w)) (h : E) :
    G (x, v, w + h) = G (x, v, w) + fderiv ℝ G (x, v, w) (0, 0, h) := by
  have line : HasDerivAt (fun c : ℝ => ((x, v, w + c • h) : (ℝ × ℝ) × E × E)) (0, 0, h) 0 := by
    have hw : HasDerivAt (fun c : ℝ => w + c • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add w
    exact (hasDerivAt_const _ x).prodMk ((hasDerivAt_const _ v).prodMk hw)
  have hd' : HasFDerivAt G (fderiv ℝ G (x, v, w)) (x, v, w + (0 : ℝ) • h) := by
    rw [zero_smul, add_zero]
    exact hd.hasFDerivAt
  have d1 : HasDerivAt (fun c : ℝ => G (x, v, w + c • h)) (fderiv ℝ G (x, v, w) (0, 0, h)) 0 :=
    hd'.comp_hasDerivAt (0 : ℝ) line
  have d2 : HasDerivAt (fun c : ℝ => G (x, v, w + c • h)) (G (x, v, h) - G (x, v, 0)) 0 := by
    have e : (fun c : ℝ => G (x, v, w + c • h)) =
        fun c => G (x, v, w) + c • (G (x, v, h) - G (x, v, 0)) :=
      funext fun c => affine x v w h c
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (G (x, v, h) - G (x, v, 0))).const_add
      (G (x, v, w))
  have e1 := affine x v w h 1
  rw [one_smul, one_smul] at e1
  rw [e1, d1.unique d2]

/-- Quasilinear first-order Cauchy–Kovalevskaya in normal form about one initial point: Vₜ = G(t,
s, V, Vₛ), V(0, s) = V₀(s), for V with values in a finite-dimensional space, where G is affine
in its last argument, V₀ is analytic at s₀ and G is analytic at ((0,s₀), V₀(s₀), V₀'(s₀)). To
reduce to zero initial data, observe that W(t, s) = V(t, s₀ + s) − V₀(s₀ + s) solves the
zero-data kernel `CK.quasilinearZero` with B(y) = G(P y), A(y) = ∂_w G(P y), P(y) = (y.1 +
(0,s₀), y.2 + V₀(s), V₀'(s)), s = s₀ + y.1.2. Affinity turns A(y)Wₛ + B(y) back into G(·, V,
V₀' + Wₛ). -/
theorem quasilinearLocal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : (ℝ × ℝ) × E × E → E} {V₀ : ℝ → E} {s₀ : ℝ}
    (hV : AnalyticAt ℝ V₀ s₀) (hG : AnalyticAt ℝ G (((0 : ℝ), s₀), V₀ s₀, deriv V₀ s₀))
    (affine : ∀ x v w w' (c : ℝ),
      G (x, v, w + c • w') = G (x, v, w) + c • (G (x, v, w') - G (x, v, 0))) :
    ∃ ε > 0, ∃ η > 0, ∃ V : ℝ × ℝ → E,
      AnalyticOnNhd ℝ V (Ioo (-ε) ε ×ˢ Ioo (s₀ - η) (s₀ + η)) ∧
      (∀ q ∈ Ioo (-ε) ε ×ˢ Ioo (s₀ - η) (s₀ + η),
        fderiv ℝ V q (1, 0) = G (q, V q, fderiv ℝ V q (0, 1))) ∧
      ∀ r ∈ Ioo (s₀ - η) (s₀ + η), V (0, r) = V₀ r := by
  set D : ℝ → E := deriv V₀ with hDdef
  have hD : AnalyticAt ℝ D s₀ := hV.deriv
  set o : ℝ × ℝ := ((0 : ℝ), s₀) with ho
  set P : (ℝ × ℝ) × E → (ℝ × ℝ) × E × E := fun y =>
    (y.1 + o, y.2 + V₀ (y.1.2 + s₀), D (y.1.2 + s₀)) with hPdef
  have hP0 : P 0 = (o, V₀ s₀, D s₀) := by simp [hPdef, ho]
  have hsn : AnalyticAt ℝ (fun y : (ℝ × ℝ) × E => y.1.2 + s₀) 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) E)).analyticAt _
      |>.add analyticAt_const
  have hV' : AnalyticAt ℝ (fun y : (ℝ × ℝ) × E => V₀ (y.1.2 + s₀)) 0 :=
    hV.comp_of_eq hsn (by simp)
  have hD' : AnalyticAt ℝ (fun y : (ℝ × ℝ) × E => D (y.1.2 + s₀)) 0 :=
    hD.comp_of_eq hsn (by simp)
  have hPa : AnalyticAt ℝ P 0 :=
    (((ContinuousLinearMap.fst ℝ (ℝ × ℝ) E).analyticAt _).add analyticAt_const).prod
      ((((ContinuousLinearMap.snd ℝ (ℝ × ℝ) E).analyticAt _).add hV').prod hD')
  set J : E →L[ℝ] (ℝ × ℝ) × E × E :=
    (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (E × E)).comp (ContinuousLinearMap.inr ℝ E E) with hJ
  set A : (ℝ × ℝ) × E → E →L[ℝ] E := fun y => (fderiv ℝ G (P y)).comp J with hAdef
  set B : (ℝ × ℝ) × E → E := fun y => G (P y) with hBdef
  have hG' : AnalyticAt ℝ G (P 0) := by rw [hP0]; exact hG
  have hA : AnalyticAt ℝ A 0 := by
    have h1 : AnalyticAt ℝ (fun y => fderiv ℝ G (P y)) 0 :=
      AnalyticAt.comp (g := fderiv ℝ G) hG'.fderiv hPa
    exact (((ContinuousLinearMap.compL ℝ E ((ℝ × ℝ) × E × E) E).flip J).analyticAt _).comp h1
  have hB : AnalyticAt ℝ B 0 := AnalyticAt.comp (g := G) hG' hPa
  obtain ⟨ε, hε, W, hWan, hWe, hW0⟩ := quasilinearZero hA hB
  set Q := Ioo (-ε) ε ×ˢ Ioo (-ε) ε with hQ
  have hQo : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  have hQ0 : (0 : ℝ × ℝ) ∈ Q := ⟨⟨by simp [hε], by simp [hε]⟩, ⟨by simp [hε], by simp [hε]⟩⟩
  have hW00 : W 0 = 0 := hW0 0 ⟨by linarith, hε⟩
  set σ : ℝ × ℝ → ℝ × ℝ := fun q => q - o with hσ
  have hσc : Continuous σ := continuous_id.sub continuous_const
  have hσo : σ o = 0 := sub_self o
  set V : ℝ × ℝ → E := fun q => W (σ q) + V₀ q.2 with hVdef
  -- the map q ↦ P(σ q, W (σ q)) is the jet (q, V q, D q.2)
  have hPσ : ∀ q, P (σ q, W (σ q)) = (q, V q, D q.2) := fun q => by
    simp only [hPdef, hσ, hVdef, Prod.snd_sub, sub_add_cancel, ho]
  -- shrink: W's box, analyticity of V₀ and of G along the jet
  have hWc : ContinuousAt (fun q => P (σ q, W (σ q))) o := by
    have hWa : ContinuousAt W (σ o) := by rw [hσo]; exact (hWan 0 hQ0).continuousAt
    have hPc : ContinuousAt P (σ o, W (σ o)) := by rw [hσo, hW00]; exact hPa.continuousAt
    have hin : ContinuousAt (fun q => (σ q, W (σ q))) o :=
      hσc.continuousAt.prodMk (hWa.comp hσc.continuousAt)
    exact ContinuousAt.comp (f := fun q => (σ q, W (σ q))) (g := P) hPc hin
  have ev1 : ∀ᶠ q in 𝓝 o, AnalyticAt ℝ G (q, V q, D q.2) := by
    have := hG'.eventually_analyticAt
    have e : P (σ o, W (σ o)) = P 0 := by rw [hσo, hW00]; rfl
    rw [← e] at this
    filter_upwards [hWc.eventually this] with q hq
    rwa [hPσ] at hq
  have ev2 : ∀ᶠ q in 𝓝 o, AnalyticAt ℝ V₀ q.2 :=
    continuous_snd.continuousAt.eventually hV.eventually_analyticAt
  have ev3 : ∀ᶠ q in 𝓝 o, σ q ∈ Q := by
    have := hQo.mem_nhds hQ0
    rw [← hσo] at this
    exact hσc.continuousAt.eventually this
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((ev1.and ev2).and ev3)
  have hball' : ball o ρ = Ioo (-ρ) ρ ×ˢ Ioo (s₀ - ρ) (s₀ + ρ) := by
    rw [ho, ← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo, zero_sub, zero_add]
  have hin : ∀ q ∈ Ioo (-ρ) ρ ×ˢ Ioo (s₀ - ρ) (s₀ + ρ),
      (AnalyticAt ℝ G (q, V q, D q.2) ∧ AnalyticAt ℝ V₀ q.2) ∧ σ q ∈ Q :=
    fun q hq => hball q (hball' ▸ hq)
  -- derivatives of V
  have hVd : ∀ q ∈ Ioo (-ρ) ρ ×ˢ Ioo (s₀ - ρ) (s₀ + ρ), HasFDerivAt V
      ((fderiv ℝ W (σ q)).comp (ContinuousLinearMap.id ℝ (ℝ × ℝ)) +
        (fderiv ℝ V₀ q.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) q := fun q hq => by
    obtain ⟨⟨-, hV₀q⟩, hσq⟩ := hin q hq
    have h1 : HasFDerivAt (fun q => W (σ q))
        ((fderiv ℝ W (σ q)).comp (ContinuousLinearMap.id ℝ (ℝ × ℝ))) q :=
      (hWan _ hσq).differentiableAt.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const o)
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => V₀ q.2)
        ((fderiv ℝ V₀ q.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      hV₀q.differentiableAt.hasFDerivAt.comp q (hasFDerivAt_snd)
    exact h1.add h2
  refine ⟨ρ, hρ, ρ, hρ, V, fun q hq => ?_, fun q hq => ?_, fun r hr => ?_⟩
  · obtain ⟨⟨-, hV₀q⟩, hσq⟩ := hin q hq
    have h1 : AnalyticAt ℝ (fun q => W (σ q)) q :=
      (hWan _ hσq).comp ((analyticAt_id).sub analyticAt_const)
    have h2 : AnalyticAt ℝ (fun q : ℝ × ℝ => V₀ q.2) q :=
      hV₀q.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _)
    exact h1.add h2
  · obtain ⟨⟨hGq, -⟩, hσq⟩ := hin q hq
    have e := hWe (σ q) hσq
    rw [(hVd q hq).fderiv]
    simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_snd', map_zero, add_zero]
    rw [e, fderiv_apply_one_eq_deriv]
    simp only [hAdef, hBdef, hPσ, ContinuousLinearMap.coe_comp, Function.comp_apply, hJ,
      ContinuousLinearMap.inr_apply]
    rw [add_comm (fderiv ℝ W (σ q) (0, 1)) (deriv V₀ q.2),
      affine_step affine hGq.differentiableAt (fderiv ℝ W (σ q) (0, 1)), add_comm]
  · have hq : ((0 : ℝ), r) ∈ Ioo (-ρ) ρ ×ˢ Ioo (s₀ - ρ) (s₀ + ρ) := ⟨⟨by linarith, hρ⟩, hr⟩
    have hσq := (hin _ hq).2
    have e : σ ((0 : ℝ), r) = ((0 : ℝ), r - s₀) := by simp [hσ, ho]
    rw [e] at hσq
    simp only [hVdef, e, hW0 _ hσq.2, zero_add]

private theorem an_fst {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Y × Z} {x : X} (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun y => (f y).1) x :=
  AnalyticAt.comp (g := fun p : Y × Z => p.1) analyticAt_fst hf

private theorem an_snd {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Y × Z} {x : X} (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun y => (f y).2) x :=
  AnalyticAt.comp (g := fun p : Y × Z => p.2) analyticAt_snd hf

private theorem clm_d₁ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (π : Y →L[ℝ] ℝ)
    {V : ℝ × ℝ → Y} {q : ℝ × ℝ} (hV : DifferentiableAt ℝ V q) :
    d₁ (fun q => π (V q)) q = π (fderiv ℝ V q (1, 0)) := by
  have e : fderiv ℝ (fun q => π (V q)) q = π.comp (fderiv ℝ V q) :=
    (π.hasFDerivAt.comp q hV.hasFDerivAt).fderiv
  simp only [d₁, e]
  rfl

private theorem clm_d₂ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (π : Y →L[ℝ] ℝ)
    {V : ℝ × ℝ → Y} {q : ℝ × ℝ} (hV : DifferentiableAt ℝ V q) :
    d₂ (fun q => π (V q)) q = π (fderiv ℝ V q (0, 1)) := by
  have e : fderiv ℝ (fun q => π (V q)) q = π.comp (fderiv ℝ V q) :=
    (π.hasFDerivAt.comp q hV.hasFDerivAt).fderiv
  simp only [d₂, e]
  rfl

private theorem d₁_sub {f k : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q)
    (hk : DifferentiableAt ℝ k q) : d₁ (fun q => f q - k q) q = d₁ f q - d₁ k q := by
  simp only [d₁, fderiv_fun_sub hf hk, sub_apply]

/-- A function with zero time derivative on a box equals its initial value. -/
private theorem eq_initial {f : ℝ × ℝ → ℝ} {ρ s₀ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ q ∈ Ioo (-ρ) ρ ×ˢ Ioo (s₀ - ρ) (s₀ + ρ), DifferentiableAt ℝ f q)
    (h0 : ∀ q ∈ Ioo (-ρ) ρ ×ˢ Ioo (s₀ - ρ) (s₀ + ρ), d₁ f q = 0) :
    ∀ q ∈ Ioo (-ρ) ρ ×ˢ Ioo (s₀ - ρ) (s₀ + ρ), f q = f (0, q.2) := by
  rintro ⟨t, r⟩ ⟨ht, hr⟩
  have hd : ∀ τ ∈ Ioo (-ρ) ρ, HasDerivAt (fun τ => f (τ, r)) 0 τ := fun τ hτ => by
    have := hasDerivAt_row (hf (τ, r) ⟨hτ, hr⟩)
    rwa [h0 (τ, r) ⟨hτ, hr⟩] at this
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun τ hτ => (hd τ hτ).differentiableAt.differentiableWithinAt) (fun τ hτ => (hd τ hτ).deriv)
    ht ⟨by linarith, hρ⟩

/-- Local Cauchy–Kovalevskaya for uₜₜ = F(t,s,u,uₜ,uₛ,uₜₛ,uₛₛ) about one initial point.
Only analyticity at the point is assumed: of g and h at s₀, and of F at the initial jet.
Proof: `quasilinearLocal` for V = (u, p, q, a, b, c) with
uₜ = q, pₜ = b, qₜ = c, aₜ = bₛ, bₜ = cₛ, cₜ = DF(Φ)((1,0), q, (c,b), (cₛ,bₛ)), Φ = (t,s,u,q,p,b,a),
and data (g, g', h, g'', h', F(J)). The four defects p − uₛ, a − pₛ, b − qₛ and c − F(Φ) have zero
time derivative and vanish initially. -/
theorem localExistence {F : Args → ℝ} {g h : ℝ → ℝ} {s₀ : ℝ}
    (hg : AnalyticAt ℝ g s₀) (hh : AnalyticAt ℝ h s₀) (hF : AnalyticAt ℝ F (initialJet g h s₀)) :
    ∃ ε > 0, ∃ η > 0, ∃ v : ℝ × ℝ → ℝ,
      AnalyticOnNhd ℝ v (Ioo (-ε) ε ×ˢ Ioo (s₀ - η) (s₀ + η)) ∧
      (∀ q ∈ Ioo (-ε) ε ×ˢ Ioo (s₀ - η) (s₀ + η), d₁ (d₁ v) q = F (jet v q)) ∧
      ∀ r ∈ Ioo (s₀ - η) (s₀ + η), v (0, r) = g r ∧ d₁ v (0, r) = h r := by
  -- the quasilinear system for (u, p, q, a, b, c) = (u, uₛ, uₜ, uₛₛ, uₜₛ, uₜₜ)
  set V₀ : ℝ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := fun r =>
    (g r, deriv g r, h r, deriv (deriv g) r, deriv h r, F (initialJet g h r)) with hV₀
  set Φ : (ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) → Args := fun x =>
    (x.1, x.2.1, (x.2.2.2.1, x.2.2.1), (x.2.2.2.2.2.1, x.2.2.2.2.1)) with hΦ
  set G : (ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) →
      ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := fun x =>
    (x.2.1.2.2.1, x.2.1.2.2.2.2.1, x.2.1.2.2.2.2.2, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2,
      fderiv ℝ F (Φ (x.1, x.2.1)) (((1 : ℝ), (0 : ℝ)), x.2.1.2.2.1,
        (x.2.1.2.2.2.2.2, x.2.1.2.2.2.2.1), (x.2.2.2.2.2.2.2, x.2.2.2.2.2.2.1))) with hG
  have hJ : AnalyticAt ℝ (initialJet g h) s₀ :=
    (analyticAt_const.prod analyticAt_id).prod
      (hg.prod ((hh.prod hg.deriv).prod (hh.deriv.prod hg.deriv.deriv)))
  have hVa : AnalyticAt ℝ V₀ s₀ :=
    hg.prod (hg.deriv.prod (hh.prod (hg.deriv.deriv.prod (hh.deriv.prod (hF.comp hJ)))))
  have hGa : AnalyticAt ℝ G (((0 : ℝ), s₀), V₀ s₀, deriv V₀ s₀) := by
    set x₀ : (ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
      (((0 : ℝ), s₀), V₀ s₀, deriv V₀ s₀)
    have I : AnalyticAt ℝ (fun x : (ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) =>
      x) x₀ := analyticAt_id
    have vY := an_fst I
    have vV := an_fst (an_snd I)
    have vW := an_snd (an_snd I)
    have cu := an_fst vV
    have cp := an_fst (an_snd vV)
    have cq := an_fst (an_snd (an_snd vV))
    have ca := an_fst (an_snd (an_snd (an_snd vV)))
    have cb := an_fst (an_snd (an_snd (an_snd (an_snd vV))))
    have cc := an_snd (an_snd (an_snd (an_snd (an_snd vV))))
    have wb := an_fst (an_snd (an_snd (an_snd (an_snd vW))))
    have wc := an_snd (an_snd (an_snd (an_snd (an_snd vW))))
    have hΦx : AnalyticAt ℝ (fun x : (ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) ×
        (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) => Φ (x.1, x.2.1)) x₀ :=
      vY.prod (cu.prod ((cq.prod cp).prod (cb.prod ca)))
    have hDF : AnalyticAt ℝ (fun x : (ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) ×
        (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) => fderiv ℝ F (Φ (x.1, x.2.1))) x₀ :=
      AnalyticAt.comp (g := fderiv ℝ F) hF.fderiv hΦx
    have hℓ := (analyticAt_const (v := (((1 : ℝ), (0 : ℝ)) : ℝ × ℝ))).prod
      (cq.prod ((cc.prod cb).prod (wc.prod wb)))
    have hev := AnalyticAt.comp (g := fun z : (Args →L[ℝ] ℝ) × Args => z.1 z.2)
      ((ContinuousLinearMap.id ℝ (Args →L[ℝ] ℝ)).analyticAt_bilinear _) (hDF.prod hℓ)
    exact cq.prod (cb.prod (cc.prod (wb.prod (wc.prod hev))))
  have affine : ∀ x v w w' (c : ℝ),
      G (x, v, w + c • w') = G (x, v, w) + c • (G (x, v, w') - G (x, v, 0)) := by
    intro x v w w' c
    simp only [hG]
    set T := fderiv ℝ F (Φ (x, v))
    have hl : ((((1 : ℝ), (0 : ℝ)), v.2.2.1, (v.2.2.2.2.2, v.2.2.2.2.1),
        ((w + c • w').2.2.2.2.2, (w + c • w').2.2.2.2.1)) : Args) =
        (((1, 0), v.2.2.1, (v.2.2.2.2.2, v.2.2.2.2.1), (w.2.2.2.2.2, w.2.2.2.2.1)) : Args) +
        c • ((((1, 0), v.2.2.1, (v.2.2.2.2.2, v.2.2.2.2.1), (w'.2.2.2.2.2, w'.2.2.2.2.1)) : Args) -
          (((1, 0), v.2.2.1, (v.2.2.2.2.2, v.2.2.2.2.1),
            ((0 : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ).2.2.2.2.2, (0 : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ).2.2.2.2.1)) : Args)) := by
      simp
    rw [hl, map_add, map_smul, map_sub]
    simp
  obtain ⟨ε, hε, η, hη, V, hVan, hVe, hVd⟩ := quasilinearLocal hVa hGa affine
  set B := Ioo (-ε) ε ×ˢ Ioo (s₀ - η) (s₀ + η) with hB
  have hBo : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  -- the six components
  let s1 := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ × ℝ)
  let s2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)).comp s1
  let s3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp s2
  let s4 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp s3
  let πu := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ × ℝ × ℝ)
  let πp := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ × ℝ)).comp s1
  let πq := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp s2
  let πa := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp s3
  let πb := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp s4
  let πc := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp s4
  set u : ℝ × ℝ → ℝ := fun q => πu (V q) with hu
  set p : ℝ × ℝ → ℝ := fun q => πp (V q) with hp
  set qq : ℝ × ℝ → ℝ := fun q => πq (V q) with hqq
  set a : ℝ × ℝ → ℝ := fun q => πa (V q) with ha
  set b : ℝ × ℝ → ℝ := fun q => πb (V q) with hb
  set c : ℝ × ℝ → ℝ := fun q => πc (V q) with hc
  have an : ∀ π : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ, AnalyticOnNhd ℝ (fun q => π (V q)) B :=
    fun π q hq => (π.analyticAt _).comp (hVan q hq)
  have dV : ∀ q ∈ B, DifferentiableAt ℝ V q := fun q hq => (hVan q hq).differentiableAt
  -- the six equations
  have e_u : ∀ q ∈ B, d₁ u q = qq q := fun q hq => by rw [clm_d₁ _ (dV q hq), hVe q hq]; rfl
  have e_p : ∀ q ∈ B, d₁ p q = b q := fun q hq => by rw [clm_d₁ _ (dV q hq), hVe q hq]; rfl
  have e_q : ∀ q ∈ B, d₁ qq q = c q := fun q hq => by rw [clm_d₁ _ (dV q hq), hVe q hq]; rfl
  have e_a : ∀ q ∈ B, d₁ a q = d₂ b q := fun q hq => by
    rw [clm_d₁ _ (dV q hq), clm_d₂ _ (dV q hq), hVe q hq]; rfl
  have e_b : ∀ q ∈ B, d₁ b q = d₂ c q := fun q hq => by
    rw [clm_d₁ _ (dV q hq), clm_d₂ _ (dV q hq), hVe q hq]; rfl
  set Ψ : ℝ × ℝ → Args := fun q => (q, u q, (qq q, p q), (b q, a q)) with hΨ
  have e_c : ∀ q ∈ B, d₁ c q =
      fderiv ℝ F (Ψ q) (((1 : ℝ), (0 : ℝ)), qq q, (c q, b q), (d₂ c q, d₂ b q)) := fun q hq => by
    rw [clm_d₁ _ (dV q hq), clm_d₂ _ (dV q hq), clm_d₂ _ (dV q hq), hVe q hq]; rfl
  -- initial values
  have i_all : ∀ r ∈ Ioo (s₀ - η) (s₀ + η), u (0, r) = g r ∧ p (0, r) = deriv g r ∧
      qq (0, r) = h r ∧ a (0, r) = deriv (deriv g) r ∧ b (0, r) = deriv h r ∧
      c (0, r) = F (initialJet g h r) := fun r hr => by
    have := hVd r hr
    simp only [hu, hp, hqq, ha, hb, hc]
    rw [this]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hΨ0 : ∀ r ∈ Ioo (s₀ - η) (s₀ + η), Ψ (0, r) = initialJet g h r := fun r hr => by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := i_all r hr
    simp only [hΨ, initialJet, h1, h2, h3, h4, h5]
  -- shrink to a box on which F is analytic along Ψ
  have hs₀ : ((0 : ℝ), s₀) ∈ B := ⟨⟨by linarith, hε⟩, ⟨by linarith, by linarith⟩⟩
  have hΨc : ContinuousAt Ψ ((0 : ℝ), s₀) := by
    have k := fun π : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ => (an π _ hs₀).continuousAt
    exact continuousAt_id.prodMk ((k πu).prodMk (((k πq).prodMk (k πp)).prodMk
      ((k πb).prodMk (k πa))))
  have evF : ∀ᶠ q in 𝓝 ((0 : ℝ), s₀), AnalyticAt ℝ F (Ψ q) := by
    have := hF.eventually_analyticAt
    rw [← hΨ0 s₀ ⟨by linarith, by linarith⟩] at this
    exact hΨc.eventually this
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (evF.and (hBo.mem_nhds hs₀))
  set B' := Ioo (-ρ) ρ ×ˢ Ioo (s₀ - ρ) (s₀ + ρ) with hB'
  have hball' : ball ((0 : ℝ), s₀) ρ = B' := by
    rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo, zero_sub, zero_add]
  have inB : ∀ q ∈ B', q ∈ B := fun q hq => (hball q (hball' ▸ hq)).2
  have FΨ : ∀ q ∈ B', AnalyticAt ℝ F (Ψ q) := fun q hq => (hball q (hball' ▸ hq)).1
  have hB'o : IsOpen B' := isOpen_Ioo.prod isOpen_Ioo
  have inI : ∀ r ∈ Ioo (s₀ - ρ) (s₀ + ρ), r ∈ Ioo (s₀ - η) (s₀ + η) := fun r hr =>
    (inB (0, r) ⟨⟨by linarith, hρ⟩, hr⟩).2
  have m0 : ∀ r ∈ Ioo (s₀ - ρ) (s₀ + ρ), ((0 : ℝ), r) ∈ B' := fun r hr => ⟨⟨by linarith, hρ⟩, hr⟩
  have aB : ∀ π : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ, ∀ q ∈ B',
      AnalyticAt ℝ (fun q => π (V q)) q := fun π q hq => an π q (inB q hq)
  have ev : ∀ {f k : ℝ × ℝ → ℝ}, (∀ q ∈ B', f q = k q) → ∀ q ∈ B', f =ᶠ[𝓝 q] k :=
    fun hfk q hq => Filter.mem_of_superset (hB'o.mem_nhds hq) hfk
  -- initial tangential derivatives
  have i_d₂ : ∀ (f : ℝ × ℝ → ℝ) (φ : ℝ → ℝ), (∀ q ∈ B', AnalyticAt ℝ f q) →
      (∀ r ∈ Ioo (s₀ - ρ) (s₀ + ρ), f (0, r) = φ r) →
      ∀ r ∈ Ioo (s₀ - ρ) (s₀ + ρ), d₂ f (0, r) = deriv φ r := fun f φ hf hfφ r hr => by
    rw [← (hasDerivAt_col (hf _ (m0 r hr)).differentiableAt).deriv]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with r' hr' using hfφ r' hr'
  -- defect b − qₛ
  have D2 : ∀ q ∈ B', b q = d₂ qq q := by
    have hd : ∀ q ∈ B', d₁ (fun q => b q - d₂ qq q) q = 0 := fun q hq => by
      rw [d₁_sub (aB πb q hq).differentiableAt (analyticAt_d₂ (aB πq q hq)).differentiableAt,
        ← d₂_d₁ (aB πq q hq), (d₂_eventuallyEq (ev (fun q hq => e_q q (inB q hq)) q hq)).eq_of_nhds,
        e_b q (inB q hq), sub_self]
    have := eq_initial hρ (fun q hq => ((aB πb q hq).sub
      (analyticAt_d₂ (aB πq q hq))).differentiableAt) hd
    intro q hq
    have h0 : b (0, q.2) - d₂ qq (0, q.2) = 0 := by
      rw [i_d₂ qq h (aB πq) (fun r hr => (i_all r (inI r hr)).2.2.1) q.2 hq.2,
        (i_all q.2 (inI q.2 hq.2)).2.2.2.2.1, sub_self]
    exact sub_eq_zero.1 ((this q hq).trans h0)
  -- defect p − uₛ
  have D1 : ∀ q ∈ B', p q = d₂ u q := by
    have hd : ∀ q ∈ B', d₁ (fun q => p q - d₂ u q) q = 0 := fun q hq => by
      rw [d₁_sub (aB πp q hq).differentiableAt (analyticAt_d₂ (aB πu q hq)).differentiableAt,
        ← d₂_d₁ (aB πu q hq), (d₂_eventuallyEq (ev (fun q hq => e_u q (inB q hq)) q hq)).eq_of_nhds,
        e_p q (inB q hq), D2 q hq, sub_self]
    have := eq_initial hρ (fun q hq => ((aB πp q hq).sub
      (analyticAt_d₂ (aB πu q hq))).differentiableAt) hd
    intro q hq
    have h0 : p (0, q.2) - d₂ u (0, q.2) = 0 := by
      rw [i_d₂ u g (aB πu) (fun r hr => (i_all r (inI r hr)).1) q.2 hq.2,
        (i_all q.2 (inI q.2 hq.2)).2.1, sub_self]
    exact sub_eq_zero.1 ((this q hq).trans h0)
  -- defect a − pₛ
  have D3 : ∀ q ∈ B', a q = d₂ p q := by
    have hd : ∀ q ∈ B', d₁ (fun q => a q - d₂ p q) q = 0 := fun q hq => by
      rw [d₁_sub (aB πa q hq).differentiableAt (analyticAt_d₂ (aB πp q hq)).differentiableAt,
        ← d₂_d₁ (aB πp q hq), (d₂_eventuallyEq (ev (fun q hq => e_p q (inB q hq)) q hq)).eq_of_nhds,
        e_a q (inB q hq), sub_self]
    have := eq_initial hρ (fun q hq => ((aB πa q hq).sub
      (analyticAt_d₂ (aB πp q hq))).differentiableAt) hd
    intro q hq
    have h0 : a (0, q.2) - d₂ p (0, q.2) = 0 := by
      rw [i_d₂ p (deriv g) (aB πp) (fun r hr => (i_all r (inI r hr)).2.1) q.2 hq.2,
        (i_all q.2 (inI q.2 hq.2)).2.2.2.1, sub_self]
    exact sub_eq_zero.1 ((this q hq).trans h0)
  -- defect c − F(Ψ)
  have hΨd : ∀ q ∈ B', HasFDerivAt Ψ ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod
      ((fderiv ℝ u q).prod (((fderiv ℝ qq q).prod (fderiv ℝ p q)).prod
        ((fderiv ℝ b q).prod (fderiv ℝ a q))))) q := fun q hq =>
    (hasFDerivAt_id q).prodMk ((aB πu q hq).differentiableAt.hasFDerivAt.prodMk
      (((aB πq q hq).differentiableAt.hasFDerivAt.prodMk
        (aB πp q hq).differentiableAt.hasFDerivAt).prodMk
        ((aB πb q hq).differentiableAt.hasFDerivAt.prodMk
          (aB πa q hq).differentiableAt.hasFDerivAt)))
  have dFΨ : ∀ q ∈ B', d₁ (fun q => F (Ψ q)) q =
      fderiv ℝ F (Ψ q) (((1 : ℝ), (0 : ℝ)), d₁ u q, (d₁ qq q, d₁ p q), (d₁ b q, d₁ a q)) :=
    fun q hq => by
      have e : fderiv ℝ (fun q => F (Ψ q)) q = (fderiv ℝ F (Ψ q)).comp
          ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod ((fderiv ℝ u q).prod
            (((fderiv ℝ qq q).prod (fderiv ℝ p q)).prod ((fderiv ℝ b q).prod (fderiv ℝ a q))))) :=
        ((FΨ q hq).differentiableAt.hasFDerivAt.comp q (hΨd q hq)).fderiv
      simp only [d₁, e]
      rfl
  have D4 : ∀ q ∈ B', c q = F (Ψ q) := by
    have hd : ∀ q ∈ B', d₁ (fun q => c q - F (Ψ q)) q = 0 := fun q hq => by
      have dk : DifferentiableAt ℝ (fun q => F (Ψ q)) q :=
        (FΨ q hq).differentiableAt.comp q (hΨd q hq).differentiableAt
      rw [d₁_sub (aB πc q hq).differentiableAt dk, dFΨ q hq,
        e_c q (inB q hq), e_u q (inB q hq), e_q q (inB q hq), e_p q (inB q hq),
        e_b q (inB q hq), e_a q (inB q hq), sub_self]
    have := eq_initial hρ (fun q hq => (aB πc q hq).differentiableAt.sub
      ((FΨ q hq).differentiableAt.comp q (hΨd q hq).differentiableAt)) hd
    intro q hq
    have h0 : c (0, q.2) - F (Ψ (0, q.2)) = 0 := by
      rw [hΨ0 q.2 (inI q.2 hq.2), (i_all q.2 (inI q.2 hq.2)).2.2.2.2.2, sub_self]
    exact sub_eq_zero.1 ((this q hq).trans h0)
  -- the scalar solution
  refine ⟨ρ, hρ, ρ, hρ, u, aB πu, fun q hq => ?_, fun r hr => ⟨?_, ?_⟩⟩
  · have eu := ev (fun q hq => e_u q (inB q hq)) q hq
    have eus := ev (fun q hq => (D1 q hq).symm) q hq
    have hj : jet u q = Ψ q := by
      simp only [jet, hΨ]
      rw [eu.eq_of_nhds, eus.eq_of_nhds, (d₂_eventuallyEq eu).eq_of_nhds,
        (d₂_eventuallyEq eus).eq_of_nhds, ← D2 q hq, ← D3 q hq]
    rw [(d₁_eventuallyEq eu).eq_of_nhds, e_q q (inB q hq), hj, D4 q hq]
  · exact (i_all r (inI r hr)).1
  · rw [e_u _ (inB _ (m0 r hr))]
    exact (i_all r (inI r hr)).2.2.1

end CK

end QS
