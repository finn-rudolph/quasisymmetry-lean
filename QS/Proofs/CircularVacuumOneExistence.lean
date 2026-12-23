module

public import QS.Defs.CircularVacuumOne
import QS.Proofs.CircularVacuumOneCoef
import QS.Lib.CauchyKovalevskaya
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Algebra.Ring.Periodic

/-! Existence of `IsPairingOneSolution` from the periodic scalar Cauchy–Kovalevskaya theorem
`QS.CauchyKovalevskaya`.

The flux coordinates `Y = (ρ, z)` come from a potential `p` with `ρ = exp(-pₜ)` and
`z = a pₛ + sin s`, where `a = pairingOneCoef`. The hodograph system `ρρₜ = a z_s`,
`ρ zₜ = -a ρ_s` holds exactly when `pₜₛ = pₛₜ` (symmetry) and
`pₜₜ = -exp(2pₜ) a (a' pₛ + a pₛₛ + cos s)`, an analytic equation in normal form whose
coefficients depend explicitly on the periodic variable. The circle `(3 + cos s, sin s)` gives
the data `p(0, s) = 0` and `pₜ(0, s) = -log(3 + cos s)`. No antiderivative and no ODE for the
curve is needed: the circle keeps its own angle. -/

namespace QS.CircularVacuumOneExistence

open Filter Topology CK Real CircularVacuumOne
open scoped ContDiff

noncomputable section

/-! ### The Cauchy data -/

/-- Initial value of the potential. -/
def g (_ : ℝ) : ℝ := 0

/-- Initial time derivative of the potential: `exp(-pₜ) = ρ₀`. -/
def h (θ : ℝ) : ℝ := -log (rho0 θ)

/-- `pₜₜ = -exp(2pₜ) a (a' pₛ + a pₛₛ + cos s)`. -/
def F (x : Args) : ℝ :=
  -exp (2 * x.2.2.1.1) *
    (pairingOneCoef x.1.2 *
      (coefDeriv x.1.2 * x.2.2.1.2 + pairingOneCoef x.1.2 * x.2.2.2.2 + cos x.1.2))

theorem deriv_g (θ : ℝ) : deriv g θ = 0 := by
  have : g = fun _ => (0 : ℝ) := rfl
  rw [this, deriv_const]

theorem analyticAt_F (x : Args) : AnalyticAt ℝ F x := by
  have hs : AnalyticAt ℝ (fun x : Args => x.1.2) x := analyticAt_snd.comp analyticAt_fst
  have hA : AnalyticAt ℝ (fun x : Args => pairingOneCoef x.1.2) x :=
    AnalyticAt.comp (f := fun x : Args => x.1.2) (analyticAt_coef x.1.2) hs
  have hA' : AnalyticAt ℝ (fun x : Args => coefDeriv x.1.2) x :=
    AnalyticAt.comp (f := fun x : Args => x.1.2) (analyticAt_coefDeriv x.1.2) hs
  have hc : AnalyticAt ℝ (fun x : Args => cos x.1.2) x := AnalyticAt.comp (f := fun x : Args => x.1.2) analyticAt_cos hs
  have hp : AnalyticAt ℝ (fun x : Args => x.2.2.1.1) x :=
    analyticAt_fst.comp (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))
  have hq : AnalyticAt ℝ (fun x : Args => x.2.2.1.2) x :=
    analyticAt_snd.comp (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))
  have hr : AnalyticAt ℝ (fun x : Args => x.2.2.2.2) x :=
    analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))
  exact ((analyticAt_const.fun_mul hp).rexp').fun_neg.fun_mul
    (hA.fun_mul (((hA'.fun_mul hq).fun_add (hA.fun_mul hr)).fun_add hc))

theorem data : Data (2 * π) F g h where
  period_pos := two_pi_pos
  g_periodic _ := rfl
  h_periodic θ := by simp only [h, periodic_rho0]
  g_analytic _ := analyticAt_const
  h_analytic θ := ((analyticAt_rho0 θ).log (rho0_pos θ)).fun_neg
  F_periodic _ _ _ _ _ := by
    simp only [F, periodic_coef, periodic_coefDeriv, cos_add_two_pi]
  F_analytic _ := analyticAt_F _

/-! ### The flux coordinates -/

theorem isOpen_strip (δ : ℝ) : IsOpen (strip δ) := isOpen_Ioo.prod isOpen_univ

/-- The tangential derivative of `p` on the initial line is `g' = 0`. -/
theorem d₂_initial {u : ℝ × ℝ → ℝ} {δ : ℝ} (hu : Solution F g h δ u) (s : ℝ) :
    d₂ u (0, s) = 0 := by
  have hm : ((0 : ℝ), s) ∈ strip δ := ⟨⟨neg_lt_zero.mpr hu.width, hu.width⟩, trivial⟩
  have hd : DifferentiableAt ℝ u (0, s) :=
    (hu.analytic _ hm).differentiableAt
  have hl : HasDerivAt (fun r : ℝ => ((0 : ℝ), r)) (0, 1) s :=
    (hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s)
  have hc := hd.hasFDerivAt.comp_hasDerivAt s hl
  have e : (fun r => u (0, r)) = g := funext hu.value
  have hg : HasDerivAt g (fderiv ℝ u (0, s) (0, 1)) s := by
    rw [← e]; exact hc
  exact hg.deriv.symm.trans (deriv_g s)

/-- The derivative of `p` is periodic on the strip. -/
theorem fderiv_periodic_apply {u : ℝ × ℝ → ℝ} {δ : ℝ} (per : PeriodicOnStrip (2 * π) δ u)
    {t : ℝ} (ht : t ∈ Set.Ioo (-δ) δ) (v : ℝ × ℝ) :
    Function.Periodic (fun s => fderiv ℝ u (t, s) v) (2 * π) := by
  intro s
  have e : ((t, s + 2 * π) : ℝ × ℝ) = (t, s) + (0, 2 * π) := by ext <;> simp
  simp only
  rw [e, ← fderiv_comp_add_right]
  congr 1
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(isOpen_strip δ).mem_nhds (show ((t, s) : ℝ × ℝ) ∈ strip δ from ⟨ht, trivial⟩)]
    with x hx
  have e' : x + ((0 : ℝ), 2 * π) = (x.1, x.2 + 2 * π) := by ext <;> simp
  rw [e']
  exact per x.1 hx.1 x.2

/-- The flux coordinates from the potential. -/
def flux (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (exp (-d₁ u q), pairingOneCoef q.2 * d₂ u q + sin q.2)

theorem hasFDerivAt_fderiv_apply {u : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hd : DifferentiableAt ℝ (fderiv ℝ u) q) (w : ℝ × ℝ) :
    HasFDerivAt (fun y => fderiv ℝ u y w) ((fderiv ℝ (fderiv ℝ u) q).flip w) q := by
  have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w q)
  simpa using this

/-- The hodograph equation: symmetry of `D²p` and the equation for `pₜₜ`. -/
theorem equation_flux {u : ℝ × ℝ → ℝ} {δ : ℝ} (sol : Solution F g h δ u)
    (hDu : AnalyticOnNhd ℝ (fderiv ℝ u) (strip δ)) {q : ℝ × ℝ} (hq : q ∈ strip δ) :
    fderiv ℝ (flux u) q (1, 0) =
      (pairingOneCoef q.2 / (flux u q).1) •
        ((fderiv ℝ (flux u) q (0, 1)).2, -(fderiv ℝ (flux u) q (0, 1)).1) := by
  set D2 := fderiv ℝ (fderiv ℝ u) q with hD2
  have hda : DifferentiableAt ℝ (fderiv ℝ u) q := (hDu q hq).differentiableAt
  have hw := hasFDerivAt_fderiv_apply hda
  have h1 : HasFDerivAt (fun y => exp (-fderiv ℝ u y (1, 0)))
      (exp (-fderiv ℝ u q (1, 0)) • -D2.flip (1, 0)) q := (hw (1, 0)).neg.exp
  have hA : HasFDerivAt (pairingOneCoef ∘ Prod.snd)
      (coefDeriv q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hasDerivAt_coef q.2).comp_hasFDerivAt q hasFDerivAt_snd
  have hS : HasFDerivAt (sin ∘ Prod.snd) (cos q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hasDerivAt_sin q.2).comp_hasFDerivAt q hasFDerivAt_snd
  have h2 := (hA.mul (hw (0, 1))).add hS
  have hY : HasFDerivAt (flux u) ((exp (-fderiv ℝ u q (1, 0)) • -D2.flip (1, 0)).prod
      (((pairingOneCoef ∘ Prod.snd) q • D2.flip (0, 1) +
        fderiv ℝ u q (0, 1) • (coefDeriv q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
          cos q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := h1.prodMk h2
  have hsym : D2 (1, 0) (0, 1) = D2 (0, 1) (1, 0) :=
    ((sol.analytic q hq).contDiffAt (n := ω)).isSymmSndFDerivAt le_top _ _
  have heq := sol.equation q hq
  have e1 : d₁ (d₁ u) q = D2 (1, 0) (1, 0) := by
    show fderiv ℝ (fun y => fderiv ℝ u y (1, 0)) q (1, 0) = _
    rw [(hw (1, 0)).fderiv]; rfl
  have e2 : d₂ (d₂ u) q = D2 (0, 1) (0, 1) := by
    show fderiv ℝ (fun y => fderiv ℝ u y (0, 1)) q (0, 1) = _
    rw [(hw (0, 1)).fderiv]; rfl
  rw [e1] at heq
  simp only [F, jet, e2] at heq
  rw [hY.fderiv]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, flux,
    Function.comp_apply, Prod.smul_mk]
  simp only [d₁, d₂] at heq ⊢
  rw [heq, hsym]
  have hE : exp (-fderiv ℝ u q (1, 0)) ≠ 0 := (exp_pos _).ne'
  have h2E : exp (2 * fderiv ℝ u q (1, 0)) =
      exp (fderiv ℝ u q (1, 0)) * exp (fderiv ℝ u q (1, 0)) := by
    rw [← exp_add]; ring_nf
  have hinv : exp (-fderiv ℝ u q (1, 0)) * exp (fderiv ℝ u q (1, 0)) = 1 := by
    rw [← exp_add]; simp
  ext
  · have hE' : exp (fderiv ℝ u q (1, 0)) ≠ 0 := (exp_pos _).ne'
    simp only [h2E, Real.exp_neg]
    field_simp
    ring
  · simp only
    field_simp
    ring

end

/-- The pairing-one vacuum Cauchy problem on the circle `(3 + cos θ, sin θ)` has a solution
on a strip. -/
public theorem _root_.QS.exists_pairingOneSolution :
    ∃ (δ : ℝ) (Y : ℝ × ℝ → ℝ × ℝ), IsPairingOneSolution δ Y := by
  obtain ⟨δ, u, sol, per, -, -⟩ := CauchyKovalevskaya data
  have hDu : AnalyticOnNhd ℝ (fderiv ℝ u) (strip δ) := sol.analytic.fderiv
  refine ⟨δ, flux u, ⟨⟨sol.width, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · -- smoothness
    have hD : ContDiffOn ℝ ∞ (fderiv ℝ u) (strip δ) :=
      hDu.contDiffOn (isOpen_strip δ).uniqueDiffOn
    have h2 : ContDiffOn ℝ ∞ (fun q => d₂ u q) (strip δ) := hD.clm_apply contDiffOn_const
    have h1 : ContDiffOn ℝ ∞ (fun q => d₁ u q) (strip δ) := hD.clm_apply contDiffOn_const
    have hA : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => pairingOneCoef q.2) (strip δ) :=
      (contDiff_coef.comp contDiff_snd).contDiffOn
    have hS : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => sin q.2) (strip δ) :=
      (contDiff_sin.comp contDiff_snd).contDiffOn
    exact (h1.neg.exp).prodMk ((hA.mul h2).add hS)
  · -- periodicity
    intro t ht θ
    have p1 := fderiv_periodic_apply per ht (1, 0) θ
    have p2 := fderiv_periodic_apply per ht (0, 1) θ
    simp only at p1 p2
    simp only [flux, d₁, d₂]
    rw [p1, p2, periodic_coef, sin_add_two_pi]
  · -- positive radius
    intro t _ θ
    exact exp_pos _
  · -- the hodograph equation
    intro t ht θ
    exact equation_flux sol hDu ⟨ht, trivial⟩
  · -- initial circle
    intro θ
    simp only [flux]
    rw [d₂_initial sol θ, sol.velocity]
    simp only [h, neg_neg, mul_zero, zero_add]
    rw [exp_log (rho0_pos θ)]
    rfl

end QS.CircularVacuumOneExistence
