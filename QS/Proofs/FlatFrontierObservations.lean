module

public import QS.Proofs.FlatFrontierObservationData
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases

/-! The observation bases are arbitrary fixed meridian parameters, so the two transverse derivatives
follow the flow of X. -/

public section

namespace QS.FlatFrontierObservations

open Set FlatCollar Filter Topology
open scoped ContDiff

private theorem diff_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {x : ℝ} (hg : ContDiffAt ℝ ∞ g x) :
    DifferentiableAt ℝ (deriv g) x := by
  have hd : ContDiffAt ℝ ∞ (deriv g) x :=
    (hg.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiffAt_const
  exact hd.differentiableAt (by simp)

private theorem exp_diff {g : ℝ → ℂ} {a : ℝ → ℝ} (D : ℂ) {x : ℝ}
    (ha : DifferentiableAt ℝ a x) (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun z => Complex.exp (-(D * a z)) * g z)
      (Complex.exp (-(D * a x)) * (deriv g x - D * deriv a x * g x)) x := by
  refine ((((ha.hasDerivAt.ofReal_comp.const_mul D).neg).cexp).mul hg.hasDerivAt).congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-- Dephase a transverse jet through order two. -/
theorem phase_jet (f g : ℝ → ℂ) (a : ℝ → ℝ) (D : ℂ) {x : ℝ}
    (he : ∀ᶠ z in 𝓝 x, f z = Complex.exp (-(D * a z)) * g z)
    (ha : ContDiffAt ℝ ∞ a x) (hg : ContDiffAt ℝ ∞ g x) :
    Complex.exp (D * a x) * f x = g x ∧
    Complex.exp (D * a x) * deriv f x = deriv g x - D * deriv a x * g x ∧
    Complex.exp (D * a x) * deriv (deriv f) x =
      ((D * deriv a x) ^ 2 - D * deriv (deriv a) x) * g x -
      2 * D * deriv a x * deriv g x + deriv (deriv g) x := by
  have hfg : f =ᶠ[𝓝 x] fun z => Complex.exp (-(D * a z)) * g z := he
  have he' : deriv f =ᶠ[𝓝 x] fun z =>
      Complex.exp (-(D * a z)) * (deriv g z - D * deriv a z * g z) := by
    refine hfg.deriv.trans ?_
    filter_upwards [(ha.of_le (show 1 ≤ ∞ by simp)).eventually (by simp),
      (hg.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with z h₁ h₂
    exact (exp_diff D h₁.differentiableAt_one h₂.differentiableAt_one).deriv
  have hd : HasDerivAt (fun z => deriv g z - D * deriv a z * g z)
      (deriv (deriv g) x - (D * deriv (deriv a) x * g x + D * deriv a x * deriv g x)) x :=
    (diff_deriv hg).hasDerivAt.sub (((diff_deriv ha).hasDerivAt.ofReal_comp.const_mul D).mul
      (hg.differentiableAt (by simp)).hasDerivAt)
  have he'' := he'.deriv_eq.trans (exp_diff D (ha.differentiableAt (by simp))
    hd.differentiableAt).deriv
  rw [hd.deriv] at he''
  rw [he'', he'.eq_of_nhds, hfg.eq_of_nhds, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul, one_mul, one_mul]
  exact ⟨rfl, rfl, by ring⟩

private theorem transfer_algebra {D b : ℂ} (hD : D ≠ 0) (hb : b ≠ 0)
    {z u v w a p q j k : ℂ} (h₀ : z * u = a)
    (h₁ : z * v = p - D * j * a)
    (h₂ : z * w = ((D * j) ^ 2 - D * k) * a - 2 * D * j * p + q) :
    z • ![u, v / (b * D), w / (b * D) ^ 2] =
    (!![1, 0, 0; -(j / b), 1, 0; (j / b)^2 - k / (b * D * b), -2 * (j / b), 1] :
      Matrix (Fin 3) (Fin 3) ℂ).mulVec ![a, p / (b * D), q / (b * D) ^ 2] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ← mul_div_assoc, h₀, h₁, h₂]
  all_goals field_simp
  all_goals ring

/-- Differentiate the exact phase twice on the open component. -/
theorem transfer {d : FlatCollar} (hv : d.Valid) {ε₀ : ℝ} {G : E3 → E3}
    (hG : d.IsLevelMap ε₀ G) {k' : ℤ × ℤ} (hk' : d.IsComplement k')
    {θ γ : ℝ × ℝ → ℝ} (hθ : d.IsAngleLift ε₀ G k' θ γ)
    {J : Set ℝ} {r : ℝ} (hJ : d.IsSlopeComponent ε₀ k' J r)
    {n : ℤ} (hn : n ≠ 0) {ψ : ℝ} (hψ : ψ ∈ J) (m m₀ : ℝ) :
    Complex.exp (Complex.I * n * (phaseDiff θ γ r m m₀ ψ : ℂ)) • d.obsV G r n (ψ, m) =
      (obsR θ γ r n m m₀ ψ).mulVec (d.obsV G r n (ψ, m₀)) := by
  let a := phaseDiff θ γ r m m₀
  let f (z : ℝ) := d.sigmaMode G n (z, m)
  let g (z : ℝ) := d.sigmaMode G n (z, m₀)
  have hn' : Complex.I * (n : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hn)
  have hb : (slopeNorm r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (slopeNorm_pos r).ne'
  have he : ∀ᶠ z in 𝓝 ψ, f z = Complex.exp (-(Complex.I * n * a z)) * g z := by
    filter_upwards [hJ.open'.mem_nhds hψ] with z hz
    simpa only [a, phaseDiff, Complex.ofReal_sub, f, g, sigmaMode, sigma] using!
      FlatFrontierComponents.phase_mode hv hG hk' hθ hv.sigma_smooth.continuousOn
        hJ.sigma n (ψ := z) ⟨hz, hJ.mem_strip hz⟩ m m₀
  have hψ' := hJ.mem_strip hψ
  have hl (b : ℝ) : ContDiffAt ℝ ∞ (fun z => phase θ γ r (z, b)) ψ :=
    (hθ.phase_smooth r (y := (ψ, b)) hψ').comp ψ
      (contDiffAt_id.prodMk contDiffAt_const)
  have ha : ContDiffAt ℝ ∞ a ψ := (hl m).sub (hl m₀)
  have hg : ContDiffAt ℝ ∞ g ψ :=
    (hG.mode_smooth hv hv.sigma_smooth n (y := (ψ, m₀)) hψ').comp ψ
      (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨h₀, h₁, h₂⟩ := phase_jet f g a (Complex.I * n) he ha hg
  unfold obsR phaseShift
  simp only [Complex.ofReal_div]
  exact transfer_algebra hn' hb h₀ h₁ h₂

end QS.FlatFrontierObservations
