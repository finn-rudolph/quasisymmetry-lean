module

public import QS.Statements.ZeroHessianMoments
import QS.Proofs.ZeroMomentCurve
import QS.Proofs.ZeroMomentPeriodic
import QS.Proofs.ZeroMomentCore
import QS.Proofs.ZeroMomentMeans
import QS.Proofs.ZeroMomentPhysics
import QS.Proofs.ZeroMomentTransport
import QS.Proofs.ZeroMomentReturn
import QS.Proofs.ZeroMomentQuartic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Assembly of `ZeroHessianMoments`.

The cubic and the identity return come from `PrimitiveRanks` (`Setting.zeroRank`). The constants
are common to the axis: `λ₀` and `γ` are values of spatial functions constant on `Γ`, and `E` is
transported from one reference parametrization since any two differ by a translation
(`IsAxisParam.exists_translate`). For each parametrization and initial shear `h` the shear is the
periodic primitive of `2y/w` with `m(0) = h` (`exists_periodic_primitive`, closing by
`shear_closes`); the means follow from the two equations by integration over one period
(`Solution.first_mean`, `Solution.second_mean`). The constants on the core are reduced to
transport identities in `QS.Proofs.ZeroMomentTransport`. The physical identities are proved in
`QS.Proofs.ZeroMomentPhysics`. -/

namespace QS.ZeroMoment

open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {A₀ Ψ₀ σ : ℝ}

/-- The energy constant is common to all parametrizations of the core. -/
theorem energy_translate (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η₀ η : ℝ → E3}
    {P₀ P : ℝ} (hη₀ : IsAxisParam Γ B η₀ P₀) (hη : IsAxisParam Γ B η P) {lam E : ℝ}
    (hE₀ : ∀ l, Moments.r (xf η₀) (yf η₀ lam) l = E - wf η₀ l / 4) :
    ∀ l, Moments.r (xf η) (yf η lam) l = E - wf η l / 4 := by
  obtain ⟨c, rfl⟩ := hη₀.exists_translate H.equilibrium H.subset hη
  intro l
  simp only [Moments.r, xf_translate, yf_translate, wf_translate]
  exact hE₀ (l + c)

/-- `w' = 2wx`. -/
theorem deriv_wf {η : ℝ → E3} (hs : ContDiff ℝ ∞ η) (hk : ∀ l, 0 < Frenet.curvature η l)
    (l : ℝ) : deriv (wf η) l = 2 * wf η l * xf η l := by
  have hd : DifferentiableAt ℝ (Frenet.curvature η) l :=
    (contDiff_curvature hs hk).differentiable (by simp) l
  have h := hd.hasDerivAt.mul hd.hasDerivAt
  have e : wf η = Frenet.curvature η * Frenet.curvature η := by
    funext t
    simp [wf, sq]
  rw [e, h.deriv]
  simp only [xf, Pi.mul_apply]
  field_simp [(hk l).ne']
  ring

/-- The moment data of one parametrization, for any initial shear. -/
theorem physicalMoments (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
    (hη : IsAxisParam Γ B η P) {lam γ E : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam)
    (hγ : ∀ x ∈ Γ, fderiv ℝ (parallelCurrentCoeff B) x (normalField B x) = γ)
    (hE : ∀ l, Moments.r (xf η) (yf η lam) l = E - wf η l / 4) (h : ℝ) :
    ∃ (m : ℝ → ℝ) (α β a₄ b₄ c₄ d₄ e₄ : ℝ),
      m 0 = h ∧ HasPhysicalMoments B Ψ η P A₀ E lam γ m α β a₄ b₄ c₄ d₄ e₄ := by
  have hs := H.contDiff_param hη
  have hk := H.curvature_pos hη
  have hper := hη.curve.periodic
  have hw : ∀ l, 0 < wf η l := fun l => pow_pos (hk l) 2
  have hg : ContDiff ℝ ∞ (fun l => 2 * yf η lam l / wf η l) :=
    (contDiff_const.mul (contDiff_yf hs hk lam)).div (contDiff_wf hs hk) fun l => (hw l).ne'
  have hgper : Function.Periodic (fun l => 2 * yf η lam l / wf η l) P := fun l => by
    simp only [periodic_yf hper lam l, periodic_wf hper l]
  obtain ⟨m, hm0, hmper, hms, hmd⟩ :=
    exists_periodic_primitive hg hgper (shear_closes H hη hlam) h
  obtain ⟨α, hα⟩ := exists_first_current H
  obtain ⟨β, hβ⟩ := exists_second_current H hη hlam hmd
  obtain ⟨a₄, b₄, c₄, d₄, e₄, hQ⟩ := exists_quartic H hη hlam hmd
  have hsol : IsPeriodicMomentSolution P E (2 * E ^ 2 - lam ^ 2 * E / 2) lam (lam - γ / 2) α β
      (3 / A₀ * b₄) (3 / A₀ * c₄) (3 / A₀ * d₄) (3 / A₀ * e₄) (wf η) (xf η) (yf η lam) m :=
    { period_pos := hη.curve.period_pos
      w_periodic := periodic_wf hper
      x_periodic := periodic_xf hper
      y_periodic := periodic_yf hper lam
      m_periodic := hmper
      w_smooth := contDiff_wf hs hk
      x_smooth := contDiff_xf hs hk
      y_smooth := contDiff_yf hs hk lam
      m_smooth := hms
      w_pos := hw
      energy_pos := by
        have h0 := hE 0
        have h1 := hw 0
        have h2 : 0 ≤ Moments.r (xf η) (yf η lam) 0 := by
          unfold Moments.r
          positivity
        linarith
      w_deriv := deriv_wf hs hk
      m_deriv := fun l => (hmd l).deriv
      energy := hE
      first := fun l => by rw [first_moment H hη hlam hE hmd hQ l, hα _ (hη.mem l)]
      second := fun l => by rw [second_moment H hη hlam hγ hE hmd hQ l, hβ l] }
  refine ⟨m, α, β, a₄, b₄, c₄, d₄, e₄, hm0, ?_⟩
  exact
    { smooth := hs
      unit_speed := hη.norm_deriv H.unit
      curvature_pos := hk
      current := fun l => hlam _ (hη.mem l)
      normal := fun l => by
        rw [hη.W_eq H.equilibrium H.subset H.unit]
        exact hγ _ (hη.mem l)
      binormal := fun l => binormal_current H _ (hη.mem l)
      first_current := fun l => (hα _ (hη.mem l)).symm
      second_current := fun l => (hβ l).symm
      quartic := hQ
      solution := hsol
      first_mean := Solution.first_mean hsol
      second_mean := Solution.second_mean hsol }

end QS.ZeroMoment

open QS QS.ZeroMoment in
public theorem QS.ZeroHessianMoments.proof : QS.ZeroHessianMoments := by
  intro U Γ B p s I hF Φ K Ψ A a A₀ Ψ₀ σ hC hS
  have H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ := ⟨hF, hC, hS⟩
  have hZ := H.zeroRank
  refine ⟨hZ.cubic, hZ.linear_return, ?_⟩
  obtain ⟨lam, hlam⟩ := H.exists_current
  obtain ⟨γ, hγ⟩ := exists_normal_current H
  obtain ⟨η₀, P₀, hη₀⟩ := H.exists_param
  obtain ⟨E, hE₀⟩ := exists_energy H hη₀ hlam
  refine ⟨E, lam, γ, fun η P hc hr hv h => ?_⟩
  have hη : IsAxisParam Γ B η P := ⟨hc, hr, hv⟩
  exact physicalMoments H hη hlam hγ (energy_translate H hη₀ hη hE₀) h
