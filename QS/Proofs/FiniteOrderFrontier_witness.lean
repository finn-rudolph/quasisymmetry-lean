module

public import QS.Statements.FiniteOrderFrontier_witness
public import QS.Statements.FiniteOrderCommonLine_witness
import QS.Proofs.JointBoozerFamily
import QS.Proofs.CircularVacuumExistence
import QS.Proofs.CircularVacuumCollar
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace QS

open Filter Topology JointBoozer

/-- The circular Cauchy construction in statements/FiniteOrderFrontier.md gives dF = r ds
with nonconstant r on the join: the analytic hodograph solution from Cauchy–Kovalevskaya
(`exists_circularVacuumSolution`) and the vacuum collar built from it
(`circularVacuumCollar_of_solution`). -/
private theorem circularVacuumCollar :
    ∃ (V : Set E3) (B : E3 → E3) (s : E3 → ℝ) (I : Set ℝ)
      (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3),
      FrontierSetting V B (fun _ => 0) s I X M N Φ Z o e 0 ∧
      MatchesRotationOn V s (I ∩ Set.Iio 0) Z o e ∧
      (∀ x ∈ V, angularPairing B Z x = 0) ∧ (∀ x ∈ leaf V s 0, strengthSq B x = 1) ∧
      ∃ r : E3 → ℝ, (∀ x ∈ leaf V s 0, fderiv ℝ (strengthSq B) x = r x • fderiv ℝ s x) ∧
        ∃ x ∈ leaf V s 0, ∃ y ∈ leaf V s 0, r x ≠ r y := by
  obtain ⟨δ, Y, h⟩ := exists_circularVacuumSolution
  exact circularVacuumCollar_of_solution h

public theorem FiniteOrderFrontier_witness.below : FiniteOrderCommonLine_witness := by
  obtain ⟨V, B, s, I, X, M, N, Φ, Z, o, e, h, below, pairing, unit, r, df, x, hx, y, hy, ne⟩ :=
    circularVacuumCollar
  have lab := h.band.label
  have fam := h.translation.family
  have chart := fam.chart 0 h.mem
  refine ⟨V, B, s, I, X, M, N, Φ, Z, o, e, h, below, pairing, unit, ?_, ?_⟩
  · intro j hj u w
    have hj0 := Nat.eq_zero_of_le_zero hj
    rw [hj0, iteratedDeriv_zero, iteratedDeriv_zero,
      unit _ (chart_mem chart u), unit _ (chart_mem chart w)]
  · have dr (u : ℝ × ℝ) : deriv (fun t => strengthSq B (X t u)) 0 = r (X 0 u) := by
      have hu := chart_mem chart u
      have nh := lab.isOpen.mem_nhds hu.1
      have du : DifferentiableAt ℝ (fun t : ℝ => (t, u)) 0 :=
        differentiableAt_id.prodMk (differentiableAt_const u)
      have dX : DifferentiableAt ℝ (fun t => X t u) 0 := by
        change DifferentiableAt ℝ (Function.uncurry X ∘ fun t => (t, u)) 0
        exact ((family_contDiffAt lab.interval_open fam h.mem u).differentiableAt
          (by simp)).comp (0 : ℝ) du
      have ds := (lab.smooth.contDiffAt nh).differentiableAt (by simp)
      have dF : DifferentiableAt ℝ (strengthSq B) (X 0 u) :=
        ((h.band.equilibrium.field_smooth.contDiffAt nh).norm_sq ℝ).differentiableAt (by simp)
      have eq : (fun t => s (X t u)) =ᶠ[𝓝 0] id := by
        filter_upwards [lab.interval_open.mem_nhds h.mem] with t ht
        exact (chart_mem (fam.chart t ht) u).2
      have one := (ds.hasFDerivAt.comp_hasDerivAt 0 dX.hasDerivAt).deriv.symm.trans
        (eq.deriv_eq.trans (hasDerivAt_id (0 : ℝ)).deriv)
      refine (dF.hasFDerivAt.comp_hasDerivAt 0 dX.hasDerivAt).deriv.trans ?_
      rw [df _ hu, smul_apply, one, smul_eq_mul, mul_one]
    rw [← chart.range_eq] at hx hy
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := hy
    intro jet
    have eq := jet 1 le_rfl u w
    rw [iteratedDeriv_one, iteratedDeriv_one, dr u, dr w] at eq
    exact ne eq

public theorem FiniteOrderFrontier_witness.proof : FiniteOrderFrontier_witness := by
  obtain ⟨V, B, s, I, X, M, N, Φ, Z, o, e, h, _, rest⟩ := FiniteOrderFrontier_witness.below
  exact ⟨V, B, s, I, X, M, N, Φ, Z, o, e, h, rest⟩

end QS
