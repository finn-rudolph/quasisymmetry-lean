module

public import QS.Statements.AnalyticIntervalRigidity_witness
import QS.Proofs.FillingBand_witness
import QS.Proofs.FillingExampleFillings
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The witness of the interval theorem

The varying-pressure filling has the polynomial label
`s = (q − 1)² + q z²` with `q = x² + y²`. Its field is a rational function
whose only denominator is `q`, and `q > 1/2` on the domain, so both are
analytic there. Its surfaces with labels in `(0, 1/4)` are quasisymmetric,
and its pressure is not constant. -/

namespace QS

open FillingExample

private theorem analytic_coord (i : Fin 3) (x : E3) : AnalyticAt ℝ (fun y : E3 => y i) x :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).analyticAt x

private theorem analytic_s (x : E3) : AnalyticAt ℝ s x := by
  have h0 := analytic_coord 0 x
  have h1 := analytic_coord 1 x
  have h2 := analytic_coord 2 x
  unfold s q
  exact ((((h0.pow 2).add (h1.pow 2)).sub analyticAt_const).pow 2).add
    (((h0.pow 2).add (h1.pow 2)).mul (h2.pow 2))

private theorem analytic_varying {x : E3} (hx : q x ≠ 0) : AnalyticAt ℝ varying x := by
  have h0 := analytic_coord 0 x
  have h1 := analytic_coord 1 x
  have h2 := analytic_coord 2 x
  have hq : AnalyticAt ℝ q x := by unfold q; exact (h0.pow 2).add (h1.pow 2)
  have e : varying = fun y => (-2 * y 0 * y 2 - y 1 / q y) • EuclideanSpace.single 0 (1 : ℝ) +
      ((-2 * y 1 * y 2 + y 0 / q y) • EuclideanSpace.single 1 (1 : ℝ) +
        (4 * (q y - 1) + 2 * y 2 ^ 2) • EuclideanSpace.single 2 (1 : ℝ)) := by
    funext y; ext i; fin_cases i <;> simp [varying]
  rw [e]
  have k0 : AnalyticAt ℝ (fun y : E3 => -2 * y 0 * y 2 - y 1 / q y) x :=
    ((analyticAt_const.mul h0).mul h2).sub (h1.div hq hx)
  have k1 : AnalyticAt ℝ (fun y : E3 => -2 * y 1 * y 2 + y 0 / q y) x :=
    ((analyticAt_const.mul h1).mul h2).add (h0.div hq hx)
  have k2 : AnalyticAt ℝ (fun y : E3 => 4 * (q y - 1) + 2 * y 2 ^ 2) x :=
    (analyticAt_const.mul (hq.sub analyticAt_const)).add (analyticAt_const.mul (h2.pow 2))
  have c : ∀ v : E3, AnalyticAt ℝ (fun _ : E3 => v) x := fun v => analyticAt_const
  exact (k0.smul (c _)).add ((k1.smul (c _)).add (k2.smul (c _)))

public theorem AnalyticIntervalRigidity_witness.proof : AnalyticIntervalRigidity_witness := by
  intro p₀
  obtain ⟨hQ, hp⟩ := FillingBand_witness.proof p₀
  have hI : IsBandInterval (s '' (U \ Γ)) I := by
    rw [image_s]
    exact ⟨Set.Subset.rfl, isOpen_Ioo, Set.ordConnected_Ioo, Set.nonempty_Ioo.mpr (by norm_num)⟩
  exact ⟨⟨hQ.solid, hQ.equilibrium, hQ.nonzero, hQ.axis, hQ.label⟩,
    fun _ hx => analytic_varying (q_pos hx).ne', fun x _ => analytic_s x, hI,
    fun t ht => hQ.quasisymmetric t (hI.1 ht), hp⟩

end QS
