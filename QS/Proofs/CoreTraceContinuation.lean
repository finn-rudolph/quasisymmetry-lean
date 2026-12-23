module

public import QS.Proofs.CoreVariationCommute
import QS.Proofs.CoreTraceAbsorb

/-! Strong unique continuation for a finite array in three dimensions.
This applies to the array of jets in `CoreTraceLocal`. -/

public section
namespace QS.CoreTrace
open Set Topology Filter CoreVariation
open scoped ContDiff

/-- For a Laplacian system with bounded lower order terms, vanishing to
infinite order at a single point implies vanishing near that point.
The proof uses the weight `(exp(s)/s)^n`, where s is squared distance.
The flux extends across the pole by flatness. After absorbing the lower
orders, the normalized inner integral is at most a constant times 2⁻ⁿ. -/
theorem unique_continuation {ι : Type} [Fintype ι] (Y : ι → E3 → ℝ) {O : Set E3}
    (hO : IsOpen O) {x₀ : E3} (hx₀ : x₀ ∈ O) (hY : ∀ i, ContDiffOn ℝ ∞ (Y i) O)
    (hflat : ∀ i (m : ℕ), iteratedFDeriv ℝ m (Y i) x₀ = 0) (C : ℝ)
    (hineq : ∀ y ∈ O,
      ∑ i, |lap (Y i) y| ≤ C * ∑ i, (|Y i y| + ∑ j : Fin 3, |pd j (Y i) y|)) :
    ∃ O' : Set E3, IsOpen O' ∧ x₀ ∈ O' ∧ O' ⊆ O ∧ ∀ y ∈ O', ∀ i, Y i y = 0 := by
  obtain ⟨f,R,hR,hsub,ht,he⟩ := Radial.localize hO hx₀ Y hY hflat
  have hb := Radial.local_bound (C := C) he (fun y hy => hineq y (hsub hy))
  have hv := ht.vanishing hR hb
  obtain ⟨δ,hδ,hv'⟩ := Metric.eventually_nhds_iff.mp hv
  refine ⟨Metric.ball x₀ R ∩ Metric.ball x₀ δ, Metric.isOpen_ball.inter Metric.isOpen_ball,
    ⟨Metric.mem_ball_self hR, Metric.mem_ball_self hδ⟩, inter_subset_left.trans hsub,
    fun y hy i => ?_⟩
  exact (he i hy.1).symm.trans (hv' hy.2 i)

end QS.CoreTrace
