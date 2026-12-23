module

public import QS.Proofs.ZeroJoinFixedData
import Mathlib.Topology.Order.LeftRightNhds

/-! Normalize by the maximum of F^(3/2 - loss) and the largest
six-component norm. The exponent is one at zero pairing.
A bad slab gives a strictly positive divisor even without assuming F > 0.
The lower bound at a maximizing point survives this choice of scale. -/

public section

namespace QS.Meridian.Fixed.Family

variable {k : Branch}

open Set Filter Topology
open scoped ContDiff

variable (b : Family k)

private theorem scale_norm (x : E3) (L : ℝ) (hL : 0 < L) :
    ‖b.state L x‖ = L⁻¹ * ‖b.state 1 x‖ := by
  have he : b.state L x = L⁻¹ • b.state 1 x := by
    funext i
    simp only [state, coeff, inv_one, one_smul, Pi.smul_apply]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]

private theorem normalize {ε η a : ℝ} (hη : 0 < η)
    (he : ∃ x ∈ b.D ε, η * b.F ε ^ a < ‖b.state 1 x‖) :
    ∃ (M : ℝ) (x : E3), (0 < M ∧ b.F ε ^ a ≤ M) ∧
      (∀ z ∈ b.D ε, ‖b.state M z‖ ≤ 1) ∧ x ∈ b.D ε ∧ min η 1 ≤ ‖b.state M x‖ := by
  obtain ⟨z,hz,hz'⟩ := he
  obtain ⟨x,hx,hm⟩ := (b.compact ε).exists_isMaxOn ⟨z,hz⟩
    ((b.state_cont 1).norm.mono (b.sub ε))
  have hF : 0 ≤ b.F ε ^ a := Real.rpow_nonneg (b.data.estimates.rapid.nonneg _) _
  have hx' : η * b.F ε ^ a < ‖b.state 1 x‖ := hz'.trans_le (hm hz)
  let M := max (b.F ε ^ a) ‖b.state 1 x‖
  have hM : 0 < M := lt_max_of_lt_right ((mul_nonneg hη.le hF).trans_lt hx')
  refine ⟨M,x,⟨hM,le_max_left _ _⟩,?_,hx,?_⟩
  · intro y hy
    rw [b.scale_norm _ _ hM, inv_mul_le_iff₀ hM, mul_one]
    exact le_trans (hm hy) (le_max_right _ _)
  · rw [b.scale_norm _ _ hM, le_inv_mul_iff₀ hM]
    unfold M
    rcases le_total (b.F ε ^ a) ‖b.state 1 x‖ with h | h
    · rw [max_eq_right h]
      exact mul_le_of_le_one_right (norm_nonneg _) (min_le_right _ _)
    · rw [max_eq_left h, mul_comm]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hF).trans hx'.le

/-- A common contradiction argument. For zero pairing take loss 1/2,
so the denominator is at least F. At nonzero pairing take η = 1. -/
theorem state_bound_of_zero (loss : ℝ) (hloss : 0 < loss) (hu : loss ≤ 1 / 2)
    (hz : ∀ (u : Scale k) (p : u.Pick),
      Tendsto (fun ε => u.state (u.M ε) (p.x ε)) u.filt (𝓝 0)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x ∈ b.D ε, ‖b.state 1 x‖ ≤ η * b.F ε ^ (3 / 2 - loss) := by
  let a := 3 / 2 - loss
  by_contra hn
  have he : ∃ᶠ ε in 𝓝[>] (0:ℝ), ∃ x ∈ b.D ε, η * b.F ε ^ a < ‖b.state 1 x‖ := by
    simpa only [Filter.Frequently, not_exists, not_and, not_lt] using hn
  obtain ⟨l,hl⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp he)
  obtain ⟨hsmall,hbad⟩ := le_inf_iff.mp hl
  choose! M x h using (show ∀ ε, (∃ z ∈ b.D ε, η * b.F ε ^ a < ‖b.state 1 z‖) →
      ∃ (M : ℝ) (x : E3), (0 < M ∧ b.F ε ^ a ≤ M) ∧
        (∀ z ∈ b.D ε, ‖b.state M z‖ ≤ 1) ∧ x ∈ b.D ε ∧ min η 1 ≤ ‖b.state M x‖ from
    fun _ hy => b.normalize hη hy)
  have he' : ∀ᶠ ε in (l : Filter ℝ), ∃ z ∈ b.D ε, η * b.F ε ^ a < ‖b.state 1 z‖ :=
    le_principal_iff.mp hbad
  let u : Scale k := ⟨b,l,hsmall,M,loss,hloss,hu,he'.mono (fun ε hε => (h ε hε).1),
    he'.mono (fun ε hε => (h ε hε).2.1)⟩
  let p : u.Pick := ⟨x,he'.mono (fun ε hε => (h ε hε).2.2.1)⟩
  have hz := (hz u p).norm
  rw [norm_zero] at hz
  exact (not_le.mpr (lt_min hη one_pos))
    (ge_of_tendsto hz (he'.mono fun ε hε => (h ε hε).2.2.2))

theorem coord {w : ℝ} {x : E3} (h : ‖b.state 1 x‖ ≤ w) (i : Fin 6) :
    ‖b.f.mode (b.y i) x b.n‖ ≤ w := by
  simpa only [state, coeff, inv_one, one_smul] using
    (norm_le_pi_norm (b.state 1 x) i).trans h

end QS.Meridian.Fixed.Family
