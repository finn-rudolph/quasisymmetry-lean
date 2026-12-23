module

public import QS.Defs.QuasisymmetricFilling
public import QS.Proofs.FillingExampleFillings
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Lemmas for the witness of `QS.Rigidity`.

A primitive representation excludes constant strength, and its chart serves as preferred
angles when the pair is `(1, 0)`. The inverse of the normalized primitive of a smooth positive
periodic weight is smooth, so the strength profile of the resonant chart is smooth. -/

public section

namespace QS

variable {S : Set E3} {B : E3 → E3} {s : E3 → ℝ} {X : ℝ × ℝ → E3} {M N : ℤ} {b : ℝ → ℝ}
  {o e : E3} {r : ℝ}

/-- A level with a primitive representation does not have constant strength. -/
theorem IsPrimitiveRepresentation.not_hasConstantStrength
    (h : IsPrimitiveRepresentation S B s X M N b) : ¬ HasConstantStrength S B := by
  intro hc
  obtain ⟨hchart, hcop, -, ⟨u, v, huv⟩, hb⟩ := h
  obtain ⟨c, d, hcd⟩ : ∃ c d : ℤ, M * c + N * d = 1 := by
    have hg : Int.gcd M N = 1 := hcop
    have := Int.gcd_eq_gcd_ab M N
    rw [hg] at this
    exact ⟨Int.gcdA M N, Int.gcdB M N, by exact_mod_cast this.symm⟩
  have hcd' : (M : ℝ) * c + (N : ℝ) * d = 1 := by exact_mod_cast hcd
  have key : ∀ a : ℝ, b a = ‖B (X (a * c, -(a * d)))‖ := fun a => by
    rw [hb]; congr 1; simp only; linear_combination (-a) * hcd'
  apply huv
  rw [key u, key v]
  exact hc _ (hchart.range_eq ▸ Set.mem_range_self _) _ (hchart.range_eq ▸ Set.mem_range_self _)

/-- A representation with pair `(1, 0)` in the preferred marking gives preferred angles. -/
theorem IsPrimitiveRepresentation.hasPreferredPhase
    (h : IsPrimitiveRepresentation S B s X 1 0 b) (hmark : IsPreferredMarking B o e r X) :
    HasPreferredPhase S B s o e r :=
  ⟨X, b, h.1, hmark, h.2.2.1, fun u => by simpa using h.2.2.2.2 u⟩

end QS

namespace QS.FillingExample

open Real
open scoped ContDiff

/-- The inverse of the normalized primitive of a smooth positive periodic weight is smooth. -/
theorem contDiff_reparam_infty {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hp : Function.Periodic w (2 * π)) (hpos : ∀ x, 0 < w x) : ContDiff ℝ ∞ (reparam w) := by
  have hc := hw.continuous
  have hd : deriv (reparam w) = reparamDeriv w :=
    funext fun y => (hasDerivAt_reparam hc hp hpos y).deriv
  have hP := prim_period_pos hc hpos
  have key : ∀ n : ℕ, ContDiff ℝ n (reparam w) := by
    intro n
    induction n with
    | zero => exact (contDiff_reparam hc hp hpos).of_le (by norm_num)
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      refine ⟨fun y => (hasDerivAt_reparam hc hp hpos y).differentiableAt, by simp, ?_⟩
      rw [hd]
      unfold reparamDeriv
      refine ContDiff.inv (contDiff_const.mul ((hw.of_le ?_).comp ih)) ?_
      · exact_mod_cast le_top
      · intro y
        have := hpos (reparam w y)
        positivity
  exact contDiff_infty.2 key

variable {r : ℝ}

theorem contDiff_rho_infty (hr0 : 0 ≤ r) (hr1 : r < 1) : ContDiff ℝ ∞ (rho r) := by
  unfold rho
  exact (contDiff_const.add (contDiff_const.mul contDiff_cos)).sqrt
    fun α => (one_add_pos hr0 hr1 α).ne'

theorem contDiff_resWeight_infty (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ContDiff ℝ ∞ (resWeight r) := by
  unfold resWeight
  exact ((contDiff_rho_infty hr0 hr1).pow 3).inv fun α => (pow_pos (rho_pos hr0 hr1 α) 3).ne'

/-- The strength profile of the resonant chart is smooth. -/
theorem contDiff_resStrength (hr0 : 0 ≤ r) (hr1 : r < 1) : ContDiff ℝ ∞ (resStrength r) := by
  unfold resStrength
  exact ((contDiff_rho_infty hr0 hr1).comp (contDiff_reparam_infty
    (contDiff_resWeight_infty hr0 hr1) resWeight_periodic (resWeight_pos hr0 hr1))).inv
    fun θ => (rho_pos hr0 hr1 _).ne'

end QS.FillingExample
