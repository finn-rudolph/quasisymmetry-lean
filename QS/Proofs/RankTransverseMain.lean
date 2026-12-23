module

public import QS.Statements.TransverseKernelRigidity
public import QS.Proofs.RankTransverseSpec
import QS.Proofs.RankTransverseInvariant
import QS.Proofs.RankTransverseData
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Assembly of `TransverseKernelRigidity` (`statements/TransverseKernelRigidity.md`) from the two
local steps of `RankTransverseSpec`.

* Local laws: near a point of `DK ≠ 0` either `G ≡ 0` on a small interval (zero
  arc, `zero_law`) or `G > 0` on a smaller interval (`MovingLaw`).
* `deriv_eq_zero_of_laws`: periodicity forces `K`, hence `k`, constant.
* Constant torsion: `Dτ = 0` on every interval with `G ≡ 0` (there `T = 0`) and on
  every interval with `G > 0` (`ConstantState`); by continuity everywhere. -/

public section

namespace QS.RankTransverse

open Set RankOne
open scoped ContDiff

theorem localLaws (moving : MovingLaw) {d : Data} (hV : d.c.InV) (hreg : d.RegularOn univ)
    (hric : d.RiccatiOn univ) (hrows : d.TransverseRowsOn univ) : LocalLaws d.K := by
  intro x hx ε hε
  have hdK : Continuous (deriv d.K) := (K_contDiff hreg).continuous_deriv (by simp)
  obtain ⟨ρ, hρ, hρ'⟩ := eventually_Ioo (hdK.continuousAt.eventually_ne hx)
  have hε' : 0 < min ε ρ := lt_min hε hρ
  rcases dense_alt (G_continuous hreg) (G_nonneg d) x (min ε ρ) with h0 | ⟨y, δ, hδ, hsub, hpos⟩
  · exact ⟨x - min ε ρ, x + min ε ρ, by linarith, Ioo_mono_radius (min_le_left _ _),
      zero_law hV hreg (fun l _ => hric l trivial) h0⟩
  · obtain ⟨c, e, hce, hsub', F, hF, hlaw⟩ := moving d (y - δ) (y + δ) (by linarith) hV hreg
      (fun l _ => hric l trivial) (fun l _ => hrows l trivial) hpos
      (fun l hl => hρ' l (Ioo_mono_radius (min_le_right _ _) (hsub hl)))
    exact ⟨c, e, hce, (hsub'.trans hsub).trans (Ioo_mono_radius (min_le_left _ _)), F, hF, hlaw⟩

theorem torsion_deriv_zero (cstate : ConstantState) {d : Data} (hV : d.c.InV)
    (hreg : d.RegularOn univ) (hric : d.RiccatiOn univ) (hrows : d.TransverseRowsOn univ)
    (hkc : ∀ l, d.k l = d.k 0) : ∀ x, deriv d.τ x = 0 := by
  intro x
  by_contra hx
  have hdτ : Continuous (deriv d.τ) := (τ_contDiff hreg).continuous_deriv (by simp)
  obtain ⟨ρ, hρ, hρ'⟩ := eventually_Ioo (hdτ.continuousAt.eventually_ne hx)
  have hdk : ∀ l, deriv d.k l = 0 := fun l => by
    have : d.k = fun _ => d.k 0 := funext hkc
    rw [this, deriv_const]
  rcases dense_alt (G_continuous hreg) (G_nonneg d) x ρ with h0 | ⟨y, δ, hδ, hsub, hpos⟩
  · apply hx
    have hmem : Ioo (x - ρ) (x + ρ) ∈ nhds x := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    have heq : d.τ =ᶠ[nhds x] fun _ => d.c.I - d.c.b / d.k 0 ^ 2 := by
      filter_upwards [hmem] with l hl
      have hT : d.τ l - d.c.I + d.c.b / d.K l = 0 := (pD_T_of_G d (h0 l hl)).2
      have hK : d.K l = d.k 0 ^ 2 := by rw [K_eq]; simp only [hkc l]
      rw [hK] at hT
      linarith
    rw [heq.deriv_eq, deriv_const]
  · obtain ⟨z, hz, hz0⟩ := cstate d (y - δ) (y + δ) (by linarith) hV hreg
      (fun l _ => hric l trivial) (fun l _ => hrows l trivial) hpos (fun l _ => hdk l)
    exact hρ' z (hsub hz) hz0

/-- `TransverseKernelRigidity` from the local speed law and constant-curvature conclusion. -/
theorem rigidity_of (moving : MovingLaw) (cstate : ConstantState) :
    TransverseKernelRigidity := by
  intro d L hV hreg hper hric hrows
  have hK := K_contDiff hreg
  have hdK := deriv_eq_zero_of_laws hK hper.positive (K_periodic hper)
    (localLaws moving hV hreg hric hrows)
  have hKc := is_const_of_deriv_eq_zero (hK.differentiable (by simp)) hdK
  have hkc : ∀ l, d.k l = d.k 0 := by
    intro l
    have h1 : d.k l ^ 2 = d.k 0 ^ 2 := hKc l 0
    have h2 := hreg.positive l trivial
    have h3 := hreg.positive 0 trivial
    nlinarith [sq_nonneg (d.k l - d.k 0), sq_nonneg (d.k l + d.k 0)]
  have hτ := torsion_deriv_zero cstate hV hreg hric hrows hkc
  have hτc := is_const_of_deriv_eq_zero ((τ_contDiff hreg).differentiable (by simp)) hτ
  exact ⟨d.k 0, d.τ 0, hreg.positive 0 trivial, fun l _ => ⟨hkc l, hτc l 0⟩⟩

/-- `TransverseKernelRigidity` from `MovingInvariants` and `ConstantInvariants`. -/
theorem rigidity_of_invariants (moving : MovingInvariants) (cstate : ConstantInvariants) :
    TransverseKernelRigidity :=
  rigidity_of (movingLaw_of_invariants moving) (constantState_of_invariants cstate)

end QS.RankTransverse
