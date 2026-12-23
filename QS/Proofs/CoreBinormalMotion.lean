module

public import QS.Proofs.CoreBinormalReturn
public import QS.Proofs.CoreBinormalReduction
import QS.Proofs.CoreVariationRows
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The variation of E over one period is small on the selected circles.
Together with the return equation this gives the estimate for U in `Regime.U_small`. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}
variable {Φ : ℝ → E3 → E3} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    {t : ℝ}

theorem orbit_variation (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hS : Setting W B K p) (hWU : W ⊆ U) (hg : ContDiffOn ℝ ∞ g W)
    (hsub : ∀ y ∈ inside U Γ s t, y ∈ W ∧ rawL B p y ≠ 0)
    {m ε : ℝ} (he : 0 < ε)
    (hd : ∀ y ∈ inside U Γ s t, |m * surrogate B K p g y| ≤ ε / (2 * Real.pi))
    (hx : x ∈ inside U Γ s t) (hx0 : driftH B p x = 0)
    (τ : ℝ) (hτ : τ ∈ Icc 0 (2 * Real.pi)) :
    |m * g x| ≤ |m * g (Φ τ x)| + ε := by
  have ha := hC.extended.action
  have hxU := hWU (hsub x hx).1
  let F := fun z => m * g (Φ z x)
  let D := fun z => m * surrogate B K p g (Φ z x)
  have hh (z : ℝ) : HasDerivAt F (D z) z := by
    obtain ⟨hz, hn⟩ := hsub _ (action_inside hC hx z)
    have h0 := (action_drift hF hC hS hxU z hz).trans hx0
    have hc := (differentiableAt_of_contDiffOn hS.isOpen hg hz).hasFDerivAt.comp_hasDerivAt z
      (ha.velocity x hxU z)
    rw [fderiv_eq_dirB, surrogate_eq hS hz hn h0] at hc
    exact hc.const_mul m
  have hb (z) (_ : z ∈ Ico 0 (2 * Real.pi)) : ‖D z‖ ≤ ε / (2 * Real.pi) := by
    rw [Real.norm_eq_abs]
    exact hd _ (action_inside hC hx z)
  have hh' := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun z _ => (hh z).hasDerivWithinAt) hb τ hτ
  rw [Real.norm_eq_abs, sub_zero] at hh'
  have hm : |F τ - F 0| ≤ ε :=
    hh'.trans ((mul_le_mul_of_nonneg_left hτ.2 (by positivity)).trans
      (div_mul_cancel₀ ε (by positivity : 2 * Real.pi ≠ 0)).le)
  have hz : F 0 = m * g x := by unfold F; rw [ha.zero x hxU]
  rw [← hz]
  change |F 0| ≤ |F τ| + ε
  linarith [abs_sub_abs_le_abs_sub (F 0) (F τ), abs_sub_comm (F 0) (F τ)]

theorem Regime.U_small (H : Regime U Γ s I W B K p Ψ o e r c)
    (hF : IsAngularFilling U Γ B p s I) (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hWU : W ⊆ U) (hrank : ∀ x ∈ Γ, primitiveRank Ψ x = 1) :
    H.tube.Tiny (mainCoeff o e r (varU B K o e)) := by
  let E := mainCoeff o e r (varU B K o e)
  have hS := H.setting
  have hs := main_smooth hS.isOpen (hS.varU_smooth o e) o e r
  have hnear : ∀ᶠ y in 𝓝ˢ Γ, y ∈ W ∧ rawL B p y ≠ 0 := by
    refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
    have hm := hS.isOpen.mem_nhds (H.incl hx)
    exact (eventually_mem_set.mpr hm).and
      (((rawL_smooth hS).continuousOn.continuousAt hm).eventually_ne
        (binormal_core (H.frame x hx) H.circle hx H.pos).1)
  apply H.reduce hF hC hWU hrank
  intro ε hε
  change ∀ᶠ z in H.tube.samples, driftH B p z.1 = 0 → |z.2 * E z.1| ≤ ε
  apply eventually_ultra
  intro u hu
  obtain ⟨x, hx, hx'⟩ := H.tube.capture u hu
  let P : Scan x := ⟨u, hx'⟩
  have ht : H.tube.Test P := hu
  obtain ⟨τ, hτ, hz⟩ := H.rolle_sample hF hC hWU hx ht
  have horb : ∀ᶠ z in (P.u : Filter (E3 × ℝ)), driftH B p z.1 = 0 →
      |z.2 * E z.1| ≤ |z.2 * E (Φ (τ z.1) z.1)| + ε / 2 := by
    apply ht.evt
    filter_upwards [H.tube.near hnear, H.K_small.uniform (ε := ε / 2 / (2 * Real.pi))
      (by positivity)] with t hv hd m hm y hy h0
    exact orbit_variation hF hC hS hWU hs hv (half_pos hε) (hd m hm) hy h0 _
      (hτ y (hWU (hv y hy).1))
  have hsmall := Metric.tendsto_nhds.mp hz _ (half_pos hε)
  simp only [Real.dist_eq, sub_zero] at hsmall
  filter_upwards [horb, hsmall] with z h1 h2 h0
  exact (h1 h0).trans ((add_le_add_left h2.le _).trans (by linarith))

end QS.CoreBinormal
