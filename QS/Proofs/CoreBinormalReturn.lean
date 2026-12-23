module

public import QS.Proofs.CoreBinormalOrbit
import QS.Proofs.CoreVariationRows
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The return equation forces a small main coefficient somewhere on each
action orbit. Rolle's time is selected after fixing the initial direction.
The chain rule and total pressure invariance identify the normal component. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}
variable {Φ : ℝ → E3 → E3} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    {t : ℝ}

namespace Regime

variable (H : Regime U Γ s I W B K p Ψ o e r c)

include H in
theorem family_near (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) (hWU : W ⊆ U) :
    ∃ V R : Set E3, Γ ⊆ V ∧ Γ ⊆ R ∧ R ⊆ W ∧ Family V R Φ ∧
      ∀ y ∈ R, coeff B K o e y ≠ 0 := by
  let R := W ∩ (coeff B K o e) ⁻¹' Ioi 0
  have hS := H.setting
  have hr : IsOpen R :=
    (hS.coeff_smooth o e).continuousOn.isOpen_inter_preimage hS.isOpen isOpen_Ioi
  have hΓ : Γ ⊆ R := fun y hy => ⟨H.incl hy,
    show 0 < coeff B K o e y by rw [coeff_core (H.frame y hy) hS (H.incl hy)]; exact zero_lt_one⟩
  obtain ⟨t, ht, he⟩ := hF.shrinking R hr hΓ
  have hv : interior (inside U Γ s t) ⊆ U :=
    interior_subset.trans (he.trans (inter_subset_left.trans hWU))
  refine ⟨interior (inside U Γ s t), R, (hF.enclosed t ht).2, hΓ, inter_subset_left,
    ⟨isOpen_interior, hr, hC.extended.action.smooth.mono (prod_mono_right hv),
      fun t _ hy => he (action_inside hC (interior_subset hy) t)⟩,
    fun y hy => (show 0 < coeff B K o e y from hy.2).ne'⟩

theorem transported (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hx : x ∈ Γ) {Q : Scan (Φ t x)} (ht : H.tube.Test Q) :
    Q.sym (proj e (varU B K o e))
      ((List.replicate 5 (inward o r x)).map (fderiv ℝ (Φ t) x)) =
    amplitude Q (varU B K o e) (inward o r (Φ t x)) e := by
  have hy := action_core hC hx t
  have hv := (H.formX hy ht).slots e
  have hj := (H.jet hy ht).X.proj (H.setting.varU_smooth o e) e
  rw [hv.all hj (by simp), List.map_replicate, List.map_replicate,
    H.action_normal hF hC hx t, List.prod_replicate, one_pow, one_mul, amplitude]

theorem rolle_sample (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hWU : W ⊆ U) (hx : x ∈ Γ) (ht : H.tube.Test P) :
    ∃ τ : E3 → ℝ, (∀ y ∈ U, τ y ∈ Icc 0 (2 * Real.pi)) ∧
      P.Reads (fun y => mainCoeff o e r (varU B K o e) (Φ (τ y) y)) 0 := by
  obtain ⟨V, R, hΓV, hΓR, hRW, hfamily, hne⟩ := H.family_near hF hC hWU
  let l := List.replicate 5 (inward o r x)
  have hU := hF.equilibrium.isOpen
  have hchoose (y : E3) : ∃ t ∈ Icc 0 (2 * Real.pi),
      y ∈ U → ds l (fun z => proj e K (Φ t z)) y = 0 := by
    by_cases hy : y ∈ U
    · obtain ⟨t, ht, hz⟩ := height_rolle hC.extended.action hU hy o e l
      exact ⟨t, ht, fun _ => hz⟩
    · exact ⟨0, ⟨le_rfl, by positivity⟩, fun h => (hy h).elim⟩
  choose τ hτ hzero using hchoose
  obtain ⟨t, Q, hQ, ha⟩ := ht.move hF hC hx τ (fun y _ => hτ y)
  have hy := action_core hC hx t
  have j := H.jet hy hQ
  obtain ⟨hk, hk'⟩ := proj_generator H.setting (H.frame _ hy) j.X
    hfamily.target (hΓR hy) hRW hne
  have hh := ha.leading hfamily (hΓV hx) hk (l := l) (List.length_replicate ..)
  have hv := hh.unique ((P.reads_zero).congr (eventually_of_mem (hU.mem_nhds (hF.axis.1 hx))
    fun y h => (hzero y h).symm))
  rw [hk' _ (by simp [l]), H.transported hF hC hx hQ] at hv
  have hb := main_read j.X (H.setting.varU_smooth o e) o e r
  rw [hv] at hb
  exact ⟨τ, fun y _ => hτ y, ha.pass hb⟩

end Regime
end QS.CoreBinormal
