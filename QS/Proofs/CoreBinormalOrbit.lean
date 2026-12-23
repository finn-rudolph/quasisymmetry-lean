module

public import QS.Proofs.CoreBinormalChain
import QS.Proofs.CoreVariationRows
import QS.Lib.FrenetCross
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Pushing a normalized sample around the action through a time that
may depend on the sample. The transported sample has the same jet bound. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}
variable {Φ : ℝ → E3 → E3} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    {t : ℝ}

theorem Tube.Test.move {T : Tube U Γ s I X Y} (ht : T.Test P)
    (hF : IsAngularFilling U Γ B p s I) (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hx : x ∈ Γ) (τ : E3 → ℝ) (hτ : ∀ y ∈ U, τ y ∈ Icc 0 (2 * Real.pi)) :
    ∃ t : ℝ, ∃ Q : Scan (Φ t x), T.Test Q ∧ Along P Φ τ t Q := by
  have hu := hF.equilibrium.isOpen.mem_nhds (hF.axis.1 hx)
  let time := fun z : E3 × ℝ => τ z.1
  have hmem : Icc 0 (2 * Real.pi) ∈ Ultrafilter.map time P.u :=
    (show ∀ᶠ z in (P.u : Filter (E3 × ℝ)), time z ∈ Icc 0 (2 * Real.pi) from
      (P.near.eventually hu).mono fun z hz => hτ _ hz)
  obtain ⟨t, -, ht'⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hmem
  rw [Ultrafilter.coe_map] at ht'
  have htend : Tendsto (fun z => (τ z.1, z.1)) (P.u : Filter (E3 × ℝ)) (𝓝 (t,x)) :=
    (show Tendsto time (P.u : Filter (E3 × ℝ)) (𝓝 t) from ht').prodMk_nhds P.near
  let F := fun z : E3 × ℝ => (Φ (τ z.1) z.1, z.2)
  have hm : Tendsto Prod.fst (Ultrafilter.map F P.u : Filter (E3 × ℝ)) (𝓝 (Φ t x)) := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    exact (smooth_action hC.extended.action hF.equilibrium.isOpen (hF.axis.1 hx) t
      ).continuousAt.tendsto.comp htend
  refine ⟨t, ⟨Ultrafilter.map F P.u, hm⟩, ?_, htend, ?_⟩
  · change (Ultrafilter.map F P.u : Filter (E3 × ℝ)) ≤ T.samples
    rw [Ultrafilter.coe_map]
    intro A hA
    change ∀ᶠ v in T.small, ∀ m, Tube.scale X Y (inside U Γ s v) m →
      ∀ y ∈ inside U Γ s v, (y,m) ∈ A at hA
    change ∀ᶠ z in (P.u : Filter (E3 × ℝ)), F z ∈ A
    apply ht.evt
    filter_upwards [hA] with v hv m hm' y hy
    exact hv m hm' _ (action_inside hC hy (τ y))
  · intro f a h
    change Tendsto _ (Ultrafilter.map F P.u : Filter (E3 × ℝ)) _ at h
    rw [Ultrafilter.coe_map, tendsto_map'_iff] at h
    exact h

theorem Scan.Jet.mono (h : P.Jet W d f) {V : Set E3} (hV : IsOpen V) (hx : x ∈ V)
    (hv : V ⊆ W) : P.Jet V d f := ⟨hx, hV, h.smooth.mono hv, h.lower, h.top⟩

theorem coeff_core (fr : IsKernelFrame B K p Ψ o e r c x) (hS : Setting W B K p) (hx : x ∈ W) :
    coeff B K o e x = 1 := by
  rw [coeff, ← fr.generator_eq]
  exact div_self (hS.pairing_ne x hx)

theorem proj_generator (hS : Setting W B K p) (fr : IsKernelFrame B K p Ψ o e r c x)
    (hj : P.VJet W 5 (varU B K o e)) {V : Set E3} (hv : IsOpen V) (hx : x ∈ V)
    (hV : V ⊆ W) (hne : ∀ y ∈ V, coeff B K o e y ≠ 0) :
    P.Jet V 5 (proj e K) ∧ ∀ l : List E3, l.length = 5 →
      P.sym (proj e K) l = P.sym (proj e (varU B K o e)) l := by
  have hf := (hj.proj (hS.varU_smooth o e) e).mono hv hx hV
  have hi := ((hS.coeff_smooth o e).mono hV).inv hne
  have he : (fun y => (coeff B K o e y)⁻¹ * proj e (varU B K o e) y) =ᶠ[𝓝 x] proj e K := by
    filter_upwards [hv.mem_nhds hx] with y hy
    rw [proj, varU, inner_sub_right, real_inner_smul_right, rotationField,
      real_inner_comm (cross e (y - o)) e, inner_cross_self_left, sub_zero, inv_mul_cancel_left₀ (hne y hy), proj]
  refine ⟨(hf.coeff hi).congr (proj_smooth (hS.generator_smooth.mono hV) e) he, ?_⟩
  intro l hl
  have hh := (hf.mul hi l hl).congr (ds_congr he _)
  rw [Pi.inv_apply, coeff_core fr hS (hV hx), inv_one, one_mul] at hh
  exact hh.eq

end QS.CoreBinormal
