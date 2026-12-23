module

public import QS.Proofs.CoreBinormalVector
import QS.Proofs.CoreVariationRows
import QS.Proofs.CoreVariationLaplace
import QS.Proofs.CoreVariationSixth
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Normalized fifth jets of the variations and sixth jet of u. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}

theorem Tube.Test.dom {T : Tube U Γ s I X Y} (h : T.Test P) {C : ℝ}
    (hC : ∀ᶠ y in 𝓝 x, |f y| ≤ C * jetNorm 5 X Y y) : P.Bounded f := by
  apply Scan.bounded_of_le (C := |C|)
  filter_upwards [P.near.eventually hC, h.norm] with z hz h1
  rw [abs_mul, abs_of_pos h1.1]
  refine (mul_le_mul_of_nonneg_left hz h1.1.le).trans ?_
  change z.2 * (C * jetNorm 5 X Y z.1) ≤ _
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg h1.1.le
    (jetNorm_nonneg _))).trans (mul_le_of_le_one_right (abs_nonneg _) h1.2)

theorem Tube.Test.jet {T : Tube U Γ s I X Y} (h : T.Test P) (hx : x ∈ W) (hW : IsOpen W)
    (hX : ContDiffOn ℝ ∞ X W) (hY : ContDiffOn ℝ ∞ Y W) (hf : ContDiffOn ℝ ∞ f W)
    (ho : IsLinOrder W 0 X Y f) : P.Jet W 5 f := by
  refine ⟨hx, hW, hf, fun l hl => Scan.order_ds_zero hx hW hX hY ho h.lower_zero
    (by omega), ?_⟩
  intro l hl
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds hx)
  have h5 : IsLinOrder W 5 X Y (ds l f) := (order_ds hW hX hY ho l).mono (by omega)
  obtain ⟨C, hc⟩ := h5.bound (isCompact_closedBall x r) hball
  exact h.dom (C := C) (eventually_of_mem (Metric.closedBall_mem_nhds x hr) hc)

structure Jets (P : Scan x) (W : Set E3) (B K : E3 → E3) (p : E3 → ℝ) (o e : E3) : Prop where
  lo : P.Reads (jetNorm 4 (varU B K o e) (varV B o e)) 0
  X : P.VJet W 5 (varU B K o e)
  Y : P.VJet W 5 (varV B o e)
  u : P.Jet W 6 (varu B K p o e)
  DX : ∀ i, P.Jet W 5 (dirB B (comp (varU B K o e) i))
  DY : ∀ i, P.Jet W 5 (dirB B (comp (varV B o e) i))

theorem jets (hS : Setting W B K p) (hΓ : IsAxisCircle Γ o e r)
    (hΓW : Γ ⊆ W) (hc : 0 < c) (fr : ∀ x ∈ Γ, IsKernelFrame B K p Ψ o e r c x)
    {T : Tube U Γ s I (varU B K o e) (varV B o e)} (hx : x ∈ Γ) (h : T.Test P) :
    Jets P W B K p o e := by
  have hX := hS.varU_smooth o e
  have hY := hS.varV_smooth o e
  have hW := hS.isOpen
  have ht {f : E3 → ℝ} := h.jet (f := f) (hΓW hx) hW hX hY
  obtain ⟨hu, hu0⟩ := scalar_zero_jet (d := 1) hS hΓ hΓW hc fr hx h.lower_zero
  have hu6 : P.Jet W 6 (varu B K p o e) := by
    refine ⟨hΓW hx, hW, hu.smooth, ?_, ?_⟩
    · intro l hl
      by_cases hd : l.length = 1 + 4
      · exact (hu0 l hd) ▸ hu.read l hd
      · exact hu.lower l (by omega)
    · obtain ⟨C, -, he⟩ := scalar_estimate hS hΓ hΓW hc fr 2
      intro l hl
      apply Scan.bounded_ds (hΓW hx) hW hu.smooth
      intro k hk
      exact h.dom (C := C) ((he.filter_mono (nhds_le_nhdsSet hx)).mono
        fun _ hy => hy k (hk.trans hl))
  refine ⟨h.lower_zero, fun i => ht (contDiffOn_comp hX i) (IsLinOrder.compX i),
    fun i => ht (contDiffOn_comp hY i) (IsLinOrder.compY i), hu6,
    fun i => ht (contDiffOn_dirB hW hS.field_smooth (contDiffOn_comp hX i))
      (hS.dirB_compU_order o e i), ?_⟩
  intro i
  have hi := contDiffOn_dirB hW hS.field_smooth (contDiffOn_comp hY i)
  have hp := hu6.pd_jet i
  have ha := ht (hi.add hp.smooth) (hS.dirB_compV_order o e i)
  exact (ha.sub hp).congr hi (.of_forall fun _ => add_sub_cancel_right _ _)

end QS.CoreBinormal
