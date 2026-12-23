module

public import QS.Statements.FlatFrontierEstimates_witness
import QS.Proofs.JointBoozerChange
import QS.Proofs.UnitShellCollar
import QS.Proofs.UnitShellExistence
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace QS

open Filter Topology JointBoozer

/-- The unit-strength shell in regular flux with rotation in joint angles and its reference product
chart. `UnitShell.exists_valid` gives analytic existence and `UnitShell.Valid.collar` gives the
geometric construction. -/
private theorem unitStrengthCollar :
    ∃ d : FlatCollar, d.Valid ∧ d.t₀ = 0 ∧ Set.EqOn d.s d.Ψ d.V ∧
      Set.EqOn d.Z (rotationField d.o d.e) d.V ∧
      ∀ x ∈ d.V, strengthSq d.B x = 1 ∧ angularPairing d.B d.Z x ≠ 0 := by
  obtain ⟨S, hS⟩ := UnitShell.exists_valid
  exact hS.collar

public theorem FlatFrontierEstimates_witness.proof : FlatFrontierEstimates_witness := by
  obtain ⟨d, hd, zero, label, rot, unit⟩ := unitStrengthCollar
  refine ⟨d, hd, zero, label, rot, unit, ?_, ?_⟩
  · intro n j _ u w
    have h := hd.frontier
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [h.band.label.interval_open.mem_nhds h.mem] with t ht
    have chart := h.translation.family.chart t ht
    exact (unit _ (chart_mem chart u).1).1.trans (unit _ (chart_mem chart w).1).1.symm
  · intro τ hτ
    obtain ⟨x, ⟨y, hy, rfl⟩, eq⟩ := (hd.maximum τ hτ).1
    have hb : y ∈ d.box := ⟨⟨(neg_nonpos.mpr hd.width.le).trans hy.1.1,
      hy.1.2.trans hτ.2⟩, trivial⟩
    have hv := hd.sub (hd.chart y hb).2.2.1
    rw [← eq]
    change ‖d.Z (d.χ y) - rotationField d.o d.e (d.χ y)‖ = 0
    rw [rot hv, sub_self, norm_zero]

end QS
