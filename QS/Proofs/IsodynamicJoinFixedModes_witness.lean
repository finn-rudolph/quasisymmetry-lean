module

public import QS.Statements.IsodynamicJoinFixedModes_witness
import QS.Proofs.IsodynamicJoinInputs_witness
import QS.Proofs.ZeroJoinSlab
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace QS

open Filter Topology

namespace IsoJoin.Vacuum

variable {d : IsoJoin} {m : ℝ} (h : d.Vacuum m)
include h

public theorem mean_eq : Set.EqOn d.mean d.Ψ d.V := by
  intro x hx
  have act := h.valid.action
  have hK : Set.EqOn d.K (rotationField d.o d.e) d.V := fun _ _ => congrFun h.rotation _
  have stable := rotatePoint_mem_leaf act.action h.valid.unit act.label_invariant
    (t₀ := d.s x) (o := d.o) (e := d.e) (fun _ hy => hK hy.1)
  apply orbitMean_eq_of_const stable _ (show x ∈ leaf d.V d.s (d.s x) from ⟨hx, rfl⟩)
  intro z hz
  rw [h.primitive, hz.2]

public theorem adapted : d.Adapted (fun _ => m) d.V := by
  have act := h.valid.action
  have lab := h.valid.band.label
  have grad (x : E3) (hx : x ∈ d.V) : gradient d.Ψ x ≠ 0 := by
    rw [h.primitive]
    exact lab.regular x hx
  refine ⟨fun _ hx => hx.1, Set.Subset.rfl, lab.isOpen, ?_, ?_,
    act.primitive.smooth.congr h.mean_eq, ?_, grad, fun _ _ => contDiffAt_const,
    fun _ _ => contDiffAt_const, fun _ _ => (congrFun h.pairing _).symm⟩
  · intro x hx φ
    rw [← flow_eq_rotatePoint act.action h.valid.unit
      (show Set.EqOn d.K (rotationField d.o d.e) d.V from fun _ _ => congrFun h.rotation _)
      x hx φ]
    exact act.action.image_eq φ ▸ Set.mem_image_of_mem (d.Φ φ) hx
  · intro x hx
    rw [IsoJoin.R, ← h.rotation]
    exact act.action.nonzero x hx
  · intro x hx
    have eq : d.mean =ᶠ[𝓝 x] d.Ψ := h.mean_eq.eventuallyEq_of_mem (lab.isOpen.mem_nhds hx)
    rw [eq.gradient_eq]
    exact grad x hx

end IsoJoin.Vacuum

public theorem IsodynamicJoinFixedModes_witness.proof : IsodynamicJoinFixedModes_witness := by
  obtain ⟨d, _, h, _⟩ := IsoJoin.circularVacuum 1 (Or.inr rfl)
  exact ⟨d, d.V, h, h.center, h.adapted⟩

end QS
