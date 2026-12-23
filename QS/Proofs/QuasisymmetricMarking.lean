module

public import QS.Statements.QuasisymmetricMarking
public import QS.Statements.FillingBand
import QS.Proofs.PreferredHelicity
import QS.Proofs.JointBoozerAtlas
import QS.Proofs.FillingBand

/-! Preferred marking of a quasisymmetric filling (`statements/QuasisymmetricMarking.md`).

The per-leaf argument of `QS.Proofs.PreferredHelicity` reads only `PreferredSetting`: an
open domain with nowhere-zero field and a magnetic axis, a regular label off the axis and the
atlas of `JointBoozerAtlas`. `FillingBand` gives the regular band and the joint charts of a
quasisymmetric filling on all of `J = s '' (U \ Γ)`, and `JointBoozerAtlas` the atlas
(`setting`). With the given circle and rotation the argument then runs on every leaf of `J`.

* Varying strength (`rep`): the quasisymmetric data of the leaf are a primitive
  representation, since a constant profile would make the strength constant. Then part 1 of
  `PreferredHelicity` gives a preferred primitive representation, and part 2 holds for every
  primitive representation.
* Constant strength (`phase`): any joint chart of the leaf becomes preferred after an integral
  unimodular change of angles (`PreferredChart_exists`). Only the coprime core windings, the
  orbit's zero core winding and its single turn about the line enter; no phase is needed. The
  strength is then the constant function of the first angle.

`QuasisymmetricMarking_of` takes `FillingBand` as a hypothesis;
`QS.QuasisymmetricMarking.proof` applies it to `QS.FillingBand.proof`. -/

namespace QS

namespace QuasisymmetricMarking

/-- A quasisymmetric filling with `FillingBand` provides the setting of `PreferredHelicity` on all of
`J`. -/
theorem setting (b1 : FillingBand) {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ}
    (h : IsQuasisymmetricFilling U Γ B p s) : PreferredSetting U Γ B p s (s '' (U \ Γ)) := by
  obtain ⟨-, -, -, -, band, charts⟩ := b1 U Γ B p s h
  exact ⟨h.equilibrium.isOpen, h.nonzero, h.axis, band.label,
    (JointBoozerAtlas.proof _ _ _ _ _ band charts).1⟩

/-- On a leaf of varying strength the quasisymmetric data form a primitive representation. -/
theorem rep {S : Set E3} {B : E3 → E3} {s : E3 → ℝ} (hq : IsQuasisymmetricOn S B s)
    (hvar : ¬ HasConstantStrength S B) :
    ∃ (X : ℝ × ℝ → E3) (M N : ℤ) (b : ℝ → ℝ), IsPrimitiveRepresentation S B s X M N b := by
  obtain ⟨X, M, N, b, hX, hcop, -, hper, hval⟩ := hq
  refine ⟨X, M, N, b, hX, hcop, hper, ?_, hval⟩
  by_contra hconst
  apply hvar
  intro x hx y hy
  rw [← hX.range_eq] at hx hy
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  rw [hval u, hval v]
  by_contra hne
  exact hconst ⟨_, _, hne⟩

/-- On a leaf of constant strength a preferred joint chart carries the constant profile. -/
theorem phase {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (hS : PreferredSetting U Γ B p s I) {o e : E3} {r : ℝ} (hΓ : IsAxisCircle Γ o e r)
    (hR : IsRotationSymmetry U Γ B s I o e) {t : ℝ} (ht : t ∈ I) {X : ℝ × ℝ → E3}
    (hX : IsJointChart (leaf (U \ Γ) s t) B s X)
    (hc : HasConstantStrength (leaf (U \ Γ) s t) B) :
    HasPreferredPhase (leaf (U \ Γ) s t) B s o e r := by
  obtain ⟨Y, hY, hpref⟩ := PreferredChart_exists hS hΓ hR ht hX
  have hYS : ∀ u, Y u ∈ leaf (U \ Γ) s t := fun u => hY.range_eq ▸ Set.mem_range_self u
  exact ⟨Y, fun _ => ‖B (Y 0)‖, hY, hpref, fun _ => rfl, fun u => hc _ (hYS u) _ (hYS 0)⟩

end QuasisymmetricMarking

open QuasisymmetricMarking in
/-- `QuasisymmetricMarking` from `FillingBand`. -/
public theorem QuasisymmetricMarking_of (b1 : FillingBand) : QuasisymmetricMarking := by
  intro U Γ B p s h o e r hΓ hR
  have hS := setting b1 h
  refine ⟨fun t ht hvar => ?_, fun t ht hc => ?_⟩
  · obtain ⟨X, M, N, b, hrep⟩ := rep (h.quasisymmetric t ht) hvar
    exact ⟨PreferredLeaf_exists hS hΓ hR ht hrep, fun X M N b hrep =>
      ⟨PreferredRep_windings hS hΓ hR ht hrep,
        fun hpref => PreferredRep_marked hS hΓ hR ht hrep hpref⟩⟩
  · obtain ⟨X, -, -, -, hX, -⟩ := h.quasisymmetric t ht
    exact phase hS hΓ hR ht hX hc

end QS

public theorem QS.QuasisymmetricMarking.proof : QS.QuasisymmetricMarking :=
  QS.QuasisymmetricMarking_of QS.FillingBand.proof
