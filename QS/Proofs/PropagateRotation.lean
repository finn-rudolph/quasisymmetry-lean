module

public import QS.Statements.PropagateRotation
public import QS.Statements.NonzeroPairingJoin
public import QS.Statements.ZeroPairingJoin
import QS.Proofs.NonzeroPairingJoin
import QS.Proofs.ZeroPairingJoin
import QS.Proofs.PropagateInterval
import QS.Proofs.PropagateFlat
import QS.Proofs.PropagateFlow

/-! `PropagateRotation` (`statements/PropagateRotation.md`): one rotation on a shell is the
rotation on the whole regular interval. The implication from `NonzeroPairingJoin` and
`ZeroPairingJoin` is `propagateRotation_of_joins`; `PropagateRotation.proof` applies it to
their proofs.

Use real induction on `I` from a point of `D`. At a label `t` reached from one side, a torus
of nonzero pairing gets a collar from `NonzeroPairingJoin` with the known half of the small
interval `I ∩ (c, ∞)` or `I ∩ (-∞, d)`; a torus of zero pairing gets one from
`ZeroPairingJoin` with `D = I`, since agreement on the leaves of one side is flat on the leaf
at `t`. Then `K = e × (x - o)` on `V`; the action is the rotation, and its field and label
invariance give the symmetry. -/

public section

namespace QS

open Filter Topology Set

/-- The whole interval of a regular band is a band interval of itself. -/
theorem IsRegularBand.isBandInterval_self {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ}
    {I : Set ℝ} (band : IsRegularBand V B p s I) : IsBandInterval I I :=
  ⟨subset_rfl, band.label.interval_open, band.label.interval_connected,
    band.label.interval_nonempty⟩

/-- Agreement on every leaf over the whole interval is agreement on `V`. -/
theorem eqOn_of_matchesRotationOn {V : Set E3} {s : E3 → ℝ} {I : Set ℝ} {K : E3 → E3} {o e : E3}
    (himage : s '' V = I) (h : MatchesRotationOn V s I K o e) :
    Set.EqOn K (rotationField o e) V := fun x hx =>
  h (s x) (himage ▸ Set.mem_image_of_mem s hx) ⟨hx, rfl⟩

/-- The step from below: agreement on the leaves over `(c, t)` extends to a neighbourhood
of `t`, by `NonzeroPairingJoin` if `A t ≠ 0` and by `ZeroPairingJoin` if `A t = 0`. -/
theorem eventually_matches_of_below (nonzeroJoin : NonzeroPairingJoin)
    (zeroJoin : ZeroPairingJoin) {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (band : IsRegularBand V B p s I) (angles : HasAngularLeaves V B s I)
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}
    (act : IsRegularAngularAction V B s I Φ K Ψ A a) {o e : E3} (unit : ‖e‖ = 1)
    {c t : ℝ} (ht : t ∈ I) (hct : c < t) (hmatch : MatchesRotationOn V s (Ioo c t) K o e) :
    ∀ᶠ t' in 𝓝 t, Set.EqOn K (rotationField o e) (leaf V s t') := by
  by_cases hA : A t = 0
  · obtain ⟨E, hE, htE, hmatchE⟩ := zeroJoin V B p s I band angles Φ K Ψ A a act o e unit I
      band.isBandInterval_self t ht hA
      (matchesRotationToAllOrders_of_below band.label.isOpen band.label.smooth
        band.label.regular act.action.generator_smooth hct hmatch)
    exact Filter.eventually_of_mem (hE.2.1.mem_nhds htE) hmatchE
  · have hD : IsBandInterval I (I ∩ Ioi c) :=
      ⟨inter_subset_left, band.label.interval_open.inter isOpen_Ioi,
        band.label.interval_connected.inter ordConnected_Ioi, ⟨t, ht, hct⟩⟩
    obtain ⟨E, hE, htE, hmatchE⟩ := nonzeroJoin V B p s I band angles Φ K Ψ A a act o e unit
      (I ∩ Ioi c) hD t ⟨ht, hct⟩ hA (Or.inl fun t' ht' => hmatch t' ⟨ht'.1.2, ht'.2⟩)
    exact Filter.eventually_of_mem (hE.2.1.mem_nhds htE) hmatchE

/-- The step from above: agreement on the leaves over `(t, d)` extends to a neighbourhood
of `t`, by `NonzeroPairingJoin` if `A t ≠ 0` and by `ZeroPairingJoin` if `A t = 0`. -/
theorem eventually_matches_of_above (nonzeroJoin : NonzeroPairingJoin)
    (zeroJoin : ZeroPairingJoin) {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (band : IsRegularBand V B p s I) (angles : HasAngularLeaves V B s I)
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}
    (act : IsRegularAngularAction V B s I Φ K Ψ A a) {o e : E3} (unit : ‖e‖ = 1)
    {t d : ℝ} (ht : t ∈ I) (htd : t < d) (hmatch : MatchesRotationOn V s (Ioo t d) K o e) :
    ∀ᶠ t' in 𝓝 t, Set.EqOn K (rotationField o e) (leaf V s t') := by
  by_cases hA : A t = 0
  · obtain ⟨E, hE, htE, hmatchE⟩ := zeroJoin V B p s I band angles Φ K Ψ A a act o e unit I
      band.isBandInterval_self t ht hA
      (matchesRotationToAllOrders_of_above band.label.isOpen band.label.smooth
        band.label.regular act.action.generator_smooth htd hmatch)
    exact Filter.eventually_of_mem (hE.2.1.mem_nhds htE) hmatchE
  · have hD : IsBandInterval I (I ∩ Iio d) :=
      ⟨inter_subset_left, band.label.interval_open.inter isOpen_Iio,
        band.label.interval_connected.inter ordConnected_Iio, ⟨t, ht, htd⟩⟩
    obtain ⟨E, hE, htE, hmatchE⟩ := nonzeroJoin V B p s I band angles Φ K Ψ A a act o e unit
      (I ∩ Iio d) hD t ⟨ht, htd⟩ hA (Or.inr fun t' ht' => hmatch t' ⟨ht'.2, ht'.1.2⟩)
    exact Filter.eventually_of_mem (hE.2.1.mem_nhds htE) hmatchE

/-- `PropagateRotation` with `NonzeroPairingJoin` and `ZeroPairingJoin` as explicit hypotheses. -/
theorem propagateRotation_of_joins (nonzeroJoin : NonzeroPairingJoin)
    (zeroJoin : ZeroPairingJoin) : PropagateRotation := by
  intro V B p s I band angles Φ K Ψ A a act o e unit D hD shell
  obtain ⟨t₁, ht₁⟩ := hD.2.2.2
  have hall : MatchesRotationOn V s I K o e :=
    propagate_interval (P := fun t => Set.EqOn K (rotationField o e) (leaf V s t))
      band.label.interval_connected (hD.1 ht₁)
      (Filter.eventually_of_mem (hD.2.1.mem_nhds ht₁) shell)
      (fun _ ht hlt hP => eventually_matches_of_below nonzeroJoin zeroJoin band angles act unit
        ht hlt hP)
      (fun _ ht hlt hP => eventually_matches_of_above nonzeroJoin zeroJoin band angles act unit
        ht hlt hP)
  exact ⟨hall, isRotationSymmetry_of_eqOn band.label.isOpen act unit
    (eqOn_of_matchesRotationOn band.label.image_eq hall)⟩

end QS

public theorem QS.PropagateRotation.proof : QS.PropagateRotation :=
  QS.propagateRotation_of_joins QS.NonzeroPairingJoin.proof QS.ZeroPairingJoin.proof
