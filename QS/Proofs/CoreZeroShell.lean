module

public import QS.Statements.ZeroHessianRotation
public import QS.Statements.NonzeroPairingJoin
public import QS.Statements.ResonantAzimuthal
import QS.Proofs.CircleTubeResonant
import QS.Proofs.CircleTubeGeometry
import QS.Proofs.CircleTubeOrbit
import Mathlib.Topology.Order.Basic

/-! A fitted rotation on a shell suffices. Use `NonzeroPairingJoin` only below a positive-pairing
cutoff. Order zero on the core identifies the rotation as an affine field, including its sign. -/

public section

namespace QS.CoreZero

open Filter Topology Set

/-- A regular shell with an arbitrary unit rotation, below a given cutoff. -/
@[expose] def Shell (U Γ : Set E3) (s : E3 → ℝ) (I : Set ℝ) (K : E3 → E3) (t : ℝ) : Prop :=
  ∃ D : Set ℝ, IsBandInterval (I ∩ Iio t) D ∧
    ∃ o e : E3, ‖e‖ = 1 ∧ MatchesRotationOn (U \ Γ) s D K o e

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
  {o e : E3} {r t : ℝ}

theorem near_of_shell (join : NonzeroPairingJoin)
    (fill : IsAngularFilling U Γ B p s I)
    (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (circle : IsAxisCircle Γ o e r) (flat : MatchesRotationToAllOrders Γ K o e)
    (pos : ∀ u ∈ I, u < t → 0 < A u) (shell : Shell U Γ s I K t) :
    MatchesRotationNearCore U Γ K o e := by
  obtain ⟨D, hD, c, n, hn, seed⟩ := shell
  obtain ⟨v, hv⟩ := hD.2.2.2
  obtain ⟨u, hu, huv, sub⟩ := exists_lt_of_mem_open hD.2.1 hv
  have below := matches_below join fill.regularBand fill.angular core.extended.regular hn
    huv (fun w hw => (hD.1 (sub hw)).1) (fun w hw => seed w (sub hw))
    (fun w hw hlt => (pos w hw (hlt.trans (hD.1 hv).2)).ne')
  have huI := (hD.1 hu).1
  have eq : ∀ y ∈ U \ Γ, s y ≤ u → K y = rotationField c n y := by
    intro y hy hle
    have hyI : s y ∈ I := by rw [← fill.label.image_eq]; exact ⟨y, hy, rfl⟩
    exact below (s y) ⟨hyI, hle.trans_lt huv⟩ ⟨hy, rfl⟩
  have onΓ : EqOn K (rotationField c n) Γ := by
    intro x hx
    exact eq_at_core_of_tube circle (fill.enclosed u huI).2 hx
      (core.extended.action.generator_smooth.continuousOn.continuousAt
        (fill.equilibrium.isOpen.mem_nhds (fill.axis.1 hx)))
      (continuous_rotationField c n).continuousAt eq
  obtain ⟨γ, _, _, image, _⟩ := fill.axis.2
  have hx : γ 0 ∈ Γ := image ▸ mem_range_self 0
  have same : rotationField c n = rotationField o e :=
    rotationField_eq_of_eqOn_circle circle hx fun x h =>
      (onΓ h).symm.trans (sub_eq_zero.mp (DFunLike.congr_fun (flat x h 0) 0))
  refine ⟨interior (inside U Γ s u), isOpen_interior, (fill.enclosed u huI).2, ?_, ?_⟩
  · intro x h
    rcases interior_subset h with hΓ | hreg
    · exact fill.axis.1 hΓ
    · exact hreg.1.1
  · rw [← same]
    intro x h
    rcases interior_subset h with hΓ | ⟨hreg, hs⟩
    · exact onΓ hΓ
    · exact eq x hreg hs

/-- A speed zero on an open interval gives a shell by `ResonantAzimuthal`. No information
about the pressure or the order of the primitive is needed. -/
theorem dense_of_no_shell (res : ResonantAzimuthal)
    (fill : IsAngularFilling U Γ B p s I)
    (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (none : ¬ Shell U Γ s I K t) :
    ∀ D : Set ℝ, IsBandInterval (I ∩ Iio t) D → ∃ v ∈ D, a v ≠ 0 := by
  intro D hD
  by_contra! zero
  have hI : IsBandInterval I D := ⟨hD.1.trans inter_subset_left, hD.2⟩
  obtain ⟨c, n, _, hn, _, matchD, _⟩ := res _ _ _ _ _ fill.regularBand fill.angular
    _ _ _ _ _ core.extended.regular D hI zero
  exact none ⟨D, hD, c, n, hn, matchD⟩

end QS.CoreZero
