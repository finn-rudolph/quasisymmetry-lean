module

public import QS.Statements.IsodynamicContinuation_of
public import QS.Proofs.FrontierBand
import QS.Proofs.PropagateInterval

/-! The joint atlas, the translation results and the three frontier cases imply
`IsodynamicContinuation`.

Apply real induction (`propagate_interval`, as in `PropagateRotation`) to `LeafSymmetric` in
`FrontierBand`. Rotation symmetry over a band interval is equivalent to symmetry of every leaf in
it.

For the local step `eventually_leafSymmetric`, suppose the leaves on one side of `t` are
symmetric. Take a joint family `X` on `E₁ ∋ t` by `JointBoozerAtlas`. On the known side `W`,
`RotationIsTranslation` gives a primitive pair `(M, N)` with rotation as translation. Now
`FamilyTranslation` gives a translation `(Φ, Z)` of `X` over `E₁` by `(N, M)`, with `Z = R` over
`W`. In this `FrontierSetting` one of the three frontier results gives `Z = R` over a band
interval `E ∋ t`. Then `SymmetryOfMatch` gives symmetry over `E`. -/

public section

namespace QS
namespace IsodynamicContinuation_of

open Set Filter Topology FrontierBand

/-- At the frontier use `VaryingFrontier`, `FiniteOrderFrontier` or `FlatFrontier`. -/
theorem continues (h3 : VaryingFrontier) (h4 : FiniteOrderFrontier) (h5 : FlatFrontier)
    {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {X : ℝ → ℝ × ℝ → E3} {M N : ℤ}
    {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3} {t : ℝ}
    (fs : FrontierSetting V B p s I X M N Φ Z o e t) :
    FrontierSetting.Continues V s I Z o e t := by
  by_cases h0 : HasFluxStrengthJet B X t 0
  · by_cases hall : ∀ n, HasFluxStrengthJet B X t n
    · exact h5 V B p s I X M N Φ Z o e t fs hall
    · push Not at hall
      exact h4 V B p s I X M N Φ Z o e t fs ⟨h0, hall⟩
  · exact h3 V B p s I X M N Φ Z o e t fs h0

/-- The local step. On the band interval `E₁ ∋ t` with one joint family `X`, if every leaf over
the one-sided part `W` of `E₁` at `t` is symmetric, then so is every leaf near `t`. -/
theorem eventually_leafSymmetric (hA : FamilyTranslation) (hB : RotationIsTranslation)
    (hC : SymmetryOfMatch) (h3 : VaryingFrontier) (h4 : FiniteOrderFrontier)
    (h5 : FlatFrontier) {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (band : IsRegularBand V B p s I) (qs : ∀ t ∈ I, IsQuasisymmetricOn (leaf V s t) B s)
    {o e : E3} (unit : ‖e‖ = 1) {E₁ : Set ℝ} (hE₁ : IsBandInterval I E₁) {t : ℝ} (ht : t ∈ E₁)
    {X : ℝ → ℝ × ℝ → E3} (fam : IsJointFamily V B s E₁ X) {W : Set ℝ}
    (hW : IsBandInterval E₁ W) (hside : W = E₁ ∩ Iio t ∨ W = E₁ ∩ Ioi t)
    (hsym : ∀ t' ∈ W, LeafSymmetric V B s o e t') :
    ∀ᶠ t' in 𝓝 t, LeafSymmetric V B s o e t' := by
  have bandE := regularBand_sep band hE₁
  have famE : IsJointFamily {x ∈ V | s x ∈ E₁} B s E₁ X := jointFamily_sep fam subset_rfl subset_rfl
  have hWI : IsBandInterval I W := isBandInterval_trans hE₁ hW
  -- On the known side the rotation is a translation by a primitive (N, M) there.
  obtain ⟨M, N, trW⟩ := hB {x ∈ V | s x ∈ W} B p s W (regularBand_sep band hWI) X
    (jointFamily_sep fam hW.1 subset_rfl) o e unit (isRotationSymmetry_sep_iff.mpr hsym)
  -- The translation by (N, M) of the family over E₁.
  obtain ⟨⟨Φ, Z, tr⟩, -⟩ := hA _ B p s E₁ bandE X famE M N trW.coprime
  have mW : MatchesRotationOn {x ∈ V | s x ∈ E₁} s W Z o e := by
    intro t' ht' x hx
    have hx' : x ∈ range (X t') := by rw [(famE.chart t' (hW.1 ht')).range_eq]; exact hx
    obtain ⟨u, rfl⟩ := hx'
    rw [(tr.orbit t' (hW.1 ht') u).1, (trW.orbit t' ht' u).1]
  have fs : FrontierSetting {x ∈ V | s x ∈ E₁} B p s E₁ X M N Φ Z o e t := by
    refine ⟨bandE, quasisymmetric_sep qs hE₁, tr, unit, ht, ?_⟩
    rcases hside with rfl | rfl
    · exact Or.inl mW
    · exact Or.inr mW
  -- Apply the appropriate frontier result, then `SymmetryOfMatch`.
  obtain ⟨E, hE, htE, mE⟩ := continues h3 h4 h5 fs
  have hleaf := isRotationSymmetry_sep_iff.mp (hC _ B p s E₁ bandE X M N Φ Z tr o e unit E hE mE).1
  exact Filter.eventually_of_mem (hE.2.1.mem_nhds htE) fun t' ht' =>
    (leafSymmetric_sep (hE.1 ht')).mp (hleaf t' ht')

/-- Continuation from the atlas, the translation lemmas and the three frontier cases. -/
theorem of_companions : IsodynamicContinuation_of := by
  rintro ⟨h01, hA, hB, hC, h3, h4, h5⟩ V B p s I band qs o e unit D hD sym
  have atlas : HasJointAtlas V B s I := (h01 V B p s I band fun t ht => by
    obtain ⟨Y, -, -, -, hY, -⟩ := qs t ht
    exact ⟨Y, hY⟩).1
  obtain ⟨t₁, ht₁⟩ := hD.2.2.2
  have hall : ∀ t ∈ I, LeafSymmetric V B s o e t := by
    refine propagate_interval band.label.interval_connected (hD.1 ht₁)
      (Filter.eventually_of_mem (hD.2.1.mem_nhds ht₁) (isRotationSymmetry_sep_iff.mp sym))
      (fun t ht hlt hP => ?_) (fun t ht hlt hP => ?_)
    · -- from below: the family on E₀ ∋ t, cut to E₀ ∩ (t₁, ∞)
      obtain ⟨E₀, hE₀, htE₀, X, fam⟩ := atlas.local_family t ht
      have hE₁ : IsBandInterval I (E₀ ∩ Ioi t₁) :=
        isBandInterval_trans hE₀ (isBandInterval_inter hE₀ isOpen_Ioi ordConnected_Ioi
          ⟨t, htE₀, hlt⟩)
      obtain ⟨t', ht'E, ht'⟩ := nonempty_inter_Ioo_left hE₀.2.1 htE₀ hlt
      have hW : IsBandInterval (E₀ ∩ Ioi t₁) (E₀ ∩ Ioi t₁ ∩ Iio t) :=
        isBandInterval_inter hE₁ isOpen_Iio ordConnected_Iio ⟨t', ⟨ht'E, ht'.1⟩, ht'.2⟩
      exact eventually_leafSymmetric hA hB hC h3 h4 h5 band qs unit hE₁ ⟨htE₀, hlt⟩
        (jointFamily_mono fam inter_subset_left) hW (Or.inl rfl)
        fun r hr => hP r ⟨hr.1.2, hr.2⟩
    · -- from above: the family on E₀ ∋ t, cut to E₀ ∩ (-∞, t₁)
      obtain ⟨E₀, hE₀, htE₀, X, fam⟩ := atlas.local_family t ht
      have hE₁ : IsBandInterval I (E₀ ∩ Iio t₁) :=
        isBandInterval_trans hE₀ (isBandInterval_inter hE₀ isOpen_Iio ordConnected_Iio
          ⟨t, htE₀, hlt⟩)
      obtain ⟨t', ht'E, ht'⟩ := nonempty_inter_Ioo_right hE₀.2.1 htE₀ hlt
      have hW : IsBandInterval (E₀ ∩ Iio t₁) (E₀ ∩ Iio t₁ ∩ Ioi t) :=
        isBandInterval_inter hE₁ isOpen_Ioi ordConnected_Ioi ⟨t', ⟨ht'E, ht'.2⟩, ht'.1⟩
      exact eventually_leafSymmetric hA hB hC h3 h4 h5 band qs unit hE₁ ⟨htE₀, hlt⟩
        (jointFamily_mono fam inter_subset_left) hW (Or.inr rfl)
        fun r hr => hP r ⟨hr.2, hr.1.2⟩
  exact isRotationSymmetry_of_leaves band.label.image_eq hall

end IsodynamicContinuation_of
end QS

public theorem QS.IsodynamicContinuation_of.proof : QS.IsodynamicContinuation_of :=
  QS.IsodynamicContinuation_of.of_companions
