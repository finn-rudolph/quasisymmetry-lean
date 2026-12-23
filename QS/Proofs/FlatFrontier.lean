module

public import QS.Statements.FlatFrontier
public import QS.Statements.FamilyTranslation
public import QS.Statements.TranslationDefect
public import QS.Statements.IsodynamicJoinGeometry
public import QS.Statements.IsodynamicJoinShear
public import QS.Statements.FlatFrontierEstimates
public import QS.Proofs.FlatFrontierSum
import QS.Proofs.FlatFrontierReverse
import QS.Proofs.FlatFrontierCollar
import QS.Proofs.FlatFrontierReduce
import QS.Proofs.FrontierBand
import QS.Proofs.FamilyTranslation
import QS.Proofs.TranslationDefect
import QS.Proofs.IsodynamicJoinGeometry
import QS.Proofs.IsodynamicJoinShear
import QS.Proofs.FlatFrontierEstimates
import QS.Proofs.FlatFrontierFixed
import QS.Proofs.FlatFrontierHigh
import QS.Lib.FrenetCross
import QS.Proofs.RegularActionReverse

/-! Continuation at a flat isodynamic surface (`statements/FlatFrontier.md`).

1. Reverse the label if necessary (`FlatReverse`).
2. Choose the sign of the speed using `IsodynamicJoinGeometry`. The lemma `exists_flatCollar`
   uses `FlatReverse.frontierSetting_flip` and `FlatFrontierCollar.exists_flatCollar_pos` to
   obtain the primitive, the pairing profile, the rotation-invariant join, a collar, slab maxima
   and a product chart.
3. Use the rapid decay of the departure and the rotating mean estimate of
   `FlatFrontierEstimates`.
4. Control the high modes via `FrontierOrbit.exists_full` and `FrontierRows.exists_model`. Both
   use `FrontierRows.primitive_rows`. The fixed modes follow from `FlatFixed.body` and
   integration in `FlatFrontierFixed`.
5. Sum the modes using `FlatCollar.exists_departure_eq_zero` in `FlatFrontierSum`.
6. Conclude with `FlatCollar.continues_of_F_eq_zero` in `FlatFrontierReduce`. -/

public section

namespace QS.FlatFrontierProof

open Set

/-- For the choice of orientation, `IsodynamicJoinGeometry` gives `w(t₀) ≠ 0`, and if `w(t₀) < 0` the
data `(-M, -N, Φ_{-v}, -Z, -e)` have positive speed. -/
theorem exists_flatCollar (h41a : FamilyTranslation)
    (h41d : TranslationDefect) (hJ1 : IsodynamicJoinGeometry)
    {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {X : ℝ → ℝ × ℝ → E3} {M N : ℤ}
    {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3} {t₀ : ℝ}
    (h : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hbelow : MatchesRotationOn V s (I ∩ Iio t₀) Z o e)
    (hjet : ∀ n, HasFluxStrengthJet B X t₀ n) :
    ∃ d : FlatCollar, d.Valid ∧ IsBandInterval I d.I ∧ d.V = {x ∈ V | s x ∈ d.I} ∧
      d.B = B ∧ d.s = s ∧ d.X = X ∧ d.o = o ∧ d.t₀ = t₀ ∧
      ((d.Z = Z ∧ d.e = e) ∨ (d.Z = -Z ∧ d.e = -e)) := by
  have hJ := hJ1 V B p s I X M N Φ Z o e t₀ h hbelow (hjet 1)
  simp only [] at hJ
  obtain ⟨w, _P, _A, _F₀, _K, hw, -, -, -, -, hrest⟩ := hJ
  obtain ⟨x₀, hx₀V, hx₀s⟩ : ∃ x ∈ V, s x = t₀ := by
    have hm := h.mem
    rw [← h.band.label.image_eq] at hm
    exact hm
  have hx₀ : x₀ ∈ leaf V s t₀ := ⟨hx₀V, hx₀s⟩
  have hG : cross (B x₀) (Z x₀) = w • gradient s x₀ := (hrest.1 x₀ hx₀).2.1
  have hg : 0 < ‖gradient s x₀‖ ^ 2 := by
    have := h.band.label.regular x₀ hx₀V
    positivity
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · have hp : ∃ x ∈ leaf V s t₀, 0 < inner ℝ (cross (B x) ((-Z) x)) (gradient s x) := by
      refine ⟨x₀, hx₀, ?_⟩
      rw [Pi.neg_apply, RegularAction.cross_neg_right, hG, inner_neg_left, inner_smul_left,
        real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      nlinarith
    obtain ⟨d, hv, hI, hV, hB, hs, hX, ho, ht, hZ, he⟩ :=
      FlatFrontierCollar.exists_flatCollar_pos h41a h41d (FlatReverse.frontierSetting_flip h)
        (FlatReverse.matches_flip_iff.2 hbelow) hjet hp
    exact ⟨d, hv, hI, hV, hB, hs, hX, ho, ht, Or.inr ⟨hZ, he⟩⟩
  · have hp : ∃ x ∈ leaf V s t₀, 0 < inner ℝ (cross (B x) (Z x)) (gradient s x) := by
      refine ⟨x₀, hx₀, ?_⟩
      rw [hG, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      positivity
    obtain ⟨d, hv, hI, hV, hB, hs, hX, ho, ht, hZ, he⟩ :=
      FlatFrontierCollar.exists_flatCollar_pos h41a h41d h hbelow hjet hp
    exact ⟨d, hv, hI, hV, hB, hs, hX, ho, ht, Or.inl ⟨hZ, he⟩⟩

/-- The high azimuthal modes of the departure are of order `F_τ^{1+η}` with arbitrary decay
in `n`. -/
theorem flat_highModes (_hJ1 : IsodynamicJoinGeometry) (_hJ2 : IsodynamicJoinShear)
    (_hC : FlatFrontierEstimates) (d : FlatCollar) (_hv : d.Valid)
    (_hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) : d.HighModes :=
  high _hJ1 _hJ2 _hC d _hv _hjet

/-- Each fixed nonzero mode of the departure is `O(τ^M F_τ^{3/2})` for every `M`. This follows
from `FlatFixed.fixedModes` in `FlatFrontierFixed`. -/
theorem flat_fixedModes (hJ1 : IsodynamicJoinGeometry) (hJ2 : IsodynamicJoinShear)
    (hC : FlatFrontierEstimates) (d : FlatCollar) (hv : d.Valid)
    (hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) : d.FixedModes :=
  FlatFixed.fixedModes hJ1 hJ2 hC d hv hjet

/-- `FlatFrontier` with the known side below. -/
theorem continues_of_below (h41a : FamilyTranslation)
    (h41d : TranslationDefect) (hJ1 : IsodynamicJoinGeometry) (hJ2 : IsodynamicJoinShear)
    (hC : FlatFrontierEstimates)
    {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {X : ℝ → ℝ × ℝ → E3} {M N : ℤ}
    {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3} {t₀ : ℝ}
    (h : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hbelow : MatchesRotationOn V s (I ∩ Iio t₀) Z o e)
    (hjet : ∀ n, HasFluxStrengthJet B X t₀ n) :
    FrontierSetting.Continues V s I Z o e t₀ := by
  obtain ⟨d, hv, hI, hV, hB, hs, hX, ho, ht, hZe⟩ :=
    exists_flatCollar h41a h41d hJ1 h hbelow hjet
  have hjet' : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n := by
    rw [hB, hX, ht]; exact hjet
  obtain ⟨hC1, -, -, -, -, -, -, hmean⟩ := hC d hv hjet'
  have hzero := d.exists_departure_eq_zero hv hC1 hmean
    (flat_highModes hJ1 hJ2 hC d hv hjet') (flat_fixedModes hJ1 hJ2 hC d hv hjet')
  obtain ⟨E, hE, htE, hm⟩ := FlatCollar.continues_of_F_eq_zero hv hzero
  refine ⟨E, FrontierBand.isBandInterval_trans hI hE, ht ▸ htE, ?_⟩
  have hm' : MatchesRotationOn V s E d.Z o d.e := by
    intro t htE' x hx
    have hx' : x ∈ leaf d.V d.s t := by
      rw [hV, hs, FrontierBand.leaf_sep (hE.1 htE')]
      exact hx
    have := hm t htE' hx'
    rwa [ho] at this
  rcases hZe with ⟨hZ, he⟩ | ⟨hZ, he⟩
  · rw [hZ, he] at hm'; exact hm'
  · rw [hZ, he] at hm'; exact FlatReverse.matches_flip_iff.1 hm'

/-- Both choices of the known side in `FlatFrontier`. -/
theorem flatFrontier_of (h41a : FamilyTranslation)
    (h41d : TranslationDefect) (hJ1 : IsodynamicJoinGeometry) (hJ2 : IsodynamicJoinShear)
    (hC : FlatFrontierEstimates) : FlatFrontier := by
  intro V B p s I X M N Φ Z o e t₀ h hjet
  rcases h.known with hb | ha
  · exact continues_of_below h41a h41d hJ1 hJ2 hC h hb hjet
  · have hb' : MatchesRotationOn V (fun y => -s y) (Neg.neg ⁻¹' I ∩ Iio (-t₀)) Z o e := by
      rw [FlatReverse.preimage_inter_Iio, FlatReverse.matches_neg_iff]; exact ha
    exact FlatReverse.continues_of_neg (continues_of_below h41a h41d hJ1 hJ2 hC
      (FlatReverse.frontierSetting_neg h) hb' fun n => FlatReverse.fluxJet_neg (hjet n))

end QS.FlatFrontierProof

end

public theorem QS.FlatFrontier.proof : QS.FlatFrontier :=
  QS.FlatFrontierProof.flatFrontier_of QS.FamilyTranslation.proof
    QS.TranslationDefect.proof QS.IsodynamicJoinGeometry.proof QS.IsodynamicJoinShear.proof
    QS.FlatFrontierEstimates.proof
