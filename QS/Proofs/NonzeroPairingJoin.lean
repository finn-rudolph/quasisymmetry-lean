module

public import QS.Statements.NonzeroPairingJoin
public import QS.Statements.ResonantAzimuthal
public import QS.Statements.MagneticTimeAnalytic
public import QS.Statements.AngularDefect
import QS.Proofs.ResonantAzimuthal
import QS.Proofs.MagneticTimeAnalytic
import QS.Proofs.AngularDefect
import QS.Proofs.NonzeroJoinGeometry
import QS.Proofs.NonzeroJoinCauchy
import QS.Proofs.NonzeroJoinVariation
import QS.Proofs.NonzeroJoinLines
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! `NonzeroPairingJoin` (`statements/NonzeroPairingJoin.md`): at a regular torus with `A ≠ 0`,
agreement of `K` with a fixed unit rotation on one side extends through a collar.

`nonzeroPairingJoin_of` combines `ResonantAzimuthal`, `MagneticTimeAnalytic` and `AngularDefect`
with the lemmas of the `NonzeroJoin*` modules.

1. strength variation gives a whole `K` orbit on the joining leaf with `⟪B × ∇F, ∇s⟫ ≠ 0`
   (`exists_transverse_orbit`);
2. along it the local Cauchy assertion (`local_cauchy`, applied to `K - R` through
   `strain_sub_rotation`) gives `K - R = f K` near the orbit;
3. divergence and least periods give an open saturated patch `P` on which the action is the
   rotation (`orbit_patch`);
4. on leaves with `a ≠ 0` every magnetic line meets `P` (`lines_meet_orbits`) and analyticity
   propagates agreement (`flow_eq_rotatePoint_along`);
5. on open intervals with `a = 0`, `ResonantAzimuthal` gives one rotation, equal to `R` on the
   patch (`matches_of_zero_interval`);
6. the labels where agreement fails form an open set (the label is open) inside `{a = 0}`, so by
   5 there are none.

`local_cauchy` is proved from `normalized_system` (module `NonzeroJoinNormal`) and
`carleman_unique_continuation` (module `NonzeroJoinCarleman`, pure PDE). -/

public section

namespace QS

namespace NonzeroJoin

open Filter Topology Set

/-- On an open interval of zero speed meeting the patch, `ResonantAzimuthal` gives one rotation;
it agrees with `R` on an open set, hence everywhere. -/
theorem matches_of_zero_interval (res : ResonantAzimuthal) {V : Set E3} {B : E3 → E3}
    {p s : E3 → ℝ} {I : Set ℝ}
    (band : IsRegularBand V B p s I) (angles : HasAngularLeaves V B s I)
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}
    (act : IsRegularAngularAction V B s I Φ K Ψ A a) {o e : E3} {J : Set ℝ}
    (hJ : IsBandInterval I J) (ha : ∀ t ∈ J, a t = 0) {P : Set E3} (hP : IsOpen P)
    (hKP : ∀ x ∈ P, K x = rotationField o e x) {x₁ : E3} (hx₁P : x₁ ∈ P) (hx₁V : x₁ ∈ V)
    (hx₁J : s x₁ ∈ J) : MatchesRotationOn V s J K o e := by
  obtain ⟨o', e', c, -, -, hmatch, -⟩ := res V B p s I band angles Φ K Ψ A a act J hJ ha
  have hU : IsOpen (V ∩ s ⁻¹' J ∩ P) :=
    (band.label.smooth.continuousOn.isOpen_inter_preimage band.label.isOpen hJ.2.1).inter hP
  have heq : EqOn (rotationField o e) (rotationField o' e') (V ∩ s ⁻¹' J ∩ P) := by
    rintro x ⟨⟨hxV, hxJ⟩, hxP⟩
    rw [← hKP x hxP]
    exact hmatch (s x) hxJ ⟨hxV, rfl⟩
  intro t ht x hx
  rw [hmatch t ht hx]
  exact (rotationField_eq_of_eqOn hU ⟨⟨hx₁V, hx₁J⟩, hx₁P⟩ heq x).symm

/-- A continuous difference vanishing on one side of a regular level vanishes on the level. -/
theorem eq_of_side {V : Set E3} (hV : IsOpen V) {s : E3 → ℝ} {y : E3} (hy : y ∈ V)
    (hsc : ContinuousAt s y) (hgrad : fderiv ℝ s y ≠ 0) {K R : E3 → E3}
    (hK : ContinuousAt K y) (hR : ContinuousAt R y)
    (hside : (∀ᶠ x in 𝓝 y, s x < s y → K x - R x = 0) ∨
      (∀ᶠ x in 𝓝 y, s y < s x → K x - R x = 0)) :
    K y = R y := by
  rcases hside with h | h
  · have hcl := mem_closure_below hV hy hsc hgrad (c := s y - 1) (by linarith)
    rw [mem_closure_iff_frequently] at hcl
    have hfreq : ∃ᶠ x in 𝓝 y, K x = R x :=
      (hcl.and_eventually h).mono fun x hx => sub_eq_zero.mp (hx.2 hx.1.2.2)
    exact tendsto_nhds_unique_of_frequently_eq hK hR hfreq
  · have hcl := mem_closure_above hV hy hsc hgrad (d := s y + 1) (by linarith)
    rw [mem_closure_iff_frequently] at hcl
    have hfreq : ∃ᶠ x in 𝓝 y, K x = R x :=
      (hcl.and_eventually h).mono fun x hx => sub_eq_zero.mp (hx.2 hx.1.2.1)
    exact tendsto_nhds_unique_of_frequently_eq hK hR hfreq

/-- Collar extension from `ResonantAzimuthal`, `MagneticTimeAnalytic` and `AngularDefect`. -/
theorem nonzeroPairingJoin_of (res : ResonantAzimuthal) (time : MagneticTimeAnalytic)
    (defect : AngularDefect) : NonzeroPairingJoin := by
  intro V B p s I band angles Φ K Ψ A a act o e he D hD t₀ ht₀ hA hside
  have hV : IsOpen V := band.label.isOpen
  have hsc : ∀ x ∈ V, ContinuousAt s x := fun x hx =>
    band.label.smooth.continuousOn.continuousAt (hV.mem_nhds hx)
  have hKc : ∀ x ∈ V, ContinuousAt K x := fun x hx =>
    act.action.generator_smooth.continuousOn.continuousAt (hV.mem_nhds hx)
  have hRc : Continuous (rotationField o e) := (contDiff_rotationField o e).continuous
  have reg := defect.1 V B p s I band angles Φ K Ψ A a act
  have hDI : D ⊆ I := hD.1
  have ht₀I : t₀ ∈ I := hDI ht₀
  -- the known side, near each point of the joining leaf
  have hnear : ∀ y ∈ leaf V s t₀, ∀ᶠ x in 𝓝 y, x ∈ V ∧ s x ∈ D := fun y hy =>
    Filter.Eventually.and (hV.mem_nhds hy.1)
      ((hsc y hy.1).preimage_mem_nhds (by rw [hy.2]; exact hD.2.1.mem_nhds ht₀))
  have hside' : ∀ y ∈ leaf V s t₀,
      (∀ᶠ x in 𝓝 y, s x < s y → K x - rotationField o e x = 0) ∨
      (∀ᶠ x in 𝓝 y, s y < s x → K x - rotationField o e x = 0) := by
    intro y hy
    rcases hside with h | h
    · left
      filter_upwards [hnear y hy] with x hx hlt
      rw [hy.2] at hlt
      exact sub_eq_zero.mpr (h (s x) ⟨hx.2, hlt⟩ ⟨hx.1, rfl⟩)
    · right
      filter_upwards [hnear y hy] with x hx hlt
      rw [hy.2] at hlt
      exact sub_eq_zero.mpr (h (s x) ⟨hx.2, hlt⟩ ⟨hx.1, rfl⟩)
  -- agreement on the joining leaf
  have hleaf : ∀ y ∈ leaf V s t₀, K y = rotationField o e y := fun y hy =>
    eq_of_side hV hy.1 (hsc y hy.1) (fderiv_ne_zero_of_gradient_ne_zero (band.label.regular y hy.1))
      (hKc y hy.1) hRc.continuousAt (hside' y hy)
  -- a whole orbit with transverse binormal
  obtain ⟨x₀, hx₀, hQ⟩ := exists_transverse_orbit band angles act ht₀I hA
  have horbV : ∀ w, Φ w x₀ ∈ V := fun w => (act.action.image_eq w) ▸ mem_image_of_mem _ hx₀.1
  have horbS : ∀ w, Φ w x₀ ∈ leaf V s t₀ := fun w =>
    ⟨horbV w, by rw [act.label_invariant x₀ hx₀.1 w, hx₀.2]⟩
  -- the local Cauchy assertion along that orbit
  have hprop : ∀ w : ℝ, ∀ᶠ x in 𝓝 (Φ w x₀),
      inner ℝ (B x) (K x) • (K x - rotationField o e x) =
        inner ℝ (B x) (K x - rotationField o e x) • K x := by
    intro w
    have hy := horbS w
    have hloc := local_cauchy band angles act reg (contDiffOn_sub_rotation act.action o e)
      (divergence_sub_rotation hV act.action act.solenoidal o e) reg.label_smooth
      reg.label_transport (strain_sub_rotation band act reg o e) hy.1
      (by rw [hy.2]; exact hA) (hQ w) (hside' _ hy)
    filter_upwards [hloc, hV.mem_nhds hy.1] with x hx hxV
    have hpx : inner ℝ (B x) (K x) = A (s x) := act.pairing x hxV
    rw [hpx]
    exact hx
  have hpair : ∀ w, inner ℝ (B (Φ w x₀)) (K (Φ w x₀)) ≠ 0 := fun w => by
    have hpx : inner ℝ (B (Φ w x₀)) (K (Φ w x₀)) = A (s (Φ w x₀)) := act.pairing _ (horbV w)
    rw [hpx, (horbS w).2]
    exact hA
  have hzero : ∀ w, K (Φ w x₀) = rotationField o e (Φ w x₀) := fun w => hleaf _ (horbS w)
  -- the patch
  obtain ⟨P, hP, hPV, hx₀P, hProt⟩ := orbit_patch hV act.action act.solenoidal
    band.equilibrium.field_smooth he hx₀.1 hpair hzero hprop
  have hKP : ∀ x ∈ P, K x = rotationField o e x := fun x hx =>
    generator_eq_of_flow act.action he (hPV hx) fun w => (hProt x hx w).2
  -- an interval of labels met by the patch
  have hsP : s '' P ∈ 𝓝 t₀ := by
    have := label_image_mem_nhds hV band.label.smooth band.label.regular hx₀.1
      (hP.mem_nhds hx₀P)
    rwa [hx₀.2] at this
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hD.2.1.mem_nhds ht₀) hsP)
  rw [Real.ball_eq_Ioo] at hball
  set E := Ioo (t₀ - ε) (t₀ + ε) with hE
  have ht₀E : t₀ ∈ E := ⟨by linarith, by linarith⟩
  refine ⟨E, ⟨fun t ht => (hball ht).1, isOpen_Ioo, ordConnected_Ioo, ⟨t₀, ht₀E⟩⟩, ht₀E, ?_⟩
  -- leaves of nonzero speed
  have mhd := scalarMHD_of_equilibrium band.equilibrium
  have hgood : ∀ t ∈ E, a t ≠ 0 → ∀ y ∈ leaf V s t, K y = rotationField o e y := by
    intro t ht hat y hy
    obtain ⟨z, hzP, hzt⟩ := (hball ht).2
    have hzS : z ∈ leaf V s t := ⟨hPV hzP, hzt⟩
    obtain ⟨J, γ, τ₁, w, hγ, h0, hτ₁, hγ0, hγ1⟩ :=
      lines_meet_orbits band angles act (hDI (hball ht).1) hat hy hzS
    have hP₁ : γ τ₁ ∈ P := by rw [hγ1]; exact (hProt z hzP w).1
    have hrot := fun w' => flow_eq_rotatePoint_along time mhd act.action act.field_invariant hP
      (fun x hx w => (hProt x hx w).2) hγ hτ₁ hP₁ w' 0 h0
    rw [hγ0] at hrot
    exact generator_eq_of_flow act.action he hy.1 hrot
  -- the remaining leaves
  intro t ht y hy
  by_contra hne
  set Bad : Set E3 := {x | x ∈ V ∧ s x ∈ E ∧ K x ≠ rotationField o e x} with hBaddef
  have hBad : IsOpen Bad := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxV, hxE, hxK⟩
    filter_upwards [hV.mem_nhds hxV, (hsc x hxV).preimage_mem_nhds (isOpen_Ioo.mem_nhds hxE),
      ((hKc x hxV).sub hRc.continuousAt).preimage_mem_nhds
        (isOpen_ne.mem_nhds (sub_ne_zero.mpr hxK))] with z hzV hzE hzK
    exact ⟨hzV, hzE, sub_ne_zero.mp hzK⟩
  have hyBad : y ∈ Bad := ⟨hy.1, hy.2 ▸ ht, hne⟩
  have hsBad : s '' Bad ∈ 𝓝 t := by
    have := label_image_mem_nhds hV band.label.smooth band.label.regular hy.1
      (hBad.mem_nhds hyBad)
    rwa [hy.2] at this
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp hsBad
  rw [Real.ball_eq_Ioo] at hδball
  have htJ : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hJE : Ioo (t - δ) (t + δ) ⊆ E := fun t' ht' => by
    obtain ⟨x, hx, rfl⟩ := hδball ht'
    exact hx.2.1
  have hJa : ∀ t' ∈ Ioo (t - δ) (t + δ), a t' = 0 := fun t' ht' => by
    obtain ⟨x, hx, rfl⟩ := hδball ht'
    by_contra hat
    exact hx.2.2 (hgood _ hx.2.1 hat x ⟨hx.1, rfl⟩)
  have hJI : IsBandInterval I (Ioo (t - δ) (t + δ)) :=
    ⟨fun t' ht' => hDI (hball (hJE ht')).1, isOpen_Ioo, ordConnected_Ioo, ⟨t, htJ⟩⟩
  obtain ⟨x₁, hx₁P, hx₁t⟩ := (hball ht).2
  have hmatch := matches_of_zero_interval res band angles act hJI hJa hP hKP hx₁P (hPV hx₁P)
    (by rw [hx₁t]; exact htJ)
  exact hne (hmatch t htJ hy)

end NonzeroJoin

/-- Extension of a rotation across a torus of nonzero pairing. -/
public theorem NonzeroPairingJoin.proof : NonzeroPairingJoin :=
  NonzeroJoin.nonzeroPairingJoin_of ResonantAzimuthal.proof MagneticTimeAnalytic.proof
    AngularDefect.proof

end QS
