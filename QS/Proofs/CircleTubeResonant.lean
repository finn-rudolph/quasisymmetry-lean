module

public import QS.Defs.CoreAction
public import QS.Defs.RotationMatch
public import QS.Statements.ClosedFrenetCircle
public import QS.Statements.ResonantAzimuthal
public import QS.Statements.NonzeroPairingJoin
import QS.Proofs.CoreRotationBasics
import QS.Proofs.CircleTubeGeometry
import QS.Proofs.CircleTubeOrbit
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Interval.Set.OrdConnected

/-! The case of `CircleRotation` with an open interval of zero phase speed. `ResonantAzimuthal` gives
one unit rotation on the zero-speed shell. Apply `NonzeroPairingJoin` at the infimum of the
agreement interval to carry it down to every level below the shell (`matches_below`). The levels
accumulate on the core, so the rotation is the generator on `Γ` as well. Then
`ClosedFrenetCircle` identifies it with a rotation about the given centre and normal
(`tube_of_zero_interval`). -/

namespace QS

open Filter Topology

/-- The punctured solid of an angular filling is a regular band. -/
public theorem IsAngularFilling.regularBand {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ}
    {I : Set ℝ} (fill : IsAngularFilling U Γ B p s I) : IsRegularBand (U \ Γ) B p s I :=
  have h := fill.equilibrium
  have inc : U \ Γ ⊆ U := Set.sdiff_subset
  ⟨⟨fill.label.isOpen, h.field_smooth.mono inc, h.pressure_smooth.mono inc,
    fun x hx => h.nonzero x hx.1, fun x hx => h.solenoidal x hx.1,
    fun x hx => h.balance x hx.1⟩, fill.label⟩

/-- Agreement with a fixed unit rotation on the levels just below `t₁` extends, by
`NonzeroPairingJoin` and connectedness, to every level below `t₁`, provided the pairing has no
zero there. -/
public theorem matches_below (join : NonzeroPairingJoin) {V : Set E3} {B : E3 → E3}
    {p s : E3 → ℝ} {I : Set ℝ} (band : IsRegularBand V B p s I)
    (leaves : HasAngularLeaves V B s I) {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ}
    {A a : ℝ → ℝ} (act : IsRegularAngularAction V B s I Φ K Ψ A a) {o e : E3} (he : ‖e‖ = 1)
    {τ t₁ : ℝ} (hτ : τ < t₁) (hτI : Set.Ioo τ t₁ ⊆ I)
    (seed : MatchesRotationOn V s (Set.Ioo τ t₁) K o e)
    (hA : ∀ t ∈ I, t < t₁ → A t ≠ 0) :
    MatchesRotationOn V s (I ∩ Set.Iio t₁) K o e := by
  set G : Set ℝ := {t | Set.EqOn K (rotationField o e) (leaf V s t)} with hG
  set J := I ∩ Set.Iio t₁ with hJ
  set u : Set ℝ := {t | ∃ τ' < t, Set.Ioo τ' t₁ ⊆ G} with hu
  have hJc : J.OrdConnected := band.label.interval_connected.inter Set.ordConnected_Iio
  have hJo : IsOpen J := band.label.interval_open.inter isOpen_Iio
  have uopen : IsOpen u := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨τ', hτ', sub⟩
    exact Filter.mem_of_superset (Ioi_mem_nhds hτ') fun t' ht' => ⟨τ', ht', sub⟩
  have seedG : Set.Ioo τ t₁ ⊆ G := fun t ht => seed t ht
  have nonempty : (J ∩ u).Nonempty := by
    refine ⟨(τ + t₁) / 2, ⟨hτI ⟨by linarith, by linarith⟩, ?_⟩, τ, by linarith, seedG⟩
    show (τ + t₁) / 2 < t₁
    linarith
  have closed : closure u ∩ J ⊆ u := by
    rintro t ⟨hcl, htI, htt⟩
    have above : Set.Ioo t t₁ ⊆ G := by
      intro t' ht'
      obtain ⟨h, hh, ⟨τ', hτ', sub⟩⟩ :=
        mem_closure_iff_nhds.mp hcl (Set.Iio t') (Iio_mem_nhds ht'.1)
      exact sub ⟨hτ'.trans hh, ht'.2⟩
    have hJband : IsBandInterval I J := ⟨Set.inter_subset_left, hJo, hJc, t, htI, htt⟩
    obtain ⟨E, hE, htE, eqE⟩ := join _ _ _ _ _ band leaves _ _ _ _ _ act o e he J hJband t
      ⟨htI, htt⟩ (hA t htI htt) (Or.inr fun t' ht' => above ⟨ht'.2, ht'.1.2⟩)
    obtain ⟨l, m, ⟨hl, hm⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hE.2.1.mem_nhds htE)
    refine ⟨l, hl, fun y hy => ?_⟩
    by_cases hym : y < m
    · exact eqE y (sub ⟨hy.1, hym⟩)
    · exact above ⟨hm.trans_le (not_lt.mp hym), hy.2⟩
  have hsub := hJc.isPreconnected.subset_of_closure_inter_subset uopen nonempty closed
  intro t ht
  obtain ⟨τ', hτ', sub⟩ := hsub ht
  exact sub ⟨hτ', ht.2⟩

/-- The branch with a zero-speed band interval below a cutoff of nonzero pairing. -/
public theorem tube_of_zero_interval (close : ClosedFrenetCircle) (res : ResonantAzimuthal)
    (join : NonzeroPairingJoin) {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (fill : IsAngularFilling U Γ B p s I) (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    {o e : E3} {r : ℝ} (circle : IsAxisCircle Γ o e r)
    {tc : ℝ} (hpos : ∀ τ ∈ I, τ < tc → A τ ≠ 0)
    {D : Set ℝ} (hD : IsBandInterval (I ∩ Set.Iio tc) D) (zero : ∀ t ∈ D, a t = 0) :
    ∃ n : E3, (n = e ∨ n = -e) ∧ ∃ t₀ ∈ I, IsBandInterval I (I ∩ Set.Iio t₀) ∧
      IsOpen (Γ ∪ {x | x ∈ U \ Γ ∧ s x < t₀}) ∧ Set.EqOn K (rotationField o n) Γ ∧
      MatchesRotationOn (U \ Γ) s (I ∩ Set.Iio t₀) K o n := by
  have band := fill.regularBand
  have act := core.extended.regular
  have hDI : IsBandInterval I D :=
    ⟨hD.1.trans Set.inter_subset_left, hD.2.1, hD.2.2.1, hD.2.2.2⟩
  obtain ⟨o', e', c, he', _, eqD, _⟩ := res _ _ _ _ _ band fill.angular _ _ _ _ _ act D hDI zero
  obtain ⟨t₁, ht₁⟩ := hD.2.2.2
  obtain ⟨τ, m, ⟨hτ, hm⟩, subD⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hD.2.1.mem_nhds ht₁)
  have ht₁I : t₁ ∈ I := (hD.1 ht₁).1
  have ht₁c : t₁ < tc := (hD.1 ht₁).2
  have seedSub : Set.Ioo τ t₁ ⊆ D := fun t ht => subD ⟨ht.1, ht.2.trans hm⟩
  have below := matches_below join band fill.angular act he' hτ
    (fun t ht => (hD.1 (seedSub ht)).1) (fun t ht => eqD t (seedSub ht))
    (fun t ht hlt => hpos t ht (hlt.trans ht₁c))
  -- the same rotation is the generator on the core
  obtain ⟨t', ht', ht'lt, _⟩ := exists_lt_of_mem_open fill.label.interval_open ht₁I
  have hK : ∀ x ∈ Γ, K x = rotationField o' e' x := by
    intro x hx
    have hU : U ∈ 𝓝 x := fill.equilibrium.isOpen.mem_nhds (fill.axis.1 hx)
    refine eq_at_core_of_tube circle (fill.enclosed t' ht').2 hx
      (core.extended.action.generator_smooth.continuousOn.continuousAt hU)
      (continuous_rotationField o' e').continuousAt ?_
    intro y hy hys
    have hsI : s y ∈ I := by
      rw [← fill.label.image_eq]
      exact ⟨y, hy, rfl⟩
    exact below (s y) ⟨hsI, hys.trans_lt ht'lt⟩ ⟨hy, rfl⟩
  -- `ClosedFrenetCircle` orients the circle, and the two rotations agree on it
  obtain ⟨n, sign, eqΓ⟩ := core_orientation close fill core circle
  have oriented : IsAxisCircle Γ o n r := by
    rcases sign with rfl | rfl
    · exact circle
    · exact circle.neg
  obtain ⟨γ, L, _, image, _⟩ := fill.axis.2
  have hx₀ : γ 0 ∈ Γ := image ▸ Set.mem_range_self 0
  have same : rotationField o' e' = rotationField o n :=
    rotationField_eq_of_eqOn_circle oriented hx₀ fun x hx => (hK x hx).symm.trans (eqΓ hx)
  refine ⟨n, sign, t₁, ht₁I,
    isBandInterval_Iio fill.label.interval_open fill.label.interval_connected ht₁I,
    fill.isOpen_tube ht₁I, eqΓ, ?_⟩
  intro t ht x hx
  rw [← same]
  exact below t ht hx

end QS
