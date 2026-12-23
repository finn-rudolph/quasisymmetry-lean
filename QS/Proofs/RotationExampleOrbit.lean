module

public import QS.Proofs.RegularActionLeaf
public import QS.Proofs.FillingExampleChart
public import QS.Proofs.RotationExampleAction
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The `orbit` and `orientation` clauses of `IsRegularAngularAction` for a given action
(`statements/RegularAngularAction.md`).

* `orbit_of_rep`: if on every leaf one primitive representation carries the angular description,
  every primitive representation does (`angular_description_transfer`).
* `orientation_of_orbit`: the `orbit` clause and continuity of `K` give the `orientation` clause
  (`sign_const_of_family`, as in `Setting.orientation`).
* `hasAngularOrbit_chart`: the vertical rotation is the translation `φ ↦ φ + v` in the charts
  `chart r A g`, with generator `∂_φ`; so it has the angular description with `(M, N) = (1, 0)`,
  `ε = 1` in every such chart. -/

@[expose] public section

namespace QS.RotationExample

open Real FillingExample JointBoozer

variable {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3} {K : E3 → E3}

/-- **The `orbit` clause from one primitive representation per leaf.** -/
theorem orbit_of_rep (hF : FrameHyp V B s) (hcpt : ∀ t ∈ I, IsCompact (leaf V s t))
    (hrep : ∀ t ∈ I, ∃ (X₀ : ℝ × ℝ → E3) (M₀ N₀ : ℤ) (b₀ : ℝ → ℝ) (ε₀ : ℝ),
      IsPrimitiveRepresentation (leaf V s t) B s X₀ M₀ N₀ b₀ ∧ (ε₀ = 1 ∨ ε₀ = -1) ∧
        HasAngularOrbit Φ K X₀ M₀ N₀ ε₀) :
    ∀ t ∈ I, ∀ (X : ℝ × ℝ → E3) (M N : ℤ) (b : ℝ → ℝ),
      IsPrimitiveRepresentation (leaf V s t) B s X M N b →
        ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ HasAngularOrbit Φ K X M N ε := by
  intro t ht X M N b hX
  obtain ⟨X₀, M₀, N₀, b₀, ε₀, hX₀, hε₀, hO⟩ := hrep t ht
  obtain ⟨ε, hε, hK, hΦ⟩ := angular_description_transfer hF (hcpt t ht) hX₀ hX hε₀
    (fun u => (hO u).1) (fun u v => (hO u).2 v)
  exact ⟨ε, hε, fun u => ⟨hK u, fun v => hΦ u v⟩⟩

/-- **The `orientation` clause from the `orbit` clause** and continuity of the generator. -/
theorem orientation_of_orbit (hK : ContinuousOn K V)
    (horbit : ∀ t ∈ I, ∀ (X : ℝ × ℝ → E3) (M N : ℤ) (b : ℝ → ℝ),
      IsPrimitiveRepresentation (leaf V s t) B s X M N b →
        ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ HasAngularOrbit Φ K X M N ε) :
    ∀ D : Set ℝ, IsBandInterval I D →
      ∀ X : ℝ → ℝ × ℝ → E3, IsJointFamily V B s D X →
        ∀ M N : ℤ, HasFamilyPhase B D X M N →
          ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t ∈ D, HasAngularOrbit Φ K (X t) M N ε := by
  intro D hD Y hY M' N' hph
  obtain ⟨hDI, hDo, hDc, ⟨t₀, ht₀⟩⟩ := hD
  have hrep : ∀ t ∈ D, ∃ ε' : ℝ, (ε' = 1 ∨ ε' = -1) ∧ HasAngularOrbit Φ K (Y t) M' N' ε' := by
    intro t ht
    obtain ⟨b, hb⟩ := hph t ht
    exact horbit t (hDI ht) (Y t) M' N' b ⟨hY.chart t ht, hb⟩
  have hk : ((N' : ℝ), (M' : ℝ)) ≠ 0 := by
    obtain ⟨b, hb⟩ := hph t₀ ht₀
    exact RegularAction.pair_ne_zero hb.1
  obtain ⟨ε', hε', hK'⟩ := sign_const_of_family hDo hDc.isPreconnected hY hK hk
    (fun t ht => by
      obtain ⟨e, he, hO⟩ := hrep t ht
      exact ⟨e, he, fun u => (hO u).1⟩) ht₀
  refine ⟨ε', hε', fun t ht => ?_⟩
  obtain ⟨e, he, hO⟩ := hrep t ht
  have hee : e = ε' := by
    have h1 := ((hO 0).1).symm.trans (hK' t ht 0)
    have h2 := (hY.chart t ht).immersion 0 h1
    have h3 : (e - ε') • ((N' : ℝ), (M' : ℝ)) = 0 := by rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact absurd h4 hk
  rw [← hee]
  exact hO

/-! ### The rotation in the charts of the fillings -/

theorem north_eq_frame (ψ : ℝ) : north = frame ψ 0 0 1 := by
  apply ext3 <;> simp [north, frame]

theorem rot_frame (v ψ a b c : ℝ) :
    rotatePoint 0 north v (frame ψ a b c) = frame (ψ + v) a b c := by
  apply ext3 <;> simp only [rotatePoint_apply0, rotatePoint_apply1, rotatePoint_apply2,
    frame_apply0, frame_apply1, frame_apply2, cos_add, sin_add] <;> ring

theorem cross_north_frame (ψ a b c : ℝ) : cross north (frame ψ a b c) = frame ψ (-b) a 0 := by
  rw [north_eq_frame ψ, cross_frame]
  congr 1 <;> ring

theorem rot_chart (r : ℝ) (A g : ℝ → ℝ) (u : ℝ × ℝ) (v : ℝ) :
    rotatePoint 0 north v (chart r A g u) = chart r A g (u + v • ((0 : ℝ), (1 : ℝ))) := by
  simp only [chart, rot_frame, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_zero,
    add_zero, mul_one]
  congr 1; ring

/-- In the charts `chart r A g` the rotation is `φ ↦ φ + v` and `K = ∂_φ`. -/
theorem hasAngularOrbit_chart {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {A g A' g' : ℝ → ℝ}
    (h : IsReparam A g A' g') :
    HasAngularOrbit (rotatePoint 0 north) (cross north) (chart r A g) 1 0 1 := by
  have hk : (1 : ℝ) • (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)) = ((0 : ℝ), (1 : ℝ)) := by simp
  show ∀ u : ℝ × ℝ, cross north (chart r A g u) =
      fderiv ℝ (chart r A g) u ((1 : ℝ) • (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ))) ∧
      ∀ v : ℝ, rotatePoint 0 north v (chart r A g u) =
        chart r A g (u + v • ((1 : ℝ) • (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ))))
  intro u
  rw [hk]
  refine ⟨?_, fun v => rot_chart r A g u v⟩
  rw [fderiv_chart_snd hr0 hr1 h, chart, cross_north_frame, neg_zero]

end QS.RotationExample

namespace QS.RotationExample

open Real FillingExample JointBoozer
open scoped ContDiff

/-! ### The rotation as regular action data -/

/-- **The vertical rotation as regular angular action data** on a rotation-invariant regular band
off the vertical axis, for a rotation-equivariant field and a rotation-invariant label, given one
chart per leaf in which the rotation is a translation. The pointwise profile identities remain
as hypotheses. -/
theorem isRegularAngularAction_rot {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {Ψ : E3 → ℝ} {A a : ℝ → ℝ} (hband : IsRegularBand V B p s I)
    (hV : ∀ v : ℝ, ∀ x ∈ V, rotatePoint 0 north v x ∈ V) (hq : ∀ x ∈ V, q x ≠ 0)
    (hBrot : ∀ x ∈ V, ∀ v : ℝ, B (rotatePoint 0 north v x) = rotateVector north v (B x))
    (hsrot : ∀ x ∈ V, ∀ v : ℝ, s (rotatePoint 0 north v x) = s x)
    (hrep : ∀ t ∈ I, ∃ (X₀ : ℝ × ℝ → E3) (M₀ N₀ : ℤ) (b₀ : ℝ → ℝ) (ε₀ : ℝ),
      IsPrimitiveRepresentation (leaf V s t) B s X₀ M₀ N₀ b₀ ∧ (ε₀ = 1 ∨ ε₀ = -1) ∧
        HasAngularOrbit (rotatePoint 0 north) (cross north) X₀ M₀ N₀ ε₀)
    (hA : ContDiffOn ℝ ∞ A I) (ha : ContDiffOn ℝ ∞ a I) (hne : ∀ t ∈ I, A t ≠ 0 ∨ a t ≠ 0)
    (hprim : IsActionPrimitive V B (cross north) Ψ) (hrad : HasRadialPrimitive V s I Ψ a)
    (hpair : ∀ x ∈ V, angularPairing B (cross north) x = A (s x))
    (hspeed : ∀ x ∈ V, gradient Ψ x = a (s x) • gradient s x)
    (hdec : ∀ x ∈ V, strengthSq B x • cross north x =
      A (s x) • B x + a (s x) • cross (gradient s x) (B x)) :
    IsRegularAngularAction V B s I (rotatePoint 0 north) (cross north) Ψ A a := by
  have hF := frameHyp_of_band hband
  have hBd : ∀ x ∈ V, DifferentiableAt ℝ B x := fun x hx =>
    (hF.contDiffAt_field hx).differentiableAt (by simp)
  have hsd : ∀ x ∈ V, DifferentiableAt ℝ s x := fun x hx =>
    (hF.contDiffAt_label hx).differentiableAt (by simp)
  have horbit := orbit_of_rep hF hband.label.compact hrep
  exact {
    action := isFreeCircleAction_rot hV hq
    orbit := horbit
    orientation := orientation_of_orbit contDiff_cross_north.continuous.continuousOn horbit
    label_invariant := fun x hx v => hsrot x hx v
    strength_invariant := fun x hx v => strengthSq_equivariant (hBrot x hx) v
    field_invariant := fun x hx v => field_invariant_rot (hBrot x hx) v
    volume_invariant := fun x _ v => det_fderiv_rot v x
    tangent := fun x hx => fderiv_invariant (hsd x hx) (hsrot x hx)
    strength_deriv := fun x hx =>
      fderiv_invariant (hBd x hx).hasFDerivAt.norm_sq.differentiableAt
        (strengthSq_equivariant (hBrot x hx))
    commute := fun x hx => lieBracket_equivariant (hBd x hx) (hBrot x hx)
    solenoidal := fun x _ => divergence_cross_north x
    pairing_smooth := hA
    speed_smooth := ha
    no_common_zero := hne
    primitive := hprim
    radial := hrad
    pairing := hpair
    speed := hspeed
    decomposition := hdec }

end QS.RotationExample
