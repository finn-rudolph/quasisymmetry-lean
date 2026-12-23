module

public import QS.Defs.CircularVacuumOne
public import QS.Defs.IsodynamicJoin
public import QS.Proofs.CircularVacuumOneJoin
import QS.Proofs.CircularVacuumOneExistence
import QS.Proofs.CircularVacuumOneBoozer
import QS.Proofs.CircularVacuumIsoJoin
import QS.Proofs.CircularVacuumCollar
import QS.Proofs.RotationExampleOrbit
import QS.Proofs.RotationExampleAction
import QS.Proofs.RegularActionReverse
import QS.Proofs.JointBoozerChange
import QS.Proofs.FillingExampleAngles
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The pairing-one circular vacuum witness (`IsoJoin.circularVacuum` with
`m = 1`) from the pairing-one collar.

The field `B = -H + A` (poloidal part `-a⁻¹ ∂_θY/|∂_θY|²`, toroidal part `e_φ/ρ`) has, with the
rotation `K = e_z × x` about the vertical axis, pairing `B · K = 1`, `∇lab = B × K` (speed
`a = 1`, primitive `Ψ = lab`), and hence `|B|² K = B + ∇lab × B`. The regular action is the
rotation, as in `RotationExample`, with the `orbit` clause vacuous on the join. The joint
charts are the Boozer charts of `exists_boozerFamily` (`CircularVacuumOneBoozer`): the flux
chart `G (t, ·, ·)` itself is not a joint chart when the pairing is one. -/

@[expose] public section

namespace QS.CircularVacuumOne

open Real FillingExample RotationExample JointBoozer Filter Topology
open scoped ContDiff

noncomputable section

variable {Y : ℝ × ℝ → ℝ × ℝ} {δ ε : ℝ}

/-! ### The rotation -/

theorem rot_G (v : ℝ) (m : Q) : rotatePoint 0 north v (G Y m) = G Y (m.1, (m.2.1, m.2.2 + v)) := by
  simp only [G, rot_frame]

theorem rot_mem_V {v : ℝ} {x : E3} (hx : x ∈ V Y ε) : rotatePoint 0 north v x ∈ V Y ε := by
  obtain ⟨m, hm, rfl⟩ := hx
  rw [rot_G]
  exact ⟨(m.1, (m.2.1, m.2.2 + v)), mem_slab.2 (mem_slab.1 hm), rfl⟩

theorem q_ne_zero (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {x : E3}
    (hx : x ∈ V Y ε) : FillingExample.q x ≠ 0 := by
  obtain ⟨m, hm, rfl⟩ := hx
  simp only [G, q_frame]
  have := rad_pos h (slab_mono C.le hm)
  simp only [rad] at this
  positivity

theorem field_rot (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {x : E3}
    (hx : x ∈ V Y ε) (v : ℝ) :
    field Y ε (rotatePoint 0 north v x) = rotateVector north v (field Y ε x) := by
  obtain ⟨m, hm, rfl⟩ := hx
  have hm' : ((m.1, (m.2.1, m.2.2 + v)) : Q) ∈ slab ε := mem_slab.2 (mem_slab.1 hm)
  rw [rotateVector_eq_rotatePoint, rot_G, field_G h C hm', field_G h C hm]
  simp only [H1, rot_frame]
  rfl

theorem lab_rot (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {x : E3}
    (hx : x ∈ V Y ε) (v : ℝ) : lab Y ε (rotatePoint 0 north v x) = lab Y ε x := by
  obtain ⟨m, hm, rfl⟩ := hx
  have hm' : ((m.1, (m.2.1, m.2.2 + v)) : Q) ∈ slab ε := mem_slab.2 (mem_slab.1 hm)
  rw [rot_G, lab_G h C hm', lab_G h C hm]

/-! ### Pairing, primitive and decomposition -/

theorem gradient_lab_cross (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {x : E3}
    (hx : x ∈ V Y ε) : gradient (lab Y ε) x = cross (field Y ε x) (cross north x) := by
  obtain ⟨m, hm, rfl⟩ := hx
  rw [(gradient_lab_G h C hm).1, field_G h C hm]
  simp only [E, H1, G, cross_north_frame, cross_frame, rad]
  congr 1 <;> ring

theorem pairing (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {x : E3}
    (hx : x ∈ V Y ε) : angularPairing (field Y ε) (cross north) x = 1 := by
  obtain ⟨m, hm, rfl⟩ := hx
  have hr := (rad_pos h (slab_mono C.le hm)).ne'
  rw [angularPairing, field_G h C hm, H1, G, cross_north_frame, inner_frame]
  simp only [rad] at hr ⊢
  field_simp
  ring

theorem decomposition (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {x : E3}
    (hx : x ∈ V Y ε) :
    strengthSq (field Y ε) x • cross north x =
      (1 : ℝ) • field Y ε x + (1 : ℝ) • cross (gradient (lab Y ε) x) (field Y ε x) := by
  have hp := pairing h C hx
  rw [angularPairing] at hp
  rw [gradient_lab_cross h C hx, cross_cross_eq_left, real_inner_self_eq_norm_sq,
    real_inner_comm, hp, strengthSq]
  module

theorem rotationField_eq : rotationField 0 north = cross north := by
  funext x; simp [rotationField]

/-! ### Thinning the collar -/

theorem IsCollar.thin (C : IsCollar δ ε Y) {η : ℝ} (h0 : 0 < η) (hle : η ≤ ε) :
    IsCollar δ η Y where
  pos := h0
  le := hle.trans C.le
  n2_pos m hm := C.n2_pos m (slab_mono hle hm)
  inj t ht t' ht' θ θ' e := C.inj t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    t' ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ θ θ' e

/-- Off the join, `|B|²` differs at `θ = 0` and `θ = π`. -/
theorem exists_nonconstant (h : IsPairingOneSolution δ Y) :
    ∃ η > 0, ∀ t ∈ Set.Ioo (-η) η, t ≠ 0 →
      ‖H1 Y (t, ((0 : ℝ), (0 : ℝ)))‖ ^ 2 ≠ ‖H1 Y (t, (π, (0 : ℝ)))‖ ^ 2 := by
  have h1 := join_time_deriv h ((0 : ℝ), (0 : ℝ))
  have h2 := join_time_deriv h (π, (0 : ℝ))
  have hd := h1.sub h2
  have hne : (rJ ((0 : ℝ), (0 : ℝ)).1 - rJ (π, (0 : ℝ)).1 : ℝ) ≠ 0 :=
    sub_ne_zero.2 rJ_ne
  have hev := hd.eventually_ne (c := 0) hne
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨η, hη, hball⟩ := hev
  refine ⟨η, hη, fun t ht t0 => ?_⟩
  have hdist : dist t 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨ht.1, ht.2⟩
  have := hball hdist t0
  exact sub_ne_zero.1 this

/-! ### Leaves -/

theorem strength_rot (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {x : E3}
    (hx : x ∈ V Y ε) (v : ℝ) :
    ‖field Y ε (rotatePoint 0 north v x)‖ = ‖field Y ε x‖ := by
  have := strengthSq_equivariant (field_rot h C hx) v
  simp only [strengthSq] at this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- A joint chart translated by the rotation is a primitive representation with
`(M, N) = (1, 0)` on a leaf of nonconstant strength. -/
theorem rep (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {t : ℝ}
    (ht : t ∈ Set.Ioo (-ε) ε) {X : ℝ × ℝ → E3}
    (hX : IsJointChart (leaf (V Y ε) (lab Y ε) t) (field Y ε) (lab Y ε) X)
    (hO : HasAngularOrbit (rotatePoint 0 north) (cross north) X 1 0 1)
    (hne : ‖H1 Y (t, ((0 : ℝ), (0 : ℝ)))‖ ^ 2 ≠ ‖H1 Y (t, (π, (0 : ℝ)))‖ ^ 2) :
    IsPrimitiveRepresentation (leaf (V Y ε) (lab Y ε) t) (field Y ε) (lab Y ε) X 1 0
      (fun θ => ‖field Y ε (X (θ, 0))‖) := by
  have hmem : ∀ u, X u ∈ V Y ε := fun u => by
    have hu : X u ∈ leaf (V Y ε) (lab Y ε) t := hX.range_eq ▸ Set.mem_range_self u
    exact hu.1
  have hshift : ∀ u : ℝ × ℝ, ‖field Y ε (X u)‖ = ‖field Y ε (X (u.1, 0))‖ := by
    intro u
    have e := (hO (u.1, 0)).2 u.2
    simp only [Int.cast_zero, Int.cast_one, one_smul] at e
    have e' : ((u.1, 0) : ℝ × ℝ) + u.2 • ((0 : ℝ), (1 : ℝ)) = u := by ext <;> simp
    rw [e'] at e
    rw [← e, strength_rot h C (hmem _)]
  refine ⟨hX, by simp, ?_, ?_, ?_⟩
  · intro θ
    simp only
    have : X (θ + 2 * π, 0) = X (θ, 0) :=
      (hX.fibers _ _).2 ⟨⟨1, by ring⟩, ⟨0, by ring⟩⟩
    rw [this]
  · have hm0 : ((t, ((0 : ℝ), (0 : ℝ))) : Q) ∈ slab ε := mem_slab.2 ht
    have hmπ : ((t, (π, (0 : ℝ))) : Q) ∈ slab ε := mem_slab.2 ht
    have l0 : G Y (t, ((0 : ℝ), (0 : ℝ))) ∈ leaf (V Y ε) (lab Y ε) t := by
      rw [leaf_eq h C ht]; exact ⟨_, rfl⟩
    have lπ : G Y (t, (π, (0 : ℝ))) ∈ leaf (V Y ε) (lab Y ε) t := by
      rw [leaf_eq h C ht]; exact ⟨_, rfl⟩
    rw [← hX.range_eq] at l0 lπ
    obtain ⟨u0, hu0⟩ := l0
    obtain ⟨uπ, huπ⟩ := lπ
    refine ⟨u0.1, uπ.1, fun e => hne ?_⟩
    have e' : ‖field Y ε (X u0)‖ = ‖field Y ε (X uπ)‖ := by
      rw [hshift u0, hshift uπ]; exact e
    rw [hu0, huπ, field_G h C hm0, field_G h C hmπ] at e'
    rw [e']
  · intro u
    simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, sub_zero]
    exact hshift u

/-! ### The rotation as regular action -/

theorem regularAction (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y)
    {Xb : ℝ → ℝ × ℝ → E3}
    (hXb : IsJointFamily (V Y ε) (field Y ε) (lab Y ε) (Set.Ioo (-ε) ε) Xb)
    (hO : ∀ t ∈ Set.Ioo (-ε) ε, HasAngularOrbit (rotatePoint 0 north) (cross north) (Xb t) 1 0 1)
    (hnc : ∀ t ∈ Set.Ioo (-ε) ε, t ≠ 0 →
      ‖H1 Y (t, ((0 : ℝ), (0 : ℝ)))‖ ^ 2 ≠ ‖H1 Y (t, (π, (0 : ℝ)))‖ ^ 2) :
    IsRegularAngularAction (V Y ε) (field Y ε) (lab Y ε) (Set.Ioo (-ε) ε)
      (rotatePoint 0 north) (cross north) (lab Y ε) (fun _ => 1) (fun _ => 1) := by
  have hband : IsRegularBand (V Y ε) (field Y ε) (fun _ => 0) (lab Y ε) (Set.Ioo (-ε) ε) :=
    ⟨equilibrium h C, regularLabel h C⟩
  have hF := frameHyp_of_band hband
  have hBd : ∀ x ∈ V Y ε, DifferentiableAt ℝ (field Y ε) x := fun x hx =>
    (hF.contDiffAt_field hx).differentiableAt (by simp)
  have hsd : ∀ x ∈ V Y ε, DifferentiableAt ℝ (lab Y ε) x := fun x hx =>
    (hF.contDiffAt_label hx).differentiableAt (by simp)
  have hrep : ∀ t ∈ Set.Ioo (-ε) ε \ {0}, ∃ (X₀ : ℝ × ℝ → E3) (M₀ N₀ : ℤ) (b₀ : ℝ → ℝ) (ε₀ : ℝ),
      IsPrimitiveRepresentation (leaf (V Y ε) (lab Y ε) t) (field Y ε) (lab Y ε) X₀ M₀ N₀ b₀ ∧
        (ε₀ = 1 ∨ ε₀ = -1) ∧ HasAngularOrbit (rotatePoint 0 north) (cross north) X₀ M₀ N₀ ε₀ :=
    fun t ht => ⟨Xb t, 1, 0, _, 1,
      rep h C ht.1 (hXb.chart t ht.1) (hO t ht.1) (hnc t ht.1 ht.2), Or.inl rfl, hO t ht.1⟩
  have horbit0 := orbit_of_rep (I := Set.Ioo (-ε) ε \ {0}) hF
    (fun t ht => hband.label.compact t ht.1) hrep
  have horbit : ∀ t ∈ Set.Ioo (-ε) ε, ∀ (X' : ℝ × ℝ → E3) (M N : ℤ) (b : ℝ → ℝ),
      IsPrimitiveRepresentation (leaf (V Y ε) (lab Y ε) t) (field Y ε) (lab Y ε) X' M N b →
        ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ HasAngularOrbit (rotatePoint 0 north) (cross north) X' M N e := by
    intro t ht X' M N b hX'
    by_cases t0 : t = 0
    · subst t0
      exact (CircularVacuum.no_rep_of_unit hX' fun x hx => strength_join h C hx).elim
    · exact horbit0 t ⟨ht, t0⟩ X' M N b hX'
  exact {
    action := isFreeCircleAction_rot (fun _ _ hx => rot_mem_V hx) fun _ hx => q_ne_zero h C hx
    orbit := horbit
    orientation := orientation_of_orbit contDiff_cross_north.continuous.continuousOn horbit
    label_invariant := fun x hx v => lab_rot h C hx v
    strength_invariant := fun x hx v => strengthSq_equivariant (field_rot h C hx) v
    field_invariant := fun x hx v => field_invariant_rot (field_rot h C hx) v
    volume_invariant := fun x _ v => det_fderiv_rot v x
    tangent := fun x hx => fderiv_invariant (hsd x hx) (lab_rot h C hx)
    strength_deriv := fun x hx =>
      fderiv_invariant (hBd x hx).hasFDerivAt.norm_sq.differentiableAt
        (strengthSq_equivariant (field_rot h C hx))
    commute := fun x hx => lieBracket_equivariant (hBd x hx) (field_rot h C hx)
    solenoidal := fun x _ => divergence_cross_north x
    pairing_smooth := contDiffOn_const
    speed_smooth := contDiffOn_const
    no_common_zero := fun _ _ => Or.inr one_ne_zero
    primitive := ⟨hband.label.smooth, fun x hx => gradient_lab_cross h C hx⟩
    radial := ⟨id, contDiffOn_id, fun t _ => hasDerivAt_id t, fun _ _ => rfl⟩
    pairing := fun x hx => pairing h C hx
    speed := fun x _ => (one_smul ℝ _).symm
    decomposition := fun x hx => decomposition h C hx }

/-! ### The first label derivative of the strength on the join -/

/-- `rJ` at the angle of the chosen preimage. -/
def rJoin (Y : ℝ × ℝ → ℝ × ℝ) (ε : ℝ) (x : E3) : ℝ := rJ (preim Y ε x).2.1

theorem rJ_add_int_mul (θ : ℝ) (k : ℤ) : rJ (θ + (k : ℝ) * (2 * π)) = rJ θ := by
  have hc : cos (θ + (k : ℝ) * (2 * π)) = cos θ := by
    have : Function.Periodic cos (2 * π) := cos_periodic
    exact this.int_mul k θ
  have hk : kn (θ + (k : ℝ) * (2 * π)) = kn θ := by simp only [kn, hc, coef_add_int_mul]
  simp only [rJ, hk, hc, coef_add_int_mul]

theorem rJoin_G (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {m : Q}
    (hm : m ∈ slab ε) : rJoin Y ε (G Y m) = rJ m.2.1 := by
  obtain ⟨-, ⟨k, hk⟩, -⟩ := preim_G h C hm
  simp only [rJoin]
  rw [show (preim Y ε (G Y m)).2.1 = m.2.1 + (k : ℝ) * (2 * π) by linarith, rJ_add_int_mul]

end

/-- **The pairing-one circular vacuum witness**, from a solution of the pairing-one
Cauchy problem and the Boozer charts `exists_boozerFamily`. -/
public theorem _root_.QS.IsoJoin.circularVacuum_one_of_solution {δ : ℝ}
    {Y : ℝ × ℝ → ℝ × ℝ} (h : IsPairingOneSolution δ Y) :
    ∃ (d : IsoJoin) (X : ℝ → ℝ × ℝ → E3),
      d.Vacuum 1 ∧ IsFamilyTranslation d.V d.B d.s d.I X 1 0 d.Φ d.K ∧
      ∃ r : E3 → ℝ, (∀ x ∈ d.S, fderiv ℝ (strengthSq d.B) x = r x • fderiv ℝ d.s x) ∧
        ∃ x ∈ d.S, ∃ y ∈ d.S, r x ≠ r y := by
  obtain ⟨ε₀, C₀⟩ := exists_collar h
  obtain ⟨η, hη, hnc₀⟩ := exists_nonconstant h
  set ε := min ε₀ η with hε
  have C : IsCollar δ ε Y := C₀.thin (lt_min C₀.pos hη) (min_le_left _ _)
  have hnc : ∀ t ∈ Set.Ioo (-ε) ε, t ≠ 0 →
      ‖H1 Y (t, ((0 : ℝ), (0 : ℝ)))‖ ^ 2 ≠ ‖H1 Y (t, (π, (0 : ℝ)))‖ ^ 2 := fun t ht t0 =>
    hnc₀ t ⟨by linarith [ht.1, min_le_right ε₀ η], by linarith [ht.2, min_le_right ε₀ η]⟩ t0
  obtain ⟨Xb, hXb, hO⟩ := exists_boozerFamily h C
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.2 C.pos, C.pos⟩
  have hK := rotationField_eq
  let d : IsoJoin :=
    { V := V Y ε, B := field Y ε, p := fun _ => 0, s := lab Y ε, I := Set.Ioo (-ε) ε,
      Φ := rotatePoint 0 north, K := rotationField 0 north, Ψ := lab Y ε, A := fun _ => 1,
      a := fun _ => 1, o := 0, e := north, t₀ := 0 }
  have hS : d.S = leaf (V Y ε) (lab Y ε) 0 := rfl
  have unit : ∀ x ∈ d.S, strengthSq d.B x = 1 := fun x hx => strength_join h C hx
  refine ⟨d, Xb, ⟨⟨⟨⟨equilibrium h C, regularLabel h C⟩, ?_, CircularVacuum.norm_north, h0, ?_⟩,
    ⟨?_, ?_, ?_⟩⟩, rfl, rfl, rfl, rfl, rfl, rfl, unit⟩, ?_, rJoin Y ε, ?_, ?_⟩
  · show IsRegularAngularAction (V Y ε) (field Y ε) (lab Y ε) (Set.Ioo (-ε) ε)
      (rotatePoint 0 north) (rotationField 0 north) (lab Y ε) (fun _ => 1) (fun _ => 1)
    rw [hK]; exact regularAction h C hXb hO hnc
  · intro x _ m
    show iteratedFDeriv ℝ m (rotationField 0 north - rotationField 0 north) x = 0
    rw [sub_self]
    simp
  · intro t ht t0
    exact ⟨Xb t, 1, 0, _, rep h C ht (hXb.chart t ht) (hO t ht) (hnc t ht t0)⟩
  · exact ⟨Xb 0, hXb.chart 0 h0⟩
  · intro x hx y hy
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (unit x hx)).trans
      ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (unit y hy)).symm
  · show IsFamilyTranslation (V Y ε) (field Y ε) (lab Y ε) (Set.Ioo (-ε) ε) Xb 1 0
      (rotatePoint 0 north) (rotationField 0 north)
    rw [hK]
    exact { family := hXb
            coprime := by simp
            action := isFreeCircleAction_rot (fun _ _ hx => rot_mem_V hx)
              fun _ hx => q_ne_zero h C hx
            orbit := hO }
  · intro x hx
    show fderiv ℝ (strengthSq (field Y ε)) x = rJoin Y ε x • fderiv ℝ (lab Y ε) x
    rw [hS, leaf_eq h C h0] at hx
    obtain ⟨u, rfl⟩ := hx
    have hu : ((0, u) : Q) ∈ slab ε := mem_slab.2 h0
    rw [rJoin_G h C hu]
    exact strength_deriv_join h C u
  · have m0 : ((0, (0, 0)) : Q) ∈ slab ε := mem_slab.2 h0
    have m1 : ((0, (π, 0)) : Q) ∈ slab ε := mem_slab.2 h0
    refine ⟨G Y (0, (0, 0)), by rw [hS, leaf_eq h C h0]; exact ⟨_, rfl⟩,
      G Y (0, (π, 0)), by rw [hS, leaf_eq h C h0]; exact ⟨_, rfl⟩, ?_⟩
    rw [rJoin_G h C m0, rJoin_G h C m1]
    exact rJ_ne

/-- **Circular vacuum with pairing one**, from the Cauchy–Kovalevskaya solution. -/
public theorem _root_.QS.IsoJoin.circularVacuum_one :
    ∃ (d : IsoJoin) (X : ℝ → ℝ × ℝ → E3),
      d.Vacuum 1 ∧ IsFamilyTranslation d.V d.B d.s d.I X 1 0 d.Φ d.K ∧
      ∃ r : E3 → ℝ, (∀ x ∈ d.S, fderiv ℝ (strengthSq d.B) x = r x • fderiv ℝ d.s x) ∧
        ∃ x ∈ d.S, ∃ y ∈ d.S, r x ≠ r y := by
  obtain ⟨δ, Y, h⟩ := exists_pairingOneSolution
  exact IsoJoin.circularVacuum_one_of_solution h

end QS.CircularVacuumOne
