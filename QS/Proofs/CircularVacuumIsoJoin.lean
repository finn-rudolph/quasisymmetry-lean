module

public import QS.Defs.CircularVacuum
public import QS.Defs.IsodynamicJoin
public import QS.Proofs.CircularVacuumCollar
import QS.Proofs.CircularVacuumExistence
import QS.Proofs.RotationExampleOrbit
import QS.Proofs.RotationExampleAction
import QS.Proofs.RegularActionReverse
import QS.Proofs.ZeroCircleScale
import QS.Proofs.JointBoozerChange
import QS.Proofs.FillingExampleAngles
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The zero-pairing circular vacuum witness (`IsoJoin.circularVacuum` with
`m = 0`) from the circular vacuum collar.

The collar field `B = ∂_θY/|∂_θY|²` has `∇s × B = -|B|² e_z × x`. Its negative `-B` has, with the
rotation `K = e_z × x` about the vertical axis, pairing `A = 0`, speed `a = 1` and primitive
`Ψ = s`: `∇s = (-B) × K` and `|B|² K = ∇s × (-B)`. The regular action is
`RotationExample.isRegularAngularAction_rot`, except that the `orbit` clause is vacuous on the
join, where the strength is constant. Off the join the strength is not constant on a leaf
(`∂ₜ|∂_θY|² = 2/ρ` differs at `θ = 0` and `θ = π`), after the collar is thinned. -/

@[expose] public section

namespace QS.CircularVacuum

open Real FillingExample RotationExample JointBoozer Filter Topology
open scoped ContDiff

noncomputable section

variable {Y : ℝ × ℝ → ℝ × ℝ} {δ ε : ℝ}

/-! ### Negating the field -/

theorem frame_neg_cv (ψ a b c : ℝ) : -frame ψ a b c = frame ψ (-a) (-b) (-c) := by
  rw [← neg_one_smul ℝ (frame ψ a b c), frame_smul]; simp

theorem cross_neg_left_cv (u v : E3) : cross (-u) v = -cross u v := by
  rw [← neg_one_smul ℝ u, cross_smul_left, neg_one_smul]

theorem curl_neg_cv (F : E3 → E3) (x : E3) : curl (-F) x = -curl F x := by
  have : -F = (-1 : ℝ) • F := by funext y; simp
  rw [this, ZeroCircle.curl_smul, neg_one_smul]

theorem boozer_neg {B : E3 → E3} {s : E3 → ℝ} {X : ℝ × ℝ → E3} {v : ℝ × ℝ} {b c : ℝ}
    (h : HasBoozerCoefficients B s X v b c) : HasBoozerCoefficients (-B) s X v (-b) (-c) := by
  intro u
  obtain ⟨h1, h2⟩ := h u
  refine ⟨?_, ?_⟩
  · show inner ℝ (-B (X u)) (fderiv ℝ X u v) = -b
    rw [inner_neg_left, h1]
  · show inner ℝ (gradient s (X u)) (cross (-B (X u)) (fderiv ℝ X u v)) /
      ‖gradient s (X u)‖ ^ 2 = -c
    rw [cross_neg_left_cv, inner_neg_right, neg_div, h2]

theorem jointChart_neg {S : Set E3} {B : E3 → E3} {s : E3 → ℝ} {X : ℝ × ℝ → E3}
    (h : IsJointChart S B s X) : IsJointChart S (-B) s X where
  contDiff := h.contDiff
  range_eq := h.range_eq
  fibers := h.fibers
  immersion := h.immersion
  coefficients := by
    obtain ⟨bθ, bφ, cθ, cφ, h1, h2⟩ := h.coefficients
    exact ⟨-bθ, -bφ, -cθ, -cφ, boozer_neg h1, boozer_neg h2⟩

theorem strengthSq_neg (B : E3 → E3) : strengthSq (-B) = strengthSq B := by
  funext x; simp [strengthSq]

theorem band_neg (h : IsCircularVacuumSolution δ Y) (C : IsCollar δ ε Y) :
    IsRegularBand (V Y ε) (-field Y ε) (fun _ => 0) (lab Y ε) (Set.Ioo (-ε) ε) where
  equilibrium :=
    { isOpen := V_open h C
      field_smooth := (field_smooth h C).neg
      pressure_smooth := contDiffOn_const
      nonzero := fun y hy => neg_ne_zero.2 (field_ne_zero h C hy)
      solenoidal := fun y hy => by
        rw [RegularAction.divergence_neg, divergence_field h C hy, neg_zero]
      balance := fun y hy => by
        rw [curl_neg_cv, curl_field h C hy, neg_zero, gradient_fun_const]
        simp [cross] }
  label :=
    { regularLabel h C with
      tangent := fun x hx => by
        rw [Pi.neg_apply, inner_neg_left, (regularLabel h C).tangent x hx, neg_zero] }

theorem translation_neg (h : IsCircularVacuumSolution δ Y) (C : IsCollar δ ε Y) :
    IsFamilyTranslation (V Y ε) (-field Y ε) (lab Y ε) (Set.Ioo (-ε) ε) (X Y) 1 0
      (rotatePoint 0 north) (cross north) :=
  let T := translation h C
  { family := { smooth := T.family.smooth, chart := fun t ht => jointChart_neg (T.family.chart t ht) }
    coprime := T.coprime
    action := T.action
    orbit := T.orbit }

/-! ### Thinning the collar -/

theorem IsCollar.thin (C : IsCollar δ ε Y) {η : ℝ} (h0 : 0 < η) (hle : η ≤ ε) :
    IsCollar δ η Y where
  pos := h0
  le := hle.trans C.le
  n2_pos m hm := C.n2_pos m (slab_mono hle hm)
  inj t ht t' ht' θ θ' e := C.inj t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    t' ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ θ θ' e

theorem n2_initial (h : IsCircularVacuumSolution δ Y) (u : ℝ × ℝ) : n2 Y (0, u) = 1 := by
  simp only [n2, P_initial h]
  rw [neg_sq, sin_sq_add_cos_sq]

/-- Off the join, `|∂_θY|²` differs at `θ = 0` and `θ = π`. -/
theorem exists_nonconstant (h : IsCircularVacuumSolution δ Y) :
    ∃ η > 0, ∀ t ∈ Set.Ioo (-η) η, t ≠ 0 →
      (n2 Y (t, ((0 : ℝ), (0 : ℝ))))⁻¹ ≠ (n2 Y (t, (π, (0 : ℝ))))⁻¹ := by
  have h1 := join_time_deriv h ((0 : ℝ), (0 : ℝ))
  have h2 := join_time_deriv h (π, (0 : ℝ))
  have hd := h1.sub h2
  have hne : (-2 / (2 + cos ((0 : ℝ), (0 : ℝ)).1) - -2 / (2 + cos (π, (0 : ℝ)).1) : ℝ) ≠ 0 := by
    norm_num [cos_zero, cos_pi]
  have hev := hd.eventually_ne (c := 0) hne
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨η, hη, hball⟩ := hev
  refine ⟨η, hη, fun t ht t0 => ?_⟩
  have hdist : dist t 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨ht.1, ht.2⟩
  have := hball hdist t0
  exact sub_ne_zero.1 this

theorem norm_sq_H {m : Q} (hn : 0 < n2 Y m) : ‖H Y m‖ ^ 2 = (n2 Y m)⁻¹ := by
  rw [H, norm_sq_frame]
  have := hn.ne'
  simp only [n2] at this ⊢
  field_simp; ring

/-! ### Leaves -/

/-- A leaf of constant strength carries no primitive representation. -/
theorem no_rep_of_unit {S : Set E3} {B : E3 → E3} {s : E3 → ℝ} {X' : ℝ × ℝ → E3} {M N : ℤ}
    {b : ℝ → ℝ} (hX : IsPrimitiveRepresentation S B s X' M N b)
    (hS : ∀ x ∈ S, strengthSq B x = 1) : False := by
  obtain ⟨hc, -, ⟨u0, v0, hne⟩, hnorm⟩ := hX.2
  have hk := RegularAction.pair_ne_zero hc
  have hall : ∀ w : ℝ, b w = 1 := by
    intro w
    have hrange : ∃ u : ℝ × ℝ, (M : ℝ) * u.1 - (N : ℝ) * u.2 = w := by
      by_cases hM : (M : ℝ) = 0
      · have hN : (N : ℝ) ≠ 0 := by
          intro hN; apply hk; simp [hN, hM]
        exact ⟨(0, -w / N), by simp only [hM, zero_mul, zero_sub]; field_simp⟩
      · exact ⟨(w / M, 0), by simp only [mul_zero, sub_zero]; field_simp⟩
    obtain ⟨u, hu⟩ := hrange
    rw [← hu, ← hnorm u]
    have hmem : X' u ∈ S := hX.1.range_eq ▸ Set.mem_range_self u
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (hS _ hmem)
  exact hne (by rw [hall, hall])

/-- The primitive representation `X t` with `(M, N) = (1, 0)` off the join. -/
theorem rep (h : IsCircularVacuumSolution δ Y) (C : IsCollar δ ε Y)
    (hnc : ∀ t ∈ Set.Ioo (-ε) ε, t ≠ 0 →
      (n2 Y (t, ((0 : ℝ), (0 : ℝ))))⁻¹ ≠ (n2 Y (t, (π, (0 : ℝ))))⁻¹)
    {t : ℝ} (ht : t ∈ Set.Ioo (-ε) ε) (t0 : t ≠ 0) :
    IsPrimitiveRepresentation (leaf (V Y ε) (lab Y ε) t) (-field Y ε) (lab Y ε) (X Y t) 1 0
      (fun θ => ‖H Y (t, (θ, 0))‖) := by
  have htδ : t ∈ Set.Ioo (-δ) δ := ⟨by linarith [ht.1, C.le], by linarith [ht.2, C.le]⟩
  refine ⟨jointChart_neg (jointChart h C ht), by simp, ?_, ?_, ?_⟩
  · intro θ
    simp only
    rw [H_congr h (mem_slab.2 htδ) (m' := (t, (θ, 0)))]
    exact ⟨rfl, ⟨1, by ring⟩, ⟨0, by ring⟩⟩
  · refine ⟨0, π, fun e => hnc t ht t0 ?_⟩
    have e2 := congrArg (· ^ 2) e
    simp only at e2
    rwa [norm_sq_H (C.n2_pos (t, ((0 : ℝ), (0 : ℝ))) (mem_slab.2 ht)),
      norm_sq_H (C.n2_pos (t, (π, (0 : ℝ))) (mem_slab.2 ht))] at e2
  · intro u
    have hu : ((t, u) : Q) ∈ slab ε := mem_slab.2 ht
    simp only [X, Int.cast_one, one_mul, Int.cast_zero, zero_mul, sub_zero, Pi.neg_apply,
      norm_neg]
    rw [field_G h C hu]
    exact norm_H_congr _ _ _ _

/-! ### The rotation as regular action -/

theorem field_rot (h : IsCircularVacuumSolution δ Y) (C : IsCollar δ ε Y) {x : E3}
    (hx : x ∈ V Y ε) (v : ℝ) :
    (-field Y ε) (rotatePoint 0 north v x) = rotateVector north v ((-field Y ε) x) := by
  obtain ⟨m, hm, rfl⟩ := hx
  have hm' : ((m.1, (m.2.1, m.2.2 + v)) : Q) ∈ slab ε := mem_slab.2 (mem_slab.1 hm)
  rw [rotateVector_eq_rotatePoint, rot_G, Pi.neg_apply, Pi.neg_apply, field_G h C hm',
    field_G h C hm, rot_eq_rotCLM, map_neg, ← rot_eq_rotCLM]
  simp only [H, rot_frame]
  rfl

theorem lab_rot (h : IsCircularVacuumSolution δ Y) (C : IsCollar δ ε Y) {x : E3}
    (hx : x ∈ V Y ε) (v : ℝ) : lab Y ε (rotatePoint 0 north v x) = lab Y ε x := by
  obtain ⟨m, hm, rfl⟩ := hx
  have hm' : ((m.1, (m.2.1, m.2.2 + v)) : Q) ∈ slab ε := mem_slab.2 (mem_slab.1 hm)
  rw [rot_G, lab_G h C hm', lab_G h C hm]

theorem gradient_lab_cross (h : IsCircularVacuumSolution δ Y) (C : IsCollar δ ε Y) {x : E3}
    (hx : x ∈ V Y ε) : gradient (lab Y ε) x = cross ((-field Y ε) x) (cross north x) := by
  obtain ⟨m, hm, rfl⟩ := hx
  have hn := C.n2_pos m hm
  rw [(gradient_lab_G h C hm).1, Pi.neg_apply, field_G h C hm, cross_neg_left_cv]
  simp only [E, H, G, cross_north_frame, cross_frame, neg_zero, rad]
  rw [frame_neg_cv]
  congr 1 <;> ring

theorem decomposition (h : IsCircularVacuumSolution δ Y) (C : IsCollar δ ε Y) {x : E3}
    (hx : x ∈ V Y ε) :
    strengthSq (-field Y ε) x • cross north x =
      (0 : ℝ) • (-field Y ε) x + (1 : ℝ) • cross (gradient (lab Y ε) x) ((-field Y ε) x) := by
  obtain ⟨m, hm, rfl⟩ := hx
  have hn := C.n2_pos m hm
  rw [strengthSq_neg, strengthSq, field_G h C hm, norm_sq_H hn, (gradient_lab_G h C hm).1,
    Pi.neg_apply, field_G h C hm, zero_smul, zero_add, one_smul]
  have hn' := hn.ne'
  simp only [n2] at hn'
  simp only [E, H, G, cross_north_frame, neg_zero, frame_neg_cv, cross_frame, frame_smul, rad,
    n2]
  congr 1 <;> field_simp <;> ring

theorem rotationField_eq : rotationField 0 north = cross north := by
  funext x; simp [rotationField]

theorem regularAction (h : IsCircularVacuumSolution δ Y) (C : IsCollar δ ε Y)
    (hnc : ∀ t ∈ Set.Ioo (-ε) ε, t ≠ 0 →
      (n2 Y (t, ((0 : ℝ), (0 : ℝ))))⁻¹ ≠ (n2 Y (t, (π, (0 : ℝ))))⁻¹) :
    IsRegularAngularAction (V Y ε) (-field Y ε) (lab Y ε) (Set.Ioo (-ε) ε)
      (rotatePoint 0 north) (cross north) (lab Y ε) (fun _ => 0) (fun _ => 1) := by
  have hband := band_neg h C
  have hF := frameHyp_of_band hband
  have hBd : ∀ x ∈ V Y ε, DifferentiableAt ℝ (-field Y ε) x := fun x hx =>
    (hF.contDiffAt_field hx).differentiableAt (by simp)
  have hsd : ∀ x ∈ V Y ε, DifferentiableAt ℝ (lab Y ε) x := fun x hx =>
    (hF.contDiffAt_label hx).differentiableAt (by simp)
  have hrep : ∀ t ∈ Set.Ioo (-ε) ε \ {0}, ∃ (X₀ : ℝ × ℝ → E3) (M₀ N₀ : ℤ) (b₀ : ℝ → ℝ) (ε₀ : ℝ),
      IsPrimitiveRepresentation (leaf (V Y ε) (lab Y ε) t) (-field Y ε) (lab Y ε) X₀ M₀ N₀ b₀ ∧
        (ε₀ = 1 ∨ ε₀ = -1) ∧ HasAngularOrbit (rotatePoint 0 north) (cross north) X₀ M₀ N₀ ε₀ :=
    fun t ht => ⟨X Y t, 1, 0, _, 1, rep h C hnc ht.1 ht.2, Or.inl rfl,
      (translation h C).orbit t ht.1⟩
  have horbit0 := orbit_of_rep (I := Set.Ioo (-ε) ε \ {0}) hF (fun t ht => hband.label.compact t ht.1) hrep
  have horbit : ∀ t ∈ Set.Ioo (-ε) ε, ∀ (X' : ℝ × ℝ → E3) (M N : ℤ) (b : ℝ → ℝ),
      IsPrimitiveRepresentation (leaf (V Y ε) (lab Y ε) t) (-field Y ε) (lab Y ε) X' M N b →
        ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ HasAngularOrbit (rotatePoint 0 north) (cross north) X' M N e := by
    intro t ht X' M N b hX'
    by_cases t0 : t = 0
    · subst t0
      exact (no_rep_of_unit hX' fun x hx => by
        rw [strengthSq_neg]; exact strength_join h C hx).elim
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
    pairing := fun x hx => by
      have hp := pairing h C hx
      rw [angularPairing] at hp ⊢
      rw [Pi.neg_apply, inner_neg_left, hp, neg_zero]
    speed := fun x _ => (one_smul ℝ _).symm
    decomposition := fun x hx => decomposition h C hx }

end

/-- **The zero-pairing circular vacuum witness.** -/
public theorem _root_.QS.IsoJoin.circularVacuum_zero_of_solution {δ : ℝ}
    {Y : ℝ × ℝ → ℝ × ℝ} (h : IsCircularVacuumSolution δ Y) :
    ∃ (d : IsoJoin) (X : ℝ → ℝ × ℝ → E3),
      d.Vacuum 0 ∧ IsFamilyTranslation d.V d.B d.s d.I X 1 0 d.Φ d.K ∧
      ∃ r : E3 → ℝ, (∀ x ∈ d.S, fderiv ℝ (strengthSq d.B) x = r x • fderiv ℝ d.s x) ∧
        ∃ x ∈ d.S, ∃ y ∈ d.S, r x ≠ r y := by
  obtain ⟨ε₀, C₀⟩ := exists_collar h
  obtain ⟨η, hη, hnc₀⟩ := exists_nonconstant h
  set ε := min ε₀ η with hε
  have C : IsCollar δ ε Y := C₀.thin (lt_min C₀.pos hη) (min_le_left _ _)
  have hnc : ∀ t ∈ Set.Ioo (-ε) ε, t ≠ 0 →
      (n2 Y (t, ((0 : ℝ), (0 : ℝ))))⁻¹ ≠ (n2 Y (t, (π, (0 : ℝ))))⁻¹ := fun t ht t0 =>
    hnc₀ t ⟨by linarith [ht.1, min_le_right ε₀ η], by linarith [ht.2, min_le_right ε₀ η]⟩ t0
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.2 C.pos, C.pos⟩
  have hK := rotationField_eq
  let d : IsoJoin :=
    { V := V Y ε, B := -field Y ε, p := fun _ => 0, s := lab Y ε, I := Set.Ioo (-ε) ε,
      Φ := rotatePoint 0 north, K := rotationField 0 north, Ψ := lab Y ε, A := fun _ => 0,
      a := fun _ => 1, o := 0, e := north, t₀ := 0 }
  have hS : d.S = leaf (V Y ε) (lab Y ε) 0 := rfl
  have unit : ∀ x ∈ d.S, strengthSq d.B x = 1 := fun x hx => by
    show strengthSq (-field Y ε) x = 1
    rw [strengthSq_neg]; exact strength_join h C hx
  refine ⟨d, X Y, ⟨⟨⟨band_neg h C, ?_, norm_north, h0, ?_⟩, ⟨?_, ?_, ?_⟩⟩, rfl, rfl, rfl, rfl,
    rfl, rfl, unit⟩, ?_, rJoin Y ε, ?_, ?_⟩
  · show IsRegularAngularAction (V Y ε) (-field Y ε) (lab Y ε) (Set.Ioo (-ε) ε)
      (rotatePoint 0 north) (rotationField 0 north) (lab Y ε) (fun _ => 0) (fun _ => 1)
    rw [hK]; exact regularAction h C hnc
  · intro x _ m
    show iteratedFDeriv ℝ m (rotationField 0 north - rotationField 0 north) x = 0
    rw [sub_self]
    simp
  · intro t ht t0
    exact ⟨X Y t, 1, 0, _, rep h C hnc ht t0⟩
  · exact ⟨X Y 0, jointChart_neg (jointChart h C h0)⟩
  · intro x hx y hy
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (unit x hx)).trans
      ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (unit y hy)).symm
  · show IsFamilyTranslation (V Y ε) (-field Y ε) (lab Y ε) (Set.Ioo (-ε) ε) (X Y) 1 0
      (rotatePoint 0 north) (rotationField 0 north)
    rw [hK]; exact translation_neg h C
  · intro x hx
    show fderiv ℝ (strengthSq (-field Y ε)) x = rJoin Y ε x • fderiv ℝ (lab Y ε) x
    rw [strengthSq_neg]
    rw [hS, leaf_eq h C h0] at hx
    obtain ⟨u, rfl⟩ := hx
    have hu : ((0, u) : Q) ∈ slab ε := mem_slab.2 h0
    rw [rJoin_G h C hu]
    exact strength_deriv_join h C u
  · have m0 : ((0, (0, 0)) : Q) ∈ slab ε := mem_slab.2 h0
    have m1 : ((0, (π, 0)) : Q) ∈ slab ε := mem_slab.2 h0
    refine ⟨G Y (0, (0, 0)), by rw [hS, leaf_eq h C h0]; exact ⟨_, rfl⟩,
      G Y (0, (π, 0)), by rw [hS, leaf_eq h C h0]; exact ⟨_, rfl⟩, ?_⟩
    rw [rJoin_G h C m0, rJoin_G h C m1, cos_zero, cos_pi]
    norm_num

/-- **Circular vacuum with zero pairing**, from the Cauchy–Kovalevskaya solution. -/
public theorem _root_.QS.IsoJoin.circularVacuum_zero :
    ∃ (d : IsoJoin) (X : ℝ → ℝ × ℝ → E3),
      d.Vacuum 0 ∧ IsFamilyTranslation d.V d.B d.s d.I X 1 0 d.Φ d.K ∧
      ∃ r : E3 → ℝ, (∀ x ∈ d.S, fderiv ℝ (strengthSq d.B) x = r x • fderiv ℝ d.s x) ∧
        ∃ x ∈ d.S, ∃ y ∈ d.S, r x ≠ r y := by
  obtain ⟨δ, Y, h⟩ := exists_circularVacuumSolution
  exact IsoJoin.circularVacuum_zero_of_solution h

end QS.CircularVacuum
