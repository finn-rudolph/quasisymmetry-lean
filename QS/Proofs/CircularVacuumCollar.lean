module

public import QS.Defs.CircularVacuum
public import QS.Defs.FamilyTranslation
public import QS.Proofs.CircularVacuumField
public import QS.Proofs.CircularVacuumJoin
import QS.Proofs.JointBoozerFamily
import QS.Proofs.FillingExampleAngles
import QS.Proofs.FillingExampleCalculus
import QS.Proofs.RotationExampleOrbit
import QS.Proofs.RotationExampleAction
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! The circular vacuum collar from a solution `IsCircularVacuumSolution`.
The band, label and field are in `QS.Proofs.CircularVacuumField`; here the joint charts
`X t (θ, φ) = G (t, θ, φ)` with Boozer rows `(1, 0)` and `(0, -1)`, quasisymmetry with
`(M, N) = (1, 0)`, the rotation about the vertical axis as translation, unit strength on
the join and the first label derivative `r = -2/ρ` there (`QS.Proofs.CircularVacuumJoin`).
The conclusion is the statement of the private `circularVacuumCollar` of
`QS.Proofs.FiniteOrderFrontier_witness`. -/

@[expose] public section

namespace QS.CircularVacuum

open Real FillingExample RotationExample Filter Topology
open scoped ContDiff

noncomputable section

variable {Y : ℝ × ℝ → ℝ × ℝ} {δ ε : ℝ}

/-- The joint charts. -/
def X (Y : ℝ × ℝ → ℝ × ℝ) (t : ℝ) (u : ℝ × ℝ) : E3 := G Y (t, u)

theorem uncurry_X : Function.uncurry (X Y) = G Y := funext fun _ => rfl

theorem fderiv_X (h : IsCircularVacuumSolution δ Y) (C : IsCollar δ ε Y) {t : ℝ}
    (ht : t ∈ Set.Ioo (-ε) ε) (u v : ℝ × ℝ) :
    fderiv ℝ (X Y t) u v = dG Y (t, u) (0, v) := by
  have hm : ((t, u) : Q) ∈ slab ε := mem_slab.2 ht
  have hd : DifferentiableAt ℝ (Function.uncurry (X Y)) (t, u) := by
    rw [uncurry_X]; exact (contDiffAt_G h (slab_mono C.le hm)).differentiableAt (by simp)
  rw [JointBoozer.fderiv_slice hd, uncurry_X, fderiv_G_eq h (slab_mono C.le hm)]

/-- The second Boozer row of the azimuth: `c_φ = -1`. -/
theorem row_phi (φ ρ p1 p2 : ℝ) (hr : ρ ≠ 0) (hn : 0 < p1 ^ 2 + p2 ^ 2) :
    inner ℝ (frame φ (ρ * p2 / (p1 ^ 2 + p2 ^ 2)) 0 (-(ρ * p1) / (p1 ^ 2 + p2 ^ 2)))
        (cross (frame φ (p1 / (p1 ^ 2 + p2 ^ 2)) 0 (p2 / (p1 ^ 2 + p2 ^ 2))) (frame φ 0 ρ 0)) /
      ‖frame φ (ρ * p2 / (p1 ^ 2 + p2 ^ 2)) 0 (-(ρ * p1) / (p1 ^ 2 + p2 ^ 2))‖ ^ 2 = -1 := by
  have hn0 := hn.ne'
  have hD : (ρ * p2 / (p1 ^ 2 + p2 ^ 2)) ^ 2 + 0 ^ 2 + (-(ρ * p1) / (p1 ^ 2 + p2 ^ 2)) ^ 2 =
      ρ ^ 2 / (p1 ^ 2 + p2 ^ 2) := by
    field_simp; ring
  rw [cross_frame, inner_frame, norm_sq_frame, hD]
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hr
  field_simp
  ring

theorem jointChart (h : IsCircularVacuumSolution δ Y) (C : IsCollar δ ε Y) {t : ℝ}
    (ht : t ∈ Set.Ioo (-ε) ε) :
    IsJointChart (leaf (V Y ε) (lab Y ε) t) (field Y ε) (lab Y ε) (X Y t) where
  contDiff := (continuous_slice h C ht).of_le (by simp)
  range_eq := (leaf_eq h C ht).symm
  fibers u v := by
    have hu : ((t, u) : Q) ∈ slab ε := mem_slab.2 ht
    have hv : ((t, v) : Q) ∈ slab ε := mem_slab.2 ht
    constructor
    · intro e
      exact (G_inj h C hu hv e).2
    · intro c
      exact G_congr h (slab_mono C.le hu) ⟨rfl, c⟩
  immersion u := by
    have hu : ((t, u) : Q) ∈ slab ε := mem_slab.2 ht
    intro v w e
    rw [fderiv_X h C ht, fderiv_X h C ht, ← fderiv_G_eq h (slab_mono C.le hu),
      ← fderiv_G_eq h (slab_mono C.le hu)] at e
    have := dG_injective h (slab_mono C.le hu) (C.n2_pos _ hu) e
    exact (Prod.ext_iff.1 this).2
  coefficients := by
    refine ⟨1, 0, 0, -1, fun u => ?_, fun u => ?_⟩
    all_goals
      have hu : ((t, u) : Q) ∈ slab ε := mem_slab.2 ht
      have hn := C.n2_pos _ hu
      have hr := (rad_pos h (slab_mono C.le hu)).ne'
      simp only [X]
      rw [fderiv_X h C ht, field_G h C hu, (gradient_lab_G h C hu).1]
    · refine ⟨inner_H_dG h (slab_mono C.le hu) hn _, ?_⟩
      simp only [H, dG, E, cross_frame, inner_frame]
      simp only [n2] at hn
      field_simp
      ring
    · refine ⟨inner_H_dG h (slab_mono C.le hu) hn _, ?_⟩
      have hw : dG Y (t, u) (0, (0, 1)) = frame u.2 0 (rad Y (t, u)) 0 := by simp [dG]
      rw [hw]
      exact row_phi _ _ _ _ hr hn

theorem norm_H_congr (θ φ φ' t : ℝ) : ‖H Y (t, (θ, φ))‖ = ‖H Y (t, (θ, φ'))‖ := by
  have e : ‖H Y (t, (θ, φ))‖ ^ 2 = ‖H Y (t, (θ, φ'))‖ ^ 2 := by
    simp only [H, norm_sq_frame]; rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e

theorem contDiff_P_slice (h : IsCircularVacuumSolution δ Y) {t : ℝ} (ht : t ∈ Set.Ioo (-δ) δ) :
    ContDiff ℝ ∞ fun θ : ℝ => P Y (t, (θ, 0)) := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ Y) (Set.Ioo (-δ) δ ×ˢ Set.univ) :=
    h.smooth.fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ) (by simp)
  have hc : ContDiff ℝ ∞ fun θ : ℝ => fderiv ℝ Y (t, θ) := by
    rw [contDiff_iff_contDiffAt]
    intro θ
    exact (hD.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)).comp θ
      ((contDiff_const.prodMk contDiff_id).contDiffAt)
  exact hc.clm_apply contDiff_const

theorem quasisymmetric (h : IsCircularVacuumSolution δ Y) (C : IsCollar δ ε Y) {t : ℝ}
    (ht : t ∈ Set.Ioo (-ε) ε) :
    IsQuasisymmetricOn (leaf (V Y ε) (lab Y ε) t) (field Y ε) (lab Y ε) := by
  have htδ : t ∈ Set.Ioo (-δ) δ := ⟨by linarith [ht.1, C.le], by linarith [ht.2, C.le]⟩
  refine ⟨X Y t, 1, 0, fun θ => ‖H Y (t, (θ, 0))‖, jointChart h C ht, by simp, ?_, ?_, ?_⟩
  · have hP := contDiff_P_slice h htδ
    have hn : ∀ θ : ℝ, 0 < n2 Y (t, (θ, 0)) := fun θ => C.n2_pos _ (mem_slab.2 ht)
    have hH : ContDiff ℝ ∞ fun θ : ℝ => H Y (t, (θ, 0)) := by
      have h1 : ContDiff ℝ ∞ fun θ : ℝ => (P Y (t, (θ, 0))).1 := contDiff_fst.comp hP
      have h2 : ContDiff ℝ ∞ fun θ : ℝ => (P Y (t, (θ, 0))).2 := contDiff_snd.comp hP
      have hn2 : ContDiff ℝ ∞ fun θ : ℝ => n2 Y (t, (θ, 0)) := (h1.pow 2).add (h2.pow 2)
      have ha := h1.div hn2 fun θ => (hn θ).ne'
      have hc := h2.div hn2 fun θ => (hn θ).ne'
      exact contDiff_frame0.comp (contDiff_const.prodMk (ha.prodMk hc))
    refine hH.norm ℝ fun θ => ?_
    rw [H]
    apply frame_ne_zero
    have hn' := hn θ
    simp only [n2] at hn' ⊢
    have : ((P Y (t, (θ, 0))).1 / ((P Y (t, (θ, 0))).1 ^ 2 + (P Y (t, (θ, 0))).2 ^ 2)) ^ 2 +
        0 ^ 2 + ((P Y (t, (θ, 0))).2 /
          ((P Y (t, (θ, 0))).1 ^ 2 + (P Y (t, (θ, 0))).2 ^ 2)) ^ 2 =
        ((P Y (t, (θ, 0))).1 ^ 2 + (P Y (t, (θ, 0))).2 ^ 2)⁻¹ := by
      field_simp; ring
    rw [this]; exact inv_ne_zero hn'.ne'
  · intro θ
    simp only
    rw [H_congr h (mem_slab.2 htδ) (m' := (t, (θ, 0)))]
    exact ⟨rfl, ⟨1, by ring⟩, ⟨0, by ring⟩⟩
  · intro u
    have hu : ((t, u) : Q) ∈ slab ε := mem_slab.2 ht
    simp only [X, Int.cast_one, one_mul, Int.cast_zero, zero_mul, sub_zero]
    rw [field_G h C hu]
    exact norm_H_congr _ _ _ _

theorem rot_G (v : ℝ) (m : Q) : rotatePoint 0 north v (G Y m) = G Y (m.1, (m.2.1, m.2.2 + v)) := by
  simp only [G, rot_frame]

theorem rot_mem_V {v : ℝ} {x : E3} (hx : x ∈ V Y ε) : rotatePoint 0 north v x ∈ V Y ε := by
  obtain ⟨m, hm, rfl⟩ := hx
  rw [rot_G]
  exact ⟨(m.1, (m.2.1, m.2.2 + v)), mem_slab.2 (mem_slab.1 hm), rfl⟩

theorem q_ne_zero (h : IsCircularVacuumSolution δ Y) (C : IsCollar δ ε Y) {x : E3}
    (hx : x ∈ V Y ε) : FillingExample.q x ≠ 0 := by
  obtain ⟨m, hm, rfl⟩ := hx
  simp only [G, q_frame]
  have := rad_pos h (slab_mono C.le hm)
  simp only [rad] at this
  positivity

theorem translation (h : IsCircularVacuumSolution δ Y) (C : IsCollar δ ε Y) :
    IsFamilyTranslation (V Y ε) (field Y ε) (lab Y ε) (Set.Ioo (-ε) ε) (X Y) 1 0
      (rotatePoint 0 north) (cross north) where
  family :=
    { smooth := by
        rw [uncurry_X]
        exact (contDiffOn_G h).mono (slab_mono C.le)
      chart := fun t ht => jointChart h C ht }
  coprime := by simp
  action := isFreeCircleAction_rot (fun _ _ hx => rot_mem_V hx) fun _ hx => q_ne_zero h C hx
  orbit t ht u := by
    simp only [Int.cast_zero, Int.cast_one, one_smul]
    refine ⟨?_, fun v => ?_⟩
    · rw [fderiv_X h C ht]
      simp only [X, G, dG, cross_north_frame]
      congr 1 <;> simp [rad]
    · simp only [X]
      rw [rot_G]
      congr 2
      ext <;> simp

theorem norm_north : ‖north‖ = 1 := by
  have : ‖north‖ ^ 2 = 1 := by rw [norm_sq_eq3]; simp [north]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

theorem matchesRot (D : Set ℝ) :
    MatchesRotationOn (V Y ε) (lab Y ε) D (cross north) 0 north := fun _ _ x _ => by
  simp [rotationField]

theorem pairing (h : IsCircularVacuumSolution δ Y) (C : IsCollar δ ε Y) {x : E3}
    (hx : x ∈ V Y ε) : angularPairing (field Y ε) (cross north) x = 0 := by
  obtain ⟨m, hm, rfl⟩ := hx
  rw [angularPairing, field_G h C hm, H, G, cross_north_frame, inner_frame]
  ring

theorem strength_join (h : IsCircularVacuumSolution δ Y) (C : IsCollar δ ε Y) {x : E3}
    (hx : x ∈ leaf (V Y ε) (lab Y ε) 0) : strengthSq (field Y ε) x = 1 := by
  rw [leaf_eq h C ⟨neg_lt_zero.2 C.pos, C.pos⟩] at hx
  obtain ⟨u, rfl⟩ := hx
  have hu : ((0, u) : Q) ∈ slab ε := mem_slab.2 ⟨neg_lt_zero.2 C.pos, C.pos⟩
  rw [strengthSq, field_G h C hu, H, norm_sq_frame, P_initial h]
  simp only [n2, P_initial h]
  rw [neg_sq, sin_sq_add_cos_sq]
  linear_combination sin_sq_add_cos_sq u.1

/-- The first label derivative on the join. -/
def rJoin (Y : ℝ × ℝ → ℝ × ℝ) (ε : ℝ) (x : E3) : ℝ := -2 / (2 + cos (preim Y ε x).2.1)

theorem rJoin_G (h : IsCircularVacuumSolution δ Y) (C : IsCollar δ ε Y) {m : Q}
    (hm : m ∈ slab ε) : rJoin Y ε (G Y m) = -2 / (2 + cos m.2.1) := by
  rw [rJoin, cos_eq_of_sameAngle (preim_G h C hm).2.1]

end

/-- **The circular vacuum collar from the analytic solution.** -/
public theorem _root_.QS.circularVacuumCollar_of_solution {δ : ℝ} {Y : ℝ × ℝ → ℝ × ℝ}
    (h : IsCircularVacuumSolution δ Y) :
    ∃ (V : Set E3) (B : E3 → E3) (s : E3 → ℝ) (I : Set ℝ)
      (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3),
      FrontierSetting V B (fun _ => 0) s I X M N Φ Z o e 0 ∧
      MatchesRotationOn V s (I ∩ Set.Iio 0) Z o e ∧
      (∀ x ∈ V, angularPairing B Z x = 0) ∧ (∀ x ∈ leaf V s 0, strengthSq B x = 1) ∧
      ∃ r : E3 → ℝ, (∀ x ∈ leaf V s 0, fderiv ℝ (strengthSq B) x = r x • fderiv ℝ s x) ∧
        ∃ x ∈ leaf V s 0, ∃ y ∈ leaf V s 0, r x ≠ r y := by
  obtain ⟨ε, C⟩ := exists_collar h
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.2 C.pos, C.pos⟩
  refine ⟨V Y ε, field Y ε, lab Y ε, Set.Ioo (-ε) ε, X Y, 1, 0, rotatePoint 0 north,
    cross north, 0, north, ⟨⟨equilibrium h C, regularLabel h C⟩, fun t ht => quasisymmetric h C ht,
      translation h C, norm_north, h0, Or.inl (matchesRot _)⟩, matchesRot _,
    fun x hx => pairing h C hx, fun x hx => strength_join h C hx, rJoin Y ε, ?_, ?_⟩
  · intro x hx
    rw [leaf_eq h C h0] at hx
    obtain ⟨u, rfl⟩ := hx
    have hu : ((0, u) : Q) ∈ slab ε := mem_slab.2 h0
    rw [rJoin_G h C hu]
    exact strength_deriv_join h C u
  · have m0 : ((0, (0, 0)) : Q) ∈ slab ε := mem_slab.2 h0
    have m1 : ((0, (π, 0)) : Q) ∈ slab ε := mem_slab.2 h0
    refine ⟨G Y (0, (0, 0)), by rw [leaf_eq h C h0]; exact ⟨_, rfl⟩,
      G Y (0, (π, 0)), by rw [leaf_eq h C h0]; exact ⟨_, rfl⟩, ?_⟩
    rw [rJoin_G h C m0, rJoin_G h C m1, cos_zero, cos_pi]
    norm_num

end QS.CircularVacuum

end
