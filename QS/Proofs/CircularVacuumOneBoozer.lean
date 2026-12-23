module

public import QS.Proofs.CircularVacuumOneField
public import QS.Defs.AngularAction
public import QS.Defs.RegularBand
public import QS.Defs.Rotation
import QS.Proofs.CircularVacuumOneReparam
import QS.Proofs.RotationExampleOrbit
import QS.Proofs.RotationExampleAction
import QS.Proofs.FillingExampleAngles
import QS.Lib.Vector3
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The Boozer charts of the pairing-one collar.

In the flux chart `(θ, φ) ↦ G (t, θ, φ)` the two forms of `IsJointChart` are
`b = -a(θ)⁻¹ dθ + dφ` and `c = κ dθ + dφ` with `κ = a |∂_θY|²/ρ²` (`boozer_b`, `boozer_c`).
With `σ` the inverse of the normalized primitive of the weight `w = a⁻¹ + κ` on the leaf
(`σ' w(σ) = λ`), the chart `(ϑ, ζ) ↦ G (t, σ ϑ, ζ + pot (σ ϑ) - c₀ ϑ)`, `c₀ = pot (2π)/(2π)`,
has `b = -c₀ dϑ + dζ` and `c = (λ - c₀) dϑ + dζ`. The reparametrization `σ`, smooth in the
label, is `exists_reparam` (`CircularVacuumOneReparam`). -/

@[expose] public section

namespace QS.CircularVacuumOne

open Real FillingExample RotationExample Filter Topology
open scoped ContDiff

noncomputable section

variable {Y : ℝ × ℝ → ℝ × ℝ} {δ ε : ℝ}

/-! ### The weight and the potential -/

/-- The Boozer weight `a⁻¹ + a |∂_θY|²/ρ²`. -/
def wgt (Y : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  (pairingOneCoef p.2)⁻¹ + pairingOneCoef p.2 * n2 Y (p.1, (p.2, 0)) / rad Y (p.1, (p.2, 0)) ^ 2

theorem wgt_pos (p : ℝ × ℝ) : 0 < wgt Y p := by
  have ha := coef_pos p.2
  have h1 : 0 ≤ pairingOneCoef p.2 * n2 Y (p.1, (p.2, 0)) / rad Y (p.1, (p.2, 0)) ^ 2 :=
    div_nonneg (mul_nonneg ha.le (by simp only [n2]; positivity)) (sq_nonneg _)
  have h2 := inv_pos.2 ha
  simp only [wgt]; linarith

theorem wgt_smooth (h : IsPairingOneSolution δ Y) :
    ContDiffOn ℝ ∞ (wgt Y) (Set.Ioo (-δ) δ ×ˢ Set.univ) := by
  have hs : IsOpen (Set.Ioo (-δ) δ ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hD : ContDiffOn ℝ ∞ (fun p => fderiv ℝ Y p) (Set.Ioo (-δ) δ ×ˢ Set.univ) :=
    h.smooth.fderiv_of_isOpen hs le_rfl
  have hP : ContDiffOn ℝ ∞ (fun p => fderiv ℝ Y p (0, 1)) (Set.Ioo (-δ) δ ×ˢ Set.univ) :=
    hD.clm_apply contDiffOn_const
  have hP1 := contDiff_fst.comp_contDiffOn hP
  have hP2 := contDiff_snd.comp_contDiffOn hP
  have hR : ContDiffOn ℝ ∞ (fun p => (Y p).1) (Set.Ioo (-δ) δ ×ˢ Set.univ) :=
    contDiff_fst.comp_contDiffOn h.smooth
  have ha : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => pairingOneCoef p.2) (Set.Ioo (-δ) δ ×ˢ Set.univ) :=
    (contDiff_coef.comp contDiff_snd).contDiffOn
  have e : wgt Y = fun p => (pairingOneCoef p.2)⁻¹ + pairingOneCoef p.2 *
      ((fderiv ℝ Y p (0, 1)).1 ^ 2 + (fderiv ℝ Y p (0, 1)).2 ^ 2) / (Y p).1 ^ 2 := by
    funext p; rfl
  rw [e]
  exact (ha.inv fun p _ => (coef_pos _).ne').add ((ha.mul ((hP1.pow 2).add (hP2.pow 2))).div
    (hR.pow 2) fun p hp => (pow_pos (h.radius_pos p.1 hp.1 p.2) 2).ne')

theorem wgt_periodic (h : IsPairingOneSolution δ Y) {t : ℝ} (ht : t ∈ Set.Ioo (-δ) δ) (θ : ℝ) :
    wgt Y (t, θ + 2 * π) = wgt Y (t, θ) := by
  simp only [wgt, n2, P, rad]
  rw [periodic_coef, h.periodic t ht θ, fderivY_sameAngle h ht ⟨1, by ring⟩]

/-- The mean of `1/a`. -/
def c₀ : ℝ := pot (2 * π) / (2 * π)

theorem pot_add_two_pi (θ : ℝ) : pot (θ + 2 * π) = pot θ + pot (2 * π) := by
  have hper : Function.Periodic (fun x => (pairingOneCoef x)⁻¹) (2 * π) := fun x => by
    show (pairingOneCoef (x + 2 * π))⁻¹ = (pairingOneCoef x)⁻¹
    rw [periodic_coef]
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x => (pairingOneCoef x)⁻¹) MeasureTheory.volume a b :=
    fun a b => continuous_inv_coef.intervalIntegrable a b
  show ∫ x in (0 : ℝ)..θ + 2 * π, (pairingOneCoef x)⁻¹ =
    (∫ x in (0 : ℝ)..θ, (pairingOneCoef x)⁻¹) + ∫ x in (0 : ℝ)..2 * π, (pairingOneCoef x)⁻¹
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 θ) (hi θ (θ + 2 * π)),
    hper.intervalIntegral_add_eq θ 0, zero_add]

/-- `pot θ - c₀ θ` is periodic. -/
theorem npot_periodic : Function.Periodic (fun θ => pot θ - c₀ * θ) (2 * π) := by
  intro θ
  show pot (θ + 2 * π) - c₀ * (θ + 2 * π) = pot θ - c₀ * θ
  rw [pot_add_two_pi]
  have : c₀ * (2 * π) = pot (2 * π) := by
    simp only [c₀]; field_simp
  linarith [this]

/-! ### The forms in the flux chart -/

theorem boozer_b (h : IsPairingOneSolution δ Y) {m : Q} (hm : m ∈ slab δ) (hn : 0 < n2 Y m)
    (α β : ℝ) : inner ℝ (H1 Y m) (dG Y m (0, (α, β))) = -α / ca m + β := by
  rw [H1_eq, inner_add_left, inner_neg_left, inner_H_dG h hm hn, inner_A_dG h hm]
  ring

theorem boozer_c (h : IsPairingOneSolution δ Y) {m : Q} (hm : m ∈ slab δ) (hn : 0 < n2 Y m)
    (α β : ℝ) :
    inner ℝ (E Y m) (cross (H1 Y m) (dG Y m (0, (α, β)))) / ‖E Y m‖ ^ 2 =
      α * ca m * n2 Y m / rad Y m ^ 2 + β := by
  have hr := (rad_pos h hm).ne'
  have ha := (ca_pos m).ne'
  have hn' := hn.ne'
  have hnum : inner ℝ (E Y m) (cross (H1 Y m) (dG Y m (0, (α, β)))) =
      α / ca m + β * rad Y m ^ 2 / (ca m ^ 2 * n2 Y m) := by
    rw [E, H1, dG, cross_frame, inner_frame]
    simp only [n2] at hn' ⊢
    field_simp
    ring
  have hden : ‖E Y m‖ ^ 2 = rad Y m ^ 2 / (ca m ^ 2 * n2 Y m) := by
    rw [E, norm_sq_frame]
    simp only [n2] at hn' ⊢
    field_simp
    ring
  rw [hnum, hden]
  field_simp

/-! ### The chart on one leaf -/

/-- The Boozer chart of a leaf, from a reparametrization `σ` of the poloidal angle. -/
def chartB (Y : ℝ × ℝ → ℝ × ℝ) (t : ℝ) (σ : ℝ → ℝ) (u : ℝ × ℝ) : E3 :=
  G Y (t, (σ u.1, u.2 + (pot (σ u.1) - c₀ * u.1)))

section Leaf

variable {t : ℝ} {σ : ℝ → ℝ} {lam : ℝ}

theorem sigma_add_int_mul (hper : ∀ ϑ, σ (ϑ + 2 * π) = σ ϑ + 2 * π) (ϑ : ℝ) (k : ℤ) :
    σ (ϑ + (k : ℝ) * (2 * π)) = σ ϑ + (k : ℝ) * (2 * π) := by
  have hp : Function.Periodic (fun ϑ => σ ϑ - ϑ) (2 * π) := fun ϑ => by
    show σ (ϑ + 2 * π) - (ϑ + 2 * π) = σ ϑ - ϑ
    rw [hper]; ring
  have := hp.int_mul k ϑ
  linarith

theorem N_add_int_mul (hper : ∀ ϑ, σ (ϑ + 2 * π) = σ ϑ + 2 * π) (ϑ : ℝ) (k : ℤ) :
    pot (σ (ϑ + (k : ℝ) * (2 * π))) - c₀ * (ϑ + (k : ℝ) * (2 * π)) = pot (σ ϑ) - c₀ * ϑ := by
  rw [sigma_add_int_mul hper]
  have := npot_periodic.int_mul k (σ ϑ)
  linear_combination this

theorem chartB_fderiv (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) (ht : t ∈ Set.Ioo (-ε) ε)
    (hder : ∀ ϑ, HasDerivAt σ (lam / wgt Y (t, σ ϑ)) ϑ) (u v : ℝ × ℝ) :
    HasFDerivAt (chartB Y t σ) (fderiv ℝ (chartB Y t σ) u) u ∧
    fderiv ℝ (chartB Y t σ) u v =
      dG Y (t, (σ u.1, u.2 + (pot (σ u.1) - c₀ * u.1)))
        (0, (lam / wgt Y (t, σ u.1) * v.1,
          v.2 + ((pairingOneCoef (σ u.1))⁻¹ * (lam / wgt Y (t, σ u.1)) - c₀) * v.1)) := by
  set ι : ℝ × ℝ → Q := fun u => (t, (σ u.1, u.2 + (pot (σ u.1) - c₀ * u.1))) with hι
  have hN : HasDerivAt (fun ϑ => pot (σ ϑ) - c₀ * ϑ)
      ((pairingOneCoef (σ u.1))⁻¹ * (lam / wgt Y (t, σ u.1)) - c₀) u.1 := by
    have h1 := (hasDerivAt_pot (σ u.1)).comp u.1 (hder u.1)
    have h2 := ((hasDerivAt_id u.1).const_mul c₀)
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hσ1 : HasFDerivAt (fun u : ℝ × ℝ => σ u.1)
      ((lam / wgt Y (t, σ u.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
    (hder u.1).comp_hasFDerivAt u hasFDerivAt_fst
  have hN1 : HasFDerivAt (fun u : ℝ × ℝ => pot (σ u.1) - c₀ * u.1)
      (((pairingOneCoef (σ u.1))⁻¹ * (lam / wgt Y (t, σ u.1)) - c₀) •
        ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
    hN.comp_hasFDerivAt u hasFDerivAt_fst
  have hι' : HasFDerivAt ι ((0 : ℝ × ℝ →L[ℝ] ℝ).prod
      (((lam / wgt Y (t, σ u.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ + ((pairingOneCoef (σ u.1))⁻¹ * (lam / wgt Y (t, σ u.1)) - c₀) •
          ContinuousLinearMap.fst ℝ ℝ ℝ))) u :=
    (hasFDerivAt_const t u).prodMk (hσ1.prodMk (hasFDerivAt_snd.add hN1))
  have hm : ι u ∈ slab ε := mem_slab.2 ht
  have hGd : HasFDerivAt (G Y) (fderiv ℝ (G Y) (ι u)) (ι u) :=
    ((contDiffAt_G h (slab_mono C.le hm)).differentiableAt (by simp)).hasFDerivAt
  have hc := hGd.comp u hι'
  have he : chartB Y t σ = G Y ∘ ι := rfl
  refine ⟨by rw [he]; exact hc.differentiableAt.hasFDerivAt, ?_⟩
  rw [he, hc.fderiv]
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [fderiv_G_eq h (slab_mono C.le hm)]

theorem chartB_joint (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) (ht : t ∈ Set.Ioo (-ε) ε)
    (hσc : ContDiff ℝ ∞ σ) (hper : ∀ ϑ, σ (ϑ + 2 * π) = σ ϑ + 2 * π) (hmono : StrictMono σ)
    (hsurj : Function.Surjective σ) (hlam : 0 < lam)
    (hder : ∀ ϑ, HasDerivAt σ (lam / wgt Y (t, σ ϑ)) ϑ) :
    IsJointChart (leaf (V Y ε) (lab Y ε) t) (field Y ε) (lab Y ε) (chartB Y t σ) := by
  set ι : ℝ × ℝ → Q := fun u => (t, (σ u.1, u.2 + (pot (σ u.1) - c₀ * u.1))) with hι
  have hm : ∀ u, ι u ∈ slab ε := fun u => mem_slab.2 ht
  have he : chartB Y t σ = G Y ∘ ι := rfl
  have hιc : ContDiff ℝ ∞ ι :=
    contDiff_const.prodMk ((hσc.comp contDiff_fst).prodMk (contDiff_snd.add
      ((contDiff_pot.comp (hσc.comp contDiff_fst)).sub (contDiff_const.mul contDiff_fst))))
  have hwpos : ∀ ϑ, 0 < lam / wgt Y (t, σ ϑ) := fun ϑ => div_pos hlam (wgt_pos _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [he]
    exact ((contDiffOn_G h).comp_contDiff hιc fun u => slab_mono C.le (hm u)).of_le
      (by exact_mod_cast le_top)
  · rw [leaf_eq h C ht]
    ext x
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨⟨θ, φ⟩, rfl⟩
      obtain ⟨ϑ, hϑ⟩ := hsurj θ
      refine ⟨(ϑ, φ - (pot (σ ϑ) - c₀ * ϑ)), ?_⟩
      simp only [chartB, hϑ]
      congr 3
      ring
  · intro u v
    constructor
    · intro e
      have c := G_inj h C (hm u) (hm v) e
      obtain ⟨-, ⟨k, hk⟩, hφ⟩ := c
      simp only [hι] at hk hφ
      have h1 : σ u.1 = σ (v.1 + (k : ℝ) * (2 * π)) := by
        rw [sigma_add_int_mul hper]; linarith
      have h1' := hmono.injective h1
      have hN := N_add_int_mul hper v.1 k
      rw [← h1'] at hN
      refine ⟨⟨k, by linarith⟩, ?_⟩
      obtain ⟨k2, hk2⟩ := hφ
      exact ⟨k2, by linarith⟩
    · rintro ⟨⟨k, hk⟩, ⟨k2, hk2⟩⟩
      rw [he]
      apply G_congr h (slab_mono C.le (hm u))
      have hu : u.1 = v.1 + (k : ℝ) * (2 * π) := by linarith
      refine ⟨rfl, ⟨k, ?_⟩, ⟨k2, ?_⟩⟩
      · simp only [hι]; rw [hu, sigma_add_int_mul hper]; ring
      · simp only [hι]
        have hN := N_add_int_mul hper v.1 k
        rw [← hu] at hN
        linarith
  · intro u
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [(chartB_fderiv h C ht hder u v).2] at hv
    have hz := dG_injective h (slab_mono C.le (hm u)) (C.n2_pos _ (hm u))
    rw [← fderiv_G_eq h (slab_mono C.le (hm u))] at hv
    have hv' := hz (hv.trans (map_zero _).symm)
    have e1 := congrArg (fun q : Q => q.2.1) hv'
    have e2 := congrArg (fun q : Q => q.2.2) hv'
    simp only [Prod.snd_zero, Prod.fst_zero] at e1 e2
    have hv1 : v.1 = 0 := by
      rcases mul_eq_zero.1 e1 with e | e
      · exact absurd e (hwpos u.1).ne'
      · exact e
    have hv2 : v.2 = 0 := by rw [hv1, mul_zero, add_zero] at e2; exact e2
    exact Prod.ext hv1 hv2
  · refine ⟨-c₀, 1, lam - c₀, 1, fun u => ?_, fun u => ?_⟩
    · have hB : field Y ε (chartB Y t σ u) = H1 Y (ι u) := field_G h C (hm u)
      have hE : gradient (lab Y ε) (chartB Y t σ u) = E Y (ι u) := (gradient_lab_G h C (hm u)).1
      simp only
      rw [hB, hE, (chartB_fderiv h C ht hder u (1, 0)).2]
      have hmδ := slab_mono C.le (hm u)
      have hn := C.n2_pos _ (hm u)
      rw [boozer_b h hmδ hn, boozer_c h hmδ hn]
      have hw := (wgt_pos (Y := Y) (t, σ u.1)).ne'
      have ha := (coef_pos (σ u.1)).ne'
      refine ⟨?_, ?_⟩
      · simp only [ca, hι]; field_simp; ring
      · have hca : ca (ι u) = pairingOneCoef (σ u.1) := rfl
        have e : wgt Y (t, σ u.1) = (pairingOneCoef (σ u.1))⁻¹ + pairingOneCoef (σ u.1) *
            n2 Y (ι u) / rad Y (ι u) ^ 2 := rfl
        have hr := (rad_pos h (q := ι u) hmδ).ne'
        have hn' := hn.ne'
        rw [hca]
        rw [e] at hw ⊢
        generalize pairingOneCoef (σ u.1) = A at *
        generalize n2 Y (ι u) = N at *
        generalize rad Y (ι u) = R at *
        field_simp
        ring
    · have hB : field Y ε (chartB Y t σ u) = H1 Y (ι u) := field_G h C (hm u)
      have hE : gradient (lab Y ε) (chartB Y t σ u) = E Y (ι u) := (gradient_lab_G h C (hm u)).1
      simp only
      rw [hB, hE, (chartB_fderiv h C ht hder u (0, 1)).2]
      have hmδ := slab_mono C.le (hm u)
      have hn := C.n2_pos _ (hm u)
      simp only [mul_zero, mul_one, zero_add, add_zero]
      rw [boozer_b h hmδ hn, boozer_c h hmδ hn]
      constructor <;> ring

theorem chartB_orbit (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) (ht : t ∈ Set.Ioo (-ε) ε)
    (hder : ∀ ϑ, HasDerivAt σ (lam / wgt Y (t, σ ϑ)) ϑ) :
    HasAngularOrbit (rotatePoint 0 north) (cross north) (chartB Y t σ) 1 0 1 := by
  intro u
  simp only [Int.cast_zero, Int.cast_one, one_smul]
  refine ⟨?_, fun v => ?_⟩
  · rw [(chartB_fderiv h C ht hder u (0, 1)).2]
    simp only [chartB, G, dG, cross_north_frame, mul_zero, mul_one, zero_add, add_zero, zero_mul]
    congr 1 <;> simp [rad]
  · have hk : u + v • ((0 : ℝ), (1 : ℝ)) = (u.1, u.2 + v) := by ext <;> simp
    rw [hk]
    simp only [chartB, G, rot_frame]
    congr 1
    ring

end Leaf

/-! ### The family -/

/-- The reparametrization lemma (`Reparam.exists_inverse`): for a weight `w`, smooth and
positive on the strip `|t| < ε` and `2π`-periodic in the second variable, the leafwise inverse
of `θ ↦ 2π ∫₀^θ w(t, ·) / ∫₀^{2π} w(t, ·)` is smooth in `(t, ϑ)`, a lift of a circle
diffeomorphism, and `σ' w(σ) = λ(t) > 0`. -/
theorem exists_reparam {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w (Set.Ioo (-ε) ε ×ˢ Set.univ))
    (hpos : ∀ p, 0 < w p)
    (hper : ∀ t ∈ Set.Ioo (-ε) ε, ∀ θ, w (t, θ + 2 * π) = w (t, θ)) :
    ∃ S : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ S (Set.Ioo (-ε) ε ×ˢ Set.univ) ∧
      ∀ t ∈ Set.Ioo (-ε) ε, (∀ ϑ, S (t, ϑ + 2 * π) = S (t, ϑ) + 2 * π) ∧
        StrictMono (fun ϑ => S (t, ϑ)) ∧ Function.Surjective (fun ϑ => S (t, ϑ)) ∧
        ∃ lam > 0, ∀ ϑ, HasDerivAt (fun ϑ => S (t, ϑ)) (lam / w (t, S (t, ϑ))) ϑ :=
  Reparam.exists_inverse hw hpos hper

/-- The Boozer chart family of the pairing-one collar. -/
theorem exists_boozerFamily (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) :
    ∃ X : ℝ → ℝ × ℝ → E3, IsJointFamily (V Y ε) (field Y ε) (lab Y ε) (Set.Ioo (-ε) ε) X ∧
      ∀ t ∈ Set.Ioo (-ε) ε, HasAngularOrbit (rotatePoint 0 north) (cross north) (X t) 1 0 1 := by
  have hstrip : Set.Ioo (-ε) ε ×ˢ (Set.univ : Set ℝ) ⊆ Set.Ioo (-δ) δ ×ˢ Set.univ :=
    fun p hp => ⟨⟨by linarith [hp.1.1, C.le], by linarith [hp.1.2, C.le]⟩, trivial⟩
  have hεδ : ∀ t ∈ Set.Ioo (-ε) ε, t ∈ Set.Ioo (-δ) δ := fun t ht =>
    ⟨by linarith [ht.1, C.le], by linarith [ht.2, C.le]⟩
  obtain ⟨S, hS, hS2⟩ := exists_reparam ((wgt_smooth h).mono hstrip) wgt_pos
    fun t ht θ => wgt_periodic h (hεδ t ht) θ
  have hslice : ∀ t ∈ Set.Ioo (-ε) ε, ContDiff ℝ ∞ fun ϑ => S (t, ϑ) := fun t ht =>
    hS.comp_contDiff (contDiff_const.prodMk contDiff_id) fun ϑ => ⟨ht, trivial⟩
  refine ⟨fun t => chartB Y t fun ϑ => S (t, ϑ), ⟨?_, fun t ht => ?_⟩, fun t ht => ?_⟩
  · -- smoothness in the label and the angles
    have hι : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) =>
        ((p.1, (S (p.1, p.2.1), p.2.2 + (pot (S (p.1, p.2.1)) - c₀ * p.2.1))) : Q))
        (Set.Ioo (-ε) ε ×ˢ Set.univ) := by
      have hS' : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => S (p.1, p.2.1))
          (Set.Ioo (-ε) ε ×ˢ Set.univ) :=
        hS.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
          fun p hp => ⟨hp.1, trivial⟩
      exact contDiffOn_fst.prodMk (hS'.prodMk ((contDiff_snd.comp contDiff_snd).contDiffOn.add
        ((contDiff_pot.comp_contDiffOn hS').sub
          (contDiffOn_const.mul (contDiff_fst.comp contDiff_snd).contDiffOn))))
    exact (contDiffOn_G h).comp hι fun p hp => mem_slab.2 (hεδ p.1 hp.1)
  · obtain ⟨hp, hmono, hsurj, lam, hlam, hder⟩ := hS2 t ht
    exact chartB_joint h C ht (hslice t ht) hp hmono hsurj hlam hder
  · obtain ⟨-, -, -, lam, -, hder⟩ := hS2 t ht
    exact chartB_orbit h C ht hder

end

end QS.CircularVacuumOne
