module

public import QS.Proofs.ZeroJoinEstimates
public import QS.Defs.ActionAverage
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import QS.Proofs.PropagateFlat
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.AngularDefectFlow
import QS.Lib.LevelDeriv
import Mathlib.Tactic.FieldSimp
import QS.Proofs.ZeroJoinFacts

/-! Strain of the departure and transport of the defect. The strain identity follows from the band
identity of `AngularDefect`. For transport we use its regular branch where the primitive is a
submersion, as on the adapted collar. Neither calculation needs variation of strength on the
joining leaf. -/

public section

namespace QS

open Set

/-- `R = e × (x - o)` has derivative `w ↦ e × w`. -/
theorem hasFDerivAt_rotationField (o e x : E3) :
    HasFDerivAt (rotationField o e) (crossLeftCLM e) x := by
  have h : rotationField o e = fun y => crossLeftCLM e (y - o) :=
    funext (rotationField_eq_crossLeftCLM o e)
  rw [h]
  have := (crossLeftCLM e).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)
  rw [ContinuousLinearMap.comp_id] at this
  exact this

/-- `w ↦ e × w` is antisymmetric (`R` is Killing). -/
theorem inner_cross_add_inner_cross (e u w : E3) :
    inner ℝ (cross e u) w + inner ℝ u (cross e w) = 0 := by
  simp only [inner_eq_coords, cross_coord0, cross_coord1, cross_coord2]
  ring

/-- `R` is divergence free. -/
theorem divergence_rotationField (o e x : E3) : divergence (rotationField o e) x = 0 := by
  simp only [divergence, partialDeriv, (hasFDerivAt_rotationField o e x).fderiv,
    crossLeftCLM_apply, Fin.sum_univ_three, cross_coord0, cross_coord1, cross_coord2]
  simp

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {o e : E3} {t₀ : ℝ}

theorem JoinSetting.fderiv_departure (h : JoinSetting V B p s I Φ K Ψ A a o e t₀)
    {x : E3} (hx : x ∈ V) :
    fderiv ℝ (K - rotationField o e) x = fderiv ℝ K x - crossLeftCLM e := by
  have hKd : DifferentiableAt ℝ K x :=
    (h.action.action.generator_smooth.contDiffAt
      (h.band.label.isOpen.mem_nhds hx)).differentiableAt (by simp)
  rw [fderiv_sub hKd (hasFDerivAt_rotationField o e x).differentiableAt,
    (hasFDerivAt_rotationField o e x).fderiv]

/-- **Exact strain identity.** `(𝓛_v g)(B, w) = -h dΨ(w)` on `V`. -/
theorem JoinSetting.strain_eq (h : JoinSetting V B p s I Φ K Ψ A a o e t₀) :
    ∀ x ∈ V, ∀ w : E3,
      inner ℝ (fderiv ℝ (K - rotationField o e) x (B x)) w +
          inner ℝ (B x) (fderiv ℝ (K - rotationField o e) x w) =
        -currentDefect B Φ x * fderiv ℝ Ψ x w := by
  intro x hx w
  have hlie := lie_eq_of_band h.band h.action hx w
  have hcomm := h.action.commute x hx
  rw [VectorField.lieBracket, sub_eq_zero] at hcomm
  simp only [lieMagneticForm] at hlie
  rw [hcomm] at hlie
  rw [h.fderiv_departure hx]
  simp only [sub_apply, crossLeftCLM_apply, inner_sub_left, inner_sub_right]
  linarith [inner_cross_add_inner_cross e (B x) w]

/-- **The departure is divergence free.** -/
theorem JoinSetting.divergence_departure (h : JoinSetting V B p s I Φ K Ψ A a o e t₀) :
    ∀ x ∈ V, divergence (K - rotationField o e) x = 0 := by
  intro x hx
  have hK := h.action.solenoidal x hx
  have hR := divergence_rotationField o e x
  simp only [divergence, partialDeriv] at hK hR ⊢
  rw [h.fderiv_departure hx]
  have hR' : ∑ i : Fin 3, (crossLeftCLM e) (EuclideanSpace.single i 1) i = 0 := by
    rw [← hR]
    simp only [(hasFDerivAt_rotationField o e x).fderiv]
  simp only [sub_apply, PiLp.sub_apply, Finset.sum_sub_distrib, hK, hR',
    sub_zero]

/-- **The defect is transported by `B`** where `∇Ψ ≠ 0`, i.e. off zero speed. This is
`defect_transport_of_band` with only the regular branch of `fderiv_parallelCurrentCoeff_comp`:
the orbit keeps the label, hence the speed. -/
theorem JoinSetting.defect_transport (h : JoinSetting V B p s I Φ K Ψ A a o e t₀)
    {x : E3} (hx : x ∈ V) (hg : gradient Ψ x ≠ 0) :
    fderiv ℝ (currentDefect B Φ) x (B x) = 0 := by
  have hB := h.band
  have hR := h.action
  have hV := hB.label.isOpen
  have hΦ := hR.action
  have hE := hB.equilibrium
  have hlam := hE.contDiffOn_parallelCurrentCoeff
  have ha : a (s x) ≠ 0 := fun h0 => hg (by rw [hR.speed x hx, h0, zero_smul])
  have hcomp : ∀ v, fderiv ℝ (parallelCurrentCoeff B) (Φ v x) (B (Φ v x)) =
      fderiv ℝ (parallelCurrentCoeff B) x (B x) := by
    intro v
    have hz := hΦ.mem hx v
    have hzt : s (Φ v x) = s x := hR.label_invariant x hx v
    have ha' : a (s (Φ v x)) ≠ 0 := by rwa [hzt]
    rw [fderiv_parallelCurrentCoeff_regular hB hR hz ha',
      fderiv_parallelCurrentCoeff_regular hB hR hx ha]
    have hPeq := level_deriv_eq hV hB.label.smooth hB.label.regular
      (fun y hy => hE.differentiableAt_pressure hy) (pressure_level_const hB) hz hx hzt
    have hFd : DifferentiableAt ℝ (strengthSq B) (Φ v x) :=
      differentiableAt_of_contDiffOn hE.contDiffOn_strengthSq hV hz
    have hBF : fderiv ℝ (strengthSq B) (Φ v x) (B (Φ v x)) =
        fderiv ℝ (strengthSq B) x (B x) := by
      rw [← hR.field_invariant x hx v]
      exact hΦ.fderiv_invariant hV (fun z hz => hR.strength_invariant z hz v) hx hFd (B x)
    rw [hPeq, pairing_comp hR hx v, hzt, hR.strength_invariant x hx v, hBF]
  have hmean : fderiv ℝ (actionMean Φ (parallelCurrentCoeff B)) x (B x) =
      fderiv ℝ (parallelCurrentCoeff B) x (B x) := by
    rw [hΦ.fderiv_actionMean hV hlam hx]
    have : ∀ v, fderiv ℝ (parallelCurrentCoeff B) (Φ v x) (fderiv ℝ (Φ v) x (B x)) =
        fderiv ℝ (parallelCurrentCoeff B) x (B x) := fun v => by
      rw [hR.field_invariant x hx v, hcomp v]
    simp_rw [this]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp
  have dm := differentiableAt_of_contDiffOn (hΦ.contDiffOn_actionMean hV hlam) hV hx
  have dl := differentiableAt_of_contDiffOn hlam hV hx
  have : currentDefect B Φ = fun y =>
      actionMean Φ (parallelCurrentCoeff B) y - parallelCurrentCoeff B y := rfl
  rw [this, fderiv_fun_sub dm dl, sub_apply, hmean, sub_self]

/-- **The defect is controlled by `Dv`**: `|h| |∇Ψ|² ≤ 2 |B| |Dv| |∇Ψ|`. -/
theorem JoinSetting.abs_defect_mul_le (h : JoinSetting V B p s I Φ K Ψ A a o e t₀) :
    ∀ x ∈ V, |currentDefect B Φ x| * ‖gradient Ψ x‖ ^ 2 ≤
      2 * ‖B x‖ * ‖fderiv ℝ (K - rotationField o e) x‖ * ‖gradient Ψ x‖ := by
  intro x hx
  set g := gradient Ψ x
  set L := fderiv ℝ (K - rotationField o e) x
  have hs := h.strain_eq x hx g
  rw [fderiv_eq_inner_gradient, real_inner_self_eq_norm_sq] at hs
  have h1 : |inner ℝ (L (B x)) g| ≤ ‖L‖ * ‖B x‖ * ‖g‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _))
  have h2 : |inner ℝ (B x) (L g)| ≤ ‖B x‖ * (‖L‖ * ‖g‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _))
  have h3 : |currentDefect B Φ x| * ‖g‖ ^ 2 = |inner ℝ (L (B x)) g + inner ℝ (B x) (L g)| := by
    rw [hs, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖g‖)]
  rw [h3]
  calc |inner ℝ (L (B x)) g + inner ℝ (B x) (L g)|
      ≤ |inner ℝ (L (B x)) g| + |inner ℝ (B x) (L g)| := abs_add_le _ _
    _ ≤ ‖L‖ * ‖B x‖ * ‖g‖ + ‖B x‖ * (‖L‖ * ‖g‖) := add_le_add h1 h2
    _ = 2 * ‖B x‖ * ‖L‖ * ‖g‖ := by ring

/-- **Replacing the coefficients by a reference costs quadratic errors**. For any field `B_*` and
scalar `ψ`, `|(𝓛_v g)(B_*, w) + h dψ(w)| ≤ (2 |Dv| |B - B_*| + |h| |∇Ψ - ∇ψ|) |w|`. -/
theorem JoinSetting.strain_reference_error
    (h : JoinSetting V B p s I Φ K Ψ A a o e t₀) {Bs : E3 → E3} {ψ : E3 → ℝ} :
    ∀ x ∈ V, ∀ w : E3,
      |inner ℝ (fderiv ℝ (K - rotationField o e) x (Bs x)) w +
          inner ℝ (Bs x) (fderiv ℝ (K - rotationField o e) x w) +
          currentDefect B Φ x * fderiv ℝ ψ x w| ≤
        (2 * ‖fderiv ℝ (K - rotationField o e) x‖ * ‖B x - Bs x‖ +
          |currentDefect B Φ x| * ‖gradient Ψ x - gradient ψ x‖) * ‖w‖ := by
  intro x hx w
  set L := fderiv ℝ (K - rotationField o e) x
  set c := currentDefect B Φ x
  have hs : inner ℝ (L (B x)) w + inner ℝ (B x) (L w) = -c * fderiv ℝ Ψ x w :=
    h.strain_eq x hx w
  have key : inner ℝ (L (Bs x)) w + inner ℝ (Bs x) (L w) + c * fderiv ℝ ψ x w =
      -(inner ℝ (L (B x - Bs x)) w + inner ℝ (B x - Bs x) (L w)) -
        c * inner ℝ (gradient Ψ x - gradient ψ x) w := by
    rw [fderiv_eq_inner_gradient] at hs ⊢
    rw [map_sub, inner_sub_left, inner_sub_left, inner_sub_left]
    linear_combination hs
  rw [key]
  have h1 : |inner ℝ (L (B x - Bs x)) w| ≤ ‖L‖ * ‖B x - Bs x‖ * ‖w‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _))
  have h2 : |inner ℝ (B x - Bs x) (L w)| ≤ ‖B x - Bs x‖ * (‖L‖ * ‖w‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _))
  have h3 : |c * inner ℝ (gradient Ψ x - gradient ψ x) w| ≤
      |c| * (‖gradient Ψ x - gradient ψ x‖ * ‖w‖) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  calc |-(inner ℝ (L (B x - Bs x)) w + inner ℝ (B x - Bs x) (L w)) -
          c * inner ℝ (gradient Ψ x - gradient ψ x) w|
      ≤ |inner ℝ (L (B x - Bs x)) w| + |inner ℝ (B x - Bs x) (L w)| +
          |c * inner ℝ (gradient Ψ x - gradient ψ x) w| := by
        have a1 := abs_le.1 (le_refl |inner ℝ (L (B x - Bs x)) w|)
        have a2 := abs_le.1 (le_refl |inner ℝ (B x - Bs x) (L w)|)
        have a3 := abs_le.1 (le_refl |c * inner ℝ (gradient Ψ x - gradient ψ x) w|)
        rw [abs_le]
        constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
    _ ≤ ‖L‖ * ‖B x - Bs x‖ * ‖w‖ + ‖B x - Bs x‖ * (‖L‖ * ‖w‖) +
          |c| * (‖gradient Ψ x - gradient ψ x‖ * ‖w‖) := add_le_add (add_le_add h1 h2) h3
    _ = (2 * ‖L‖ * ‖B x - Bs x‖ + |c| * ‖gradient Ψ x - gradient ψ x‖) * ‖w‖ := by ring

/-- **Reconstruction of the field**:
`|K|² B = K × ∇Ψ + A K` on `V`. -/
theorem JoinSetting.field_reconstruction
    (h : JoinSetting V B p s I Φ K Ψ A a o e t₀) :
    ∀ x ∈ V, ‖K x‖ ^ 2 • B x = cross (K x) (gradient Ψ x) + A (s x) • K x := by
  intro x hx
  rw [h.action.primitive.gradient_eq x hx, cross_cross_eq, ← h.action.pairing x hx,
    angularPairing, real_inner_self_eq_norm_sq, real_inner_comm]
  abel

end QS
