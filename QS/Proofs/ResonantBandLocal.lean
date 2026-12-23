module

public import QS.Defs.AngularAction
public import QS.Defs.RotationMatch
import QS.Proofs.ResonantBandPairing
import QS.Proofs.ResonantBandFlow
import QS.Proofs.ResonantBandCurvature
public import QS.Proofs.ResonantBandMoment
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The local geometric step of `ResonantAzimuthal`: near every point of the band over an
interval of zero phase speed, the generator `K` is a rotation field.

Write `F = |B|²`, `f = log |B|`, `T = B/|B|`, `∇_T T = ∇f = k N`, `L = T × N`. Since
`∇f = ∇F / (2F)`, here `N = ∇F/|∇F|`, `k = |∇F|/(2F)`, the centre of curvature is
`X + N/k = X + (2F/|∇F|²) ∇F` and `e^f / k = 2|B|³/|∇F|`.

* `strengthGrad_ne_zero` (`ResonantBandCurvature.lean`, proved): `∇F ≠ 0` and hence `k > 0`.
* `frame_rigid` (proved here): near each point `L` is fixed, the centres `X + N/k` project to
  one point perpendicular to `L`, and `|B|³/|∇F|` is constant. These conclusions follow from
  `FrameHyp.rigid` (`ResonantBandFrame.lean`) applied to `T = B/|B|`, `f = ½ log F`
  (`frameHyp_band`, `ResonantBandMoment.lean`). `T` has no transverse derivative by
  `FrenetHyp.toFrameHyp` (`ResonantBandTwist.lean`) once `x = τ = λ = 0`
  (`frenet_scalars_eq_zero`). Closure (`closure_of_moment`, via `ClosedFrenetCircle`) gives
  `τ = λ = 0` from `x = 0` and `2τ = λ`, by `frenet_moment` in `ResonantBandMoment.lean`.
* `local_rotation` (proved here from `frame_rigid` and the pairing): with `F K = c B`,
  `B ⊥ ∇F`, the identity `L × ∇F = -(|∇F|/|B|) B` gives `L × (X - o) = (2|B|/|∇F|) B`, so
  `K = (c / (2 |B|³/|∇F|)) L × (X - o)` near each point, a constant multiple of one rotation
  field.

`ResonantBandGlue.lean` makes the line global on the band over `D`, and `ResonantBandFlow.lean`
derives unit speed from the exact stabilizer `2πℤ`. -/

public section

namespace QS.ResonantBand

open Filter Topology

noncomputable section

/-- The gradient `∇F` of the squared strength; `∇F = 2F ∇f` with `f = log |B|`. -/
def strengthGrad (B : E3 → E3) (y : E3) : E3 := gradient (strengthSq B) y

/-- The binormal `L = T × N` of the field line, with `T = B/|B|` and `N = ∇F/|∇F|`. -/
def frameBinormal (B : E3 → E3) (y : E3) : E3 :=
  (‖B y‖ * ‖strengthGrad B y‖)⁻¹ • cross (B y) (strengthGrad B y)

/-- The centre of curvature `X + N/k` of the field line, `k = |∇F|/(2F)`. -/
def frameCenter (B : E3 → E3) (y : E3) : E3 :=
  y + (2 * strengthSq B y / ‖strengthGrad B y‖ ^ 2) • strengthGrad B y

/-- Half of `e^f / k = 2|B|³/|∇F|`. -/
def frameRatio (B : E3 → E3) (y : E3) : ℝ := ‖B y‖ ^ 3 / ‖strengthGrad B y‖

/-- The component of `z` perpendicular to `e` (for unit `e`). -/
def perpPart (e z : E3) : E3 := z - inner ℝ z e • e

/-! ### From the frame calculus to the band

In `ResonantBandMoment.lean`, `frameHyp_band` uses `frenet_moment` and closure of the field lines
to give `FrameHyp` for `T = B/|B|` and `f = ½ log F` on the band over `D`. The rigidity argument
in `ResonantBandFrame.lean` uses `κ = ∇f = ∇F/(2F)`. Here we write the three constant quantities
in terms of `B` and `∇F`. -/

theorem binormal_eq {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} (heq : IsEquilibrium V B p) {y : E3}
    (hy : y ∈ V) (hg : gradient (strengthSq B) y ≠ 0) :
    ‖gradient (logStrength B) y‖⁻¹ • cross (unitField B y) (gradient (logStrength B) y) =
      frameBinormal B y := by
  have hB0 : ‖B y‖ ≠ 0 := norm_ne_zero_iff.mpr (heq.nonzero y hy)
  have hg0 : ‖gradient (strengthSq B) y‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [gradient_logStrength heq hy, strengthSq_apply, unitField_apply, frameBinormal, strengthGrad,
    cross_smul_left', cross_smul_right', smul_smul, smul_smul, norm_smul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * ‖B y‖ ^ 2)⁻¹)]
  congr 1
  field_simp

theorem center_eq {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} (heq : IsEquilibrium V B p) {y : E3}
    (hy : y ∈ V) (hg : gradient (strengthSq B) y ≠ 0) :
    y + (‖gradient (logStrength B) y‖ ^ 2)⁻¹ • gradient (logStrength B) y = frameCenter B y := by
  have hB0 : ‖B y‖ ≠ 0 := norm_ne_zero_iff.mpr (heq.nonzero y hy)
  have hg0 : ‖gradient (strengthSq B) y‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [gradient_logStrength heq hy, strengthSq_apply, frameCenter, strengthGrad, strengthSq_apply,
    smul_smul, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * ‖B y‖ ^ 2)⁻¹)]
  congr 2
  field_simp

theorem ratio_eq {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} (heq : IsEquilibrium V B p) {y : E3}
    (hy : y ∈ V) (hg : gradient (strengthSq B) y ≠ 0) :
    Real.exp (2 * logStrength B y) * (‖gradient (logStrength B) y‖ ^ 2)⁻¹ =
      4 * frameRatio B y ^ 2 := by
  have hB0 : ‖B y‖ ≠ 0 := norm_ne_zero_iff.mpr (heq.nonzero y hy)
  have hg0 : ‖gradient (strengthSq B) y‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hpos : 0 < ‖B y‖ ^ 2 := pow_pos (norm_pos_iff.mpr (heq.nonzero y hy)) 2
  rw [gradient_logStrength heq hy, logStrength_apply, strengthSq_apply, ← mul_assoc,
    mul_inv_cancel₀ two_ne_zero, one_mul, Real.exp_log hpos, norm_smul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * ‖B y‖ ^ 2)⁻¹), frameRatio, strengthGrad]
  field_simp
  ring

theorem frameRatio_nonneg (B : E3 → E3) (y : E3) : 0 ≤ frameRatio B y :=
  div_nonneg (pow_nonneg (norm_nonneg _) 3) (norm_nonneg _)

/-- From `FrameHyp.rigid`: on the band over an open interval of zero
phase speed, near every point the binormal `L`, the projection of the centre of curvature
perpendicular to `L`, and `e^f/k` are constant. -/
theorem frame_rigid : ∀ (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsRegularBand V B p s I → HasAngularLeaves V B s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ),
        IsRegularAngularAction V B s I Φ K Ψ A a →
          ∀ D : Set ℝ, IsBandInterval I D → (∀ t ∈ D, a t = 0) →
            ∀ x ∈ V, s x ∈ D →
              ∀ᶠ y in 𝓝 x, frameBinormal B y = frameBinormal B x ∧
                perpPart (frameBinormal B x) (frameCenter B y) =
                  perpPart (frameBinormal B x) (frameCenter B x) ∧
                frameRatio B y = frameRatio B x := by
  intro V B p s I hband hleaves Φ K Ψ A a hact D hD hzero x hx hxD
  have h := frameHyp_band hband hleaves hact hD hzero
  have heq := hband.equilibrium
  have hW : ∀ᶠ y in 𝓝 x, y ∈ {y | y ∈ V ∧ s y ∈ D} := h.isOpen.mem_nhds ⟨hx, hxD⟩
  have hgx := strengthGrad_ne_zero hband hleaves hact hD hzero hx hxD
  filter_upwards [h.rigid ⟨hx, hxD⟩, hW] with y hr hy
  have hgy := strengthGrad_ne_zero hband hleaves hact hD hzero hy.1 hy.2
  obtain ⟨h1, h2, h3⟩ := hr
  rw [binormal_eq heq hy.1 hgy, binormal_eq heq hx hgx] at h1
  rw [binormal_eq heq hx hgx, center_eq heq hy.1 hgy, center_eq heq hx hgx] at h2
  rw [ratio_eq heq hy.1 hgy, ratio_eq heq hx hgx] at h3
  refine ⟨h1, h2, ?_⟩
  have h3' : frameRatio B y ^ 2 = frameRatio B x ^ 2 := by linarith
  exact (pow_left_inj₀ (frameRatio_nonneg B y) (frameRatio_nonneg B x) two_ne_zero).mp h3'

/-- Vector algebra of the direct finish: with `β ⊥ γ` nonzero, `e = β × γ / (|β||γ|)` and `o` the
perpendicular part of `y + (2|β|²/|γ|²) γ`, one has `e × (y - o) = (2|β|/|γ|) β`. -/
theorem cross_sub_perpPart {β γ y : E3} (hβ : β ≠ 0) (hγ : γ ≠ 0) (horth : inner ℝ β γ = 0) :
    cross ((‖β‖ * ‖γ‖)⁻¹ • cross β γ)
      (y - perpPart ((‖β‖ * ‖γ‖)⁻¹ • cross β γ) (y + (2 * ‖β‖ ^ 2 / ‖γ‖ ^ 2) • γ)) =
      (2 * ‖β‖ / ‖γ‖) • β := by
  set e := (‖β‖ * ‖γ‖)⁻¹ • cross β γ with he
  set z := y + (2 * ‖β‖ ^ 2 / ‖γ‖ ^ 2) • γ with hz
  have hnb : ‖β‖ ≠ 0 := norm_ne_zero_iff.mpr hβ
  have hng : ‖γ‖ ≠ 0 := norm_ne_zero_iff.mpr hγ
  have hsub : y - perpPart e z = inner ℝ z e • e - (2 * ‖β‖ ^ 2 / ‖γ‖ ^ 2) • γ := by
    rw [perpPart, hz]
    abel
  have heγ : cross e γ = -(‖γ‖ / ‖β‖) • β := by
    rw [he, cross_smul_left', cross_cross_eq_left, horth, real_inner_self_eq_norm_sq, zero_smul,
      zero_sub, smul_neg, smul_smul, neg_smul]
    congr 2
    field_simp
  have hee : cross e (inner ℝ z e • e) = 0 := by
    rw [cross_smul_right' (inner ℝ z e) e e, cross_self_eq_zero, smul_zero]
  have hγ' : cross e ((2 * ‖β‖ ^ 2 / ‖γ‖ ^ 2) • γ) = (2 * ‖β‖ ^ 2 / ‖γ‖ ^ 2) • cross e γ :=
    cross_smul_right' _ e γ
  rw [hsub, cross_sub_right', hee, hγ', zero_sub, heγ, neg_smul, smul_neg, neg_neg, smul_smul]
  congr 1
  field_simp

/-- Near every point of the band over `D`, `K` is a constant multiple of one rotation field. -/
theorem local_rotation : ∀ (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsRegularBand V B p s I → HasAngularLeaves V B s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ),
        IsRegularAngularAction V B s I Φ K Ψ A a →
          ∀ D : Set ℝ, IsBandInterval I D → (∀ t ∈ D, a t = 0) →
            ∀ x ∈ V, s x ∈ D → ∃ o e : E3, K =ᶠ[𝓝 x] rotationField o e := by
  intro V B p s I hband hleaves Φ K Ψ A a hact D hD hzero x hx hxD
  have hlab := hband.label
  obtain ⟨c, hc, hAc⟩ := pairing_eq_const hband hleaves hact hD hzero
  have hVD : IsOpen {y | y ∈ V ∧ s y ∈ D} :=
    hlab.smooth.continuousOn.isOpen_inter_preimage hlab.isOpen hD.2.1
  have hrig := frame_rigid V B p s I hband hleaves Φ K Ψ A a hact D hD hzero
  set e := frameBinormal B x with he
  set o := perpPart e (frameCenter B x) with ho
  set m := frameRatio B x with hm
  refine ⟨o, (c / (2 * m)) • e, ?_⟩
  filter_upwards [hVD.mem_nhds ⟨hx, hxD⟩, hrig x hx hxD] with y hy hfr
  obtain ⟨hL, hcen, hrat⟩ := hfr
  set β := B y with hβ
  set γ := strengthGrad B y with hγ
  have hBy : β ≠ 0 := hband.equilibrium.nonzero y hy.1
  have hgy : γ ≠ 0 := strengthGrad_ne_zero hband hleaves hact hD hzero hy.1 hy.2
  have hF : strengthSq B y = ‖β‖ ^ 2 := rfl
  have hF0 : strengthSq B y ≠ 0 := by rw [hF]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hBy)
  -- `F K = c B`
  have hK : K y = (c / strengthSq B y) • β := by
    have h1 := strength_smul_generator hact hy.1 (hzero _ hy.2)
    rw [hAc _ hy.2] at h1
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hF0, one_smul]
  -- `B ⊥ ∇F`
  have horth : inner ℝ β γ = 0 := by
    have h0 := hact.strength_deriv y hy.1
    rw [hK, map_smul, smul_eq_mul, fderiv_eq_inner_gradient] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (div_ne_zero hc hF0)
    · rw [real_inner_comm]; exact h
  have hey : e = (‖β‖ * ‖γ‖)⁻¹ • cross β γ := hL.symm
  have hoy : o = perpPart ((‖β‖ * ‖γ‖)⁻¹ • cross β γ)
      (y + (2 * ‖β‖ ^ 2 / ‖γ‖ ^ 2) • γ) := by
    rw [ho, ← hcen, ← hey]
    rfl
  have hmy : m = ‖β‖ ^ 3 / ‖γ‖ := hrat.symm
  rw [hK, rotationField_smul, rotationField, hoy, hey, cross_sub_perpPart hBy hgy horth, smul_smul,
    hmy, hF]
  have hnb : ‖β‖ ≠ 0 := norm_ne_zero_iff.mpr hBy
  have hng : ‖γ‖ ≠ 0 := norm_ne_zero_iff.mpr hgy
  congr 1
  field_simp

end

end QS.ResonantBand
