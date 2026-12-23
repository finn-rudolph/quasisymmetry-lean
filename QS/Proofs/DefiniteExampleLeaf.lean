module

public import QS.Proofs.DefiniteExampleChart
import QS.Proofs.ForceFreeExampleLeaf
import QS.Lib.FrenetCross
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Joint angles on every regular level. Given a tangent b B + c K, the
two forms take values b F + c A and c ε. To make both constant, normalize
the meridian angle by F times the time factor and cancel the oscillating
azimuthal drift. The determinant is the positive mean weight. -/

@[expose] public section

namespace QS.DefiniteExample

open Real FillingExample RotationExample

noncomputable section

/-- Normalize a positive weight and remove the drift up to its mean. -/
theorem normalize_angles {w d : ℝ → ℝ} (hw : Continuous w)
    (hp : Function.Periodic w (2 * π)) (hpos : ∀ α, 0 < w α)
    (hd : Continuous d) (hdp : Function.Periodic d (2 * π)) :
    ∃ (a g a' g' : ℝ → ℝ) (κ c : ℝ), IsReparam a g a' g' ∧ 0 < κ ∧
      (∀ θ, a' θ * w (a θ) = κ) ∧ (∀ θ, g' θ - d (a θ) * a' θ = c) := by
  let c := -(prim d (2 * π) / (2 * π))
  let a := reparam w
  let a' := reparamDeriv w
  let g := fun θ => prim d (a θ) + c * θ
  let g' := fun θ => d (a θ) * a' θ + c
  have ha := contDiff_reparam hw hp hpos
  refine ⟨a, g, a', g', prim w (2 * π) / (2 * π), c, ?_,
    div_pos (prim_period_pos hw hpos) (by positivity), reparamDeriv_mul hw hp hpos,
    fun θ => by simp [g']⟩
  exact {
    contDiffA := ha
    contDiffg := ((ForceFreeExample.contDiff_prim' hd).comp ha).add (contDiff_const.mul contDiff_id)
    derivA := hasDerivAt_reparam hw hp hpos
    derivg := fun θ => by
      have h := (hasDerivAt_prim hd (a θ)).comp θ (hasDerivAt_reparam hw hp hpos θ)
      refine (h.add ((hasDerivAt_id' θ).const_mul c)).congr_deriv ?_
      simp [g', a']
    addA := reparam_add_int_mul hw hp hpos
    injA := (reparam_strictMono hw hp hpos).injective
    surjA := fun α => ⟨thetaOf w α, reparam_thetaOf hw hp hpos α⟩
    perg := fun θ => by
      simp only [g, a, reparam_add_period hw hp hpos, prim_add_period hd hdp, c]
      field_simp
      ring }

def weight (ε r α : ℝ) : ℝ := rate r α * strengthSq (field ε) (point r 0 α)

variable {r ε : ℝ} {a g a' g' : ℝ → ℝ}

/-- The two rows on a tangent expressed in the basis B, K. -/
theorem forms {x : E3} (hx : x ∈ leaf (U \ Γ) s (r ^ 2)) (ε b c : ℝ) :
    let B := field ε x
    let T := b • B + c • cross north x
    inner ℝ B T = b * strengthSq (field ε) x + c * pairing (r ^ 2) ∧
      inner ℝ (gradient s x) (cross B T) / ‖gradient s x‖ ^ 2 = c * ε := by
  dsimp only
  constructor
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, pairing_field ε hx.1.1, A, hx.2]
    rfl
  · rw [cross_add_right', cross_smul_right', cross_smul_right', cross_self_eq_zero, smul_zero,
      zero_add, cross_field ε hx.1.1, smul_smul, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (regular hx.1)))

section

variable (hr : 0 < r) (hr' : r < 1 / 2)
include hr hr'

theorem strength_point (ε ψ α : ℝ) :
    strengthSq (field ε) (point r ψ α) = strengthSq (field ε) (point r 0 α) := by
  have h := strengthSq_equivariant (field_rot ε (point_mem hr hr' 0 α)) ψ
  rwa [point_rot, zero_add] at h

theorem angles (ε : ℝ) :
    ∃ (a g a' g' : ℝ → ℝ) (κ c : ℝ), IsReparam a g a' g' ∧ 0 < κ ∧
      (∀ θ, a' θ * weight ε r (a θ) = κ) ∧
      (∀ θ, g' θ - drift ε r (a θ) * a' θ = c) := by
  have hc : Continuous (point r 0) := by
    have hu : Continuous (fun α => ((0 : ℝ), polar r α)) := by unfold polar; fun_prop
    have hm : ∀ α, ((0 : ℝ), polar r α) ∈ solidCover := fun α => polar_mem hr hr' α
    rw [show point r 0 = CoreExample.revolveChart mer ∘ (fun α => ((0 : ℝ), polar r α)) from
      funext fun _ => point_eq _ _ _]
    exact (meridian.contDiffOn_chart section_pos).continuousOn.comp_continuous hu hm
  have hB := (smooth_field ε).continuousOn.comp_continuous hc (point_mem hr hr' 0)
  have ht : Continuous (rate r) := by
    unfold rate sigma
    exact continuous_const.div (by fun_prop)
      fun α => mul_ne_zero (by norm_num) (sigma_pos hr hr' α).ne'
  have hw : Continuous (weight ε r) := ht.mul (hB.norm.pow 2)
  have hp : Function.Periodic (weight ε r) (2 * π) :=
    fun α => by simp [weight, point_periodic r 0 α, rate, sigma]
  have hpos : ∀ α, 0 < weight ε r α := fun α =>
    mul_pos (one_div_pos.mpr (mul_pos (by norm_num) (sigma_pos hr hr' α)))
      (pow_pos (norm_pos_iff.mpr (field_ne_zero ε (point_mem hr hr' 0 α))) 2)
  have hd : Continuous (drift ε r) :=
    ((continuous_const.mul ht).mul continuous_const).div
      (by unfold rad; fun_prop) fun α => pow_ne_zero 2 (rad_pos hr hr' α).ne'
  have hdp : Function.Periodic (drift ε r) (2 * π) :=
    fun α => by simp [drift, rate, sigma, rad]
  exact normalize_angles hw hp hpos hd hdp

theorem toroidal (ε : ℝ) (h : IsReparam a g a' g') :
    HasBoozerCoefficients (field ε) s (surface r a g) (0, 1) (pairing (r ^ 2)) ε := by
  intro u
  have hd := (orbit_surface hr hr' h u).1
  simp only [Int.cast_zero, Int.cast_one, one_smul] at hd
  dsimp only
  rw [← hd]
  have hx : surface r a g u ∈ leaf (U \ Γ) s (r ^ 2) := point_leaf hr hr' _ _
  simpa only [zero_smul, one_smul, zero_add, zero_mul, one_mul] using forms hx ε 0 1

theorem poloidal (hε : ε = 1 ∨ ε = -1) (h : IsReparam a g a' g') {κ c : ℝ}
    (hw : ∀ θ, a' θ * weight ε r (a θ) = κ)
    (hd : ∀ θ, g' θ - drift ε r (a θ) * a' θ = c) :
    HasBoozerCoefficients (field ε) s (surface r a g) (1, 0)
      (ε * κ + c * pairing (r ^ 2)) (c * ε) := by
  intro u
  dsimp only
  rw [derivative_surface hr hr' hε h, hd]
  have hx : surface r a g u ∈ leaf (U \ Γ) s (r ^ 2) := point_leaf hr hr' _ _
  obtain ⟨hb, hc⟩ := forms hx ε (ε * rate r (a u.1) * a' u.1) c
  refine ⟨hb.trans ?_, hc⟩
  rw [← hw u.1, weight, surface, strength_point hr hr']
  ring

theorem joint (hε : ε = 1 ∨ ε = -1) (h : IsReparam a g a' g') {κ c : ℝ} (hk : 0 < κ)
    (hw : ∀ θ, a' θ * weight ε r (a θ) = κ)
    (hd : ∀ θ, g' θ - drift ε r (a θ) * a' θ = c) :
    IsJointChart (leaf (U \ Γ) s (r ^ 2)) (field ε) s (surface r a g) := by
  have h1 := poloidal hr hr' hε h hw hd
  have h2 := toroidal hr hr' ε h
  have hdet : (ε * κ + c * pairing (r ^ 2)) * ε - pairing (r ^ 2) * (c * ε) = κ := by
    rcases hε with rfl | rfl <;> ring
  exact ⟨smooth_surface hr hr' h, range_surface hr hr' h, fibers_surface hr hr' h,
    injective_of_boozer h1 h2 (hdet.trans_ne hk.ne'), _, _, _, _, h1, h2⟩

/-! ### Strength variation at the two equators -/

theorem equatorial (hε : ε = 1 ∨ ε = -1) {α : ℝ} (hs : sin α = 0) :
    strengthSq (field ε) (point r 0 α) =
      (64 - 96 * r ^ 2) / (4 + r * cos α) + 16 * r ^ 2 := by
  have hz : height r α = 0 := by simp [height, hs]
  have hc : cos α ^ 2 = 1 := by simpa [hs] using sin_sq_add_cos_sq α
  have ha : pairing (r ^ 2) ^ 2 = 64 - 96 * r ^ 2 :=
    Real.sq_sqrt (radicand_pos (sq_mem_I hr hr').2).le
  rw [strengthSq, field_point hr hr', norm_sq_frame, div_pow, div_pow, ha]
  simp only [Z, R, point, frame_apply2, hz, q_frame, rad_sq hr hr', mul_zero,
    zero_pow two_ne_zero, zero_div, add_zero, zero_add, sub_zero]
  rcases hε with rfl | rfl <;> linear_combination 16 * r ^ 2 * hc

theorem equators_ne (hε : ε = 1 ∨ ε = -1) :
    ‖field ε (point r 0 0)‖ ≠ ‖field ε (point r 0 π)‖ := by
  intro he
  have he' : strengthSq (field ε) (point r 0 0) = strengthSq (field ε) (point r 0 π) :=
    congrArg (fun z : ℝ => z ^ 2) he
  rw [equatorial hr hr' hε sin_zero, equatorial hr hr' hε sin_pi, cos_zero, cos_pi,
    add_left_inj, div_eq_div_iff (by linarith) (by linarith)] at he'
  have := mul_left_cancel₀ (radicand_pos (sq_mem_I hr hr').2).ne' he'
  linarith

theorem phase (hε : ε = 1 ∨ ε = -1) (h : IsReparam a g a' g') :
    HasPrimitivePhase (field ε) (surface r a g) 1 0 (fun θ => ‖field ε (point r 0 (a θ))‖) := by
  refine ⟨by decide, fun θ => ?_, ?_, fun u => ?_⟩
  · have ha := h.addA θ 1
    simp only [Int.cast_one, one_mul] at ha
    dsimp only
    rw [ha, point_periodic r 0]
  · obtain ⟨t, ht⟩ := h.surjA 0
    obtain ⟨u, hu⟩ := h.surjA π
    refine ⟨t, u, ?_⟩
    dsimp only
    rw [ht, hu]
    exact equators_ne hr hr' hε
  · simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, sub_zero, surface]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
      (strength_point hr hr' _ _ _)

end

/-- One primitive representation per full level, with the positive rotation
acting as the second angle translation even for negative ε. -/
theorem representation (hε : ε = 1 ∨ ε = -1) (t : ℝ) (ht : t ∈ I) :
    ∃ (X : ℝ × ℝ → E3) (M N : ℤ) (b : ℝ → ℝ) (e : ℝ),
      IsPrimitiveRepresentation (leaf (U \ Γ) s t) (field ε) s X M N b ∧ (e = 1 ∨ e = -1) ∧
        HasAngularOrbit (rotatePoint 0 north) (cross north) X M N e := by
  obtain ⟨hr, hr'⟩ := sqrt_bounds ht
  obtain ⟨a, g, a', g', κ, c, h, hk, hw, hd⟩ := angles hr hr' ε
  have hj := joint hr hr' hε h hk hw hd
  rw [Real.sq_sqrt ht.1.le] at hj
  exact ⟨surface √t a g, 1, 0, _, 1, ⟨hj, phase hr hr' hε h⟩,
    Or.inl rfl, orbit_surface hr hr' h⟩

end

end QS.DefiniteExample
