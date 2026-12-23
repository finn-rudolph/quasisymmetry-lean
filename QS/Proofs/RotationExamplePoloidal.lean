module

public import QS.Proofs.RotationExampleFillings
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The purely poloidal band of `RegularAngularAction` (`statements/RegularAngularAction.md`,
Witness).

`B = varying - resonant = -2Rz e_R + (4(R² - 1) + 2z²) e_z`, `p = p₀ - 10 s` on `V = U \ Γ`.
* `isRegularBand_poloidal`: an equilibrium on `V` (`curl B = (10y, -10x, 0)`, `div B = 0`,
  `B ≠ 0` off the circle) with the regular label `s` of `AngularRigidity`.
* `polChart r`: the meridian of the level `s = r²` run at speed `∝ ρ³/D`, `D = |∇s|²`, without
  azimuthal shift. Rows: `b = (-κ/4, 0)`, `c = (0, -1)`, where `κ` is the mean of `D/ρ³`.
  Primitive phase `(1, 0)`: `|B|²` is `16r²` at `α = 0` and `4r² + 4r⁴` at `α = π/2`.
* `regular_poloidal`: the vertical rotation with `Ψ = -s`, `A = 0`, `a = -1`. -/

@[expose] public section

namespace QS.RotationExample

open Real FillingExample
open scoped ContDiff

noncomputable section

/-! ### The field -/

theorem poloidal_apply (x : E3) :
    (varying - resonant) x = !₂[-2 * x 0 * x 2, -2 * x 1 * x 2, 4 * (q x - 1) + 2 * x 2 ^ 2] := by
  simp only [Pi.sub_apply, varying, resonant]
  apply ext3 <;> simp only [PiLp.sub_apply, fin3_apply0, fin3_apply1, fin3_apply2] <;> ring

theorem poloidal_eq :
    (varying - resonant) =
      fun y : E3 => (!₂[-2 * y 0 * y 2, -2 * y 1 * y 2, 4 * (q y - 1) + 2 * y 2 ^ 2] : E3) :=
  funext poloidal_apply

theorem poloidal_frame (ψ P Z : ℝ) :
    (varying - resonant) (frame ψ P 0 Z) =
      frame ψ (-2 * P * Z) 0 (4 * (P ^ 2 - 1) + 2 * Z ^ 2) := by
  have hq := q_frame ψ P 0 Z
  simp only [zero_pow two_ne_zero, add_zero] at hq
  rw [poloidal_apply, hq]
  apply ext3 <;> simp only [fin3_apply0, fin3_apply1, fin3_apply2, frame_apply0,
    frame_apply1, frame_apply2] <;> ring

theorem poloidal_rot (v : ℝ) (x : E3) :
    (varying - resonant) (rotatePoint 0 north v x) =
      rotateVector north v ((varying - resonant) x) := by
  simp only [Pi.sub_apply, varying_rot, resonant_rot, rotateVector_eq_rotatePoint]
  rw [← rotCLM_apply, ← rotCLM_apply, ← rotCLM_apply, map_sub]

theorem poloidal_ne_zero {x : E3} (hx : x ∈ U \ Γ) : (varying - resonant) x ≠ 0 := by
  have hq := q_pos hx.1
  intro h
  rw [poloidal_apply, vec3_eq_zero_iff] at h
  obtain ⟨h0, h1, h2⟩ := h
  by_cases hz : x 2 = 0
  · apply hx.2
    refine ⟨?_, hz⟩
    rw [hz] at h2
    linarith
  · have e0 : x 0 = 0 := by
      have : x 0 * x 2 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hz
    have e1 : x 1 = 0 := by
      have : x 1 * x 2 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hz
    have : q x = 0 := by simp [q, e0, e1]
    linarith

theorem curl_poloidal (x : E3) : curl (varying - resonant) x = !₂[10 * x 1, -10 * x 0, 0] := by
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  have h0 := d3_mul (d3_mul (hasFDerivAt_lin3_const (-2) x) (hasFDerivAt_coord0 x))
    (hasFDerivAt_coord2 x)
  have h1 := d3_mul (d3_mul (hasFDerivAt_lin3_const (-2) x) (hasFDerivAt_coord1 x))
    (hasFDerivAt_coord2 x)
  have h2 := d3_add (d3_mul (hasFDerivAt_lin3_const 4 x) (d3_sub (hasFDerivAt_q x)
    (hasFDerivAt_lin3_const 1 x))) (d3_mul (hasFDerivAt_lin3_const 2 x)
      (d3_sq (hasFDerivAt_coord2 x)))
  rw [poloidal_eq, curl_vec3 h0 h1 h2]
  apply ext3 <;> simp only [fin3_apply0, fin3_apply1, fin3_apply2] <;> ring

theorem divergence_poloidal (x : E3) : divergence (varying - resonant) x = 0 := by
  have h0 := d3_mul (d3_mul (hasFDerivAt_lin3_const (-2) x) (hasFDerivAt_coord0 x))
    (hasFDerivAt_coord2 x)
  have h1 := d3_mul (d3_mul (hasFDerivAt_lin3_const (-2) x) (hasFDerivAt_coord1 x))
    (hasFDerivAt_coord2 x)
  have h2 := d3_add (d3_mul (hasFDerivAt_lin3_const 4 x) (d3_sub (hasFDerivAt_q x)
    (hasFDerivAt_lin3_const 1 x))) (d3_mul (hasFDerivAt_lin3_const 2 x)
      (d3_sq (hasFDerivAt_coord2 x)))
  rw [poloidal_eq, divergence_vec3 h0 h1 h2]
  ring

theorem poloidal_balance (p₀ : ℝ) (x : E3) :
    cross (curl (varying - resonant) x) ((varying - resonant) x) = gradient (pressure p₀) x := by
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  rw [curl_poloidal, gradient_pressure, poloidal_apply]
  apply ext3 <;>
    simp only [cross_apply0, cross_apply1, cross_apply2, fin3_apply0, fin3_apply1, fin3_apply2,
      K] <;> rw [hqd] <;> ring

theorem contDiff_poloidal : ContDiff ℝ ∞ (varying - resonant) := by
  rw [poloidal_eq, contDiff_piLp]
  intro i
  fin_cases i
  · simpa using ((contDiff_const.mul (contDiff_coord ∞ 0)).mul (contDiff_coord ∞ 2) :
      ContDiff ℝ ∞ fun y : E3 => -2 * y 0 * y 2)
  · simpa using ((contDiff_const.mul (contDiff_coord ∞ 1)).mul (contDiff_coord ∞ 2) :
      ContDiff ℝ ∞ fun y : E3 => -2 * y 1 * y 2)
  · simpa using ((contDiff_const.mul ((contDiff_q ∞).sub contDiff_const)).add
      (contDiff_const.mul ((contDiff_coord ∞ 2).pow 2)) :
      ContDiff ℝ ∞ fun y : E3 => 4 * (q y - 1) + 2 * y 2 ^ 2)

theorem isEquilibrium_poloidal (p₀ : ℝ) :
    IsEquilibrium (U \ Γ) (varying - resonant) (pressure p₀) where
  isOpen := isOpen_UΓ
  field_smooth := contDiff_poloidal.contDiffOn
  pressure_smooth := (contDiff_pressure p₀).contDiffOn.of_le le_top
  nonzero _ hx := poloidal_ne_zero hx
  solenoidal x _ := divergence_poloidal x
  balance x _ := poloidal_balance p₀ x

theorem isRegularLabel_poloidal (p₀ : ℝ) :
    IsRegularLabel (U \ Γ) (varying - resonant) (pressure p₀) s I where
  isOpen := isOpen_UΓ
  interval_open := isOpen_Ioo
  interval_connected := Set.ordConnected_Ioo
  interval_nonempty := ⟨1 / 8, by norm_num, by norm_num⟩
  image_eq := image_s
  smooth := (contDiff_s _).contDiffOn
  regular := fun _ hx => grad_s_ne_zero hx
  tangent := fun x _ => by
    rw [Pi.sub_apply, inner_sub_left, varying_tangent, resonant_tangent, sub_self]
  compact := fun _ ht => isCompact_leaf ht
  connected := fun _ ht => isConnected_leaf ht
  pressure := fun _ _ x hx y hy => by
    show p₀ - 10 * s x = p₀ - 10 * s y
    rw [hx.2, hy.2]

/-- **The poloidal band of `RegularAngularAction`.** -/
theorem isRegularBand_poloidal (p₀ : ℝ) :
    IsRegularBand (U \ Γ) (varying - resonant) (pressure p₀) s I :=
  ⟨isEquilibrium_poloidal p₀, isRegularLabel_poloidal p₀⟩

/-! ### The joint chart on each level -/

variable {r : ℝ}

/-- The meridian weight `D/ρ³` of the poloidal chart. -/
def polWeight (r α : ℝ) : ℝ := gdenom r α / rho r α ^ 3

/-- The normalizing constant of the poloidal meridian speed. -/
def polKappa (r : ℝ) : ℝ := prim (polWeight r) (2 * π) / (2 * π)

/-- The poloidal chart on the level `s = r²`. -/
def polChart (r : ℝ) : ℝ × ℝ → E3 := chart r (reparam (polWeight r)) fun _ => 0

theorem polChart_apply (u : ℝ × ℝ) :
    polChart r u = frame (u.2 + 0) (rho r (reparam (polWeight r) u.1)) 0
      (zeta r (reparam (polWeight r) u.1)) := rfl

theorem continuous_polWeight (hr0 : 0 ≤ r) (hr1 : r < 1) : Continuous (polWeight r) := by
  unfold polWeight
  exact (continuous_gdenom hr0 hr1).div ((continuous_rho hr0 hr1).pow 3)
    fun α => (pow_pos (rho_pos hr0 hr1 α) 3).ne'

theorem polWeight_periodic (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Function.Periodic (polWeight r) (2 * π) := fun α => by
  simp only [polWeight, gdenom_periodic hr0 hr1 α, rho_periodic (r := r) α]

theorem gdenom_pos (hr0 : 0 < r) (hr1 : r < 1 / 2) (α : ℝ) : 0 < gdenom r α := by
  have h := gradient_norm_ne_zero hr0 hr1 α
  unfold gdenom
  exact lt_of_le_of_ne (by positivity) (Ne.symm h)

theorem polWeight_pos (hr0 : 0 < r) (hr1 : r < 1 / 2) (α : ℝ) : 0 < polWeight r α := by
  have := gdenom_pos hr0 hr1 α
  have := rho_pos hr0.le (by linarith) α
  unfold polWeight
  positivity

theorem polKappa_pos (hr0 : 0 < r) (hr1 : r < 1 / 2) : 0 < polKappa r := by
  unfold polKappa
  exact div_pos (prim_period_pos (continuous_polWeight hr0.le (by linarith))
    (polWeight_pos hr0 hr1)) (by positivity)

theorem isReparam_pol (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    IsReparam (reparam (polWeight r)) (fun _ => 0) (reparamDeriv (polWeight r)) (fun _ => 0) := by
  have hw := continuous_polWeight hr0.le (by linarith)
  have hp := polWeight_periodic (r := r) hr0.le (by linarith)
  have hpos := polWeight_pos hr0 hr1
  exact {
    contDiffA := contDiff_reparam hw hp hpos
    contDiffg := contDiff_const
    derivA := hasDerivAt_reparam hw hp hpos
    derivg := fun θ => hasDerivAt_const θ 0
    addA := reparam_add_int_mul hw hp hpos
    injA := (reparam_strictMono hw hp hpos).injective
    surjA := fun α => ⟨thetaOf (polWeight r) α, reparam_thetaOf hw hp hpos α⟩
    perg := fun _ => rfl }

theorem boozer_pol_fst (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    HasBoozerCoefficients (varying - resonant) s (polChart r) (1, 0) (-(polKappa r) / 4) 0 := by
  have hr1' : r < 1 := by linarith
  have hw := continuous_polWeight hr0.le hr1'
  have hp := polWeight_periodic (r := r) hr0.le hr1'
  have hpos := polWeight_pos hr0 hr1
  intro u
  dsimp only
  rw [show fderiv ℝ (polChart r) u (1, 0) = _ from
    fderiv_chart_fst hr0.le hr1' (isReparam_pol hr0 hr1) u, polChart_apply, poloidal_frame]
  set a := reparam (polWeight r) u.1
  set A' := reparamDeriv (polWeight r) u.1
  set P := rho r a
  set Z := zeta r a
  have hP : 0 < P := rho_pos hr0.le hr1' a
  have hnum : (4 * (P ^ 2 - 1) + 2 * Z ^ 2) * dzeta r a - 2 * P * Z * drho r a =
      -((P * (4 * (P ^ 2 - 1) + 2 * Z ^ 2)) ^ 2 + (2 * P ^ 2 * Z) ^ 2) / (4 * P ^ 3) :=
    meridian_numerator hr0.le hr1' a
  have hκ : A' * (((P * (4 * (P ^ 2 - 1) + 2 * Z ^ 2)) ^ 2 + (2 * P ^ 2 * Z) ^ 2) / P ^ 3) =
      polKappa r := reparamDeriv_mul hw hp hpos u.1
  refine ⟨?_, ?_⟩
  · rw [inner_frame, ← hκ]
    have e : -2 * P * Z * (drho r a * A') + 0 * (P * 0) +
        (4 * (P ^ 2 - 1) + 2 * Z ^ 2) * (dzeta r a * A') =
        A' * ((4 * (P ^ 2 - 1) + 2 * Z ^ 2) * dzeta r a - 2 * P * Z * drho r a) := by ring
    rw [e, hnum]
    ring
  · rw [c_row_frame]
    simp

theorem boozer_pol_snd (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    HasBoozerCoefficients (varying - resonant) s (polChart r) (0, 1) 0 (-1) := by
  have hr1' : r < 1 := by linarith
  intro u
  dsimp only
  rw [show fderiv ℝ (polChart r) u (0, 1) = _ from
    fderiv_chart_snd hr0.le hr1' (isReparam_pol hr0 hr1) u, polChart_apply, poloidal_frame]
  set a := reparam (polWeight r) u.1
  have hden := gradient_norm_ne_zero hr0 hr1 a
  refine ⟨?_, ?_⟩
  · rw [inner_frame]; ring
  · rw [c_row_frame, div_eq_iff hden]; ring

theorem isJointChart_pol (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    IsJointChart (leaf (U \ Γ) s (r ^ 2)) (varying - resonant) s (polChart r) := by
  have hr1' : r < 1 := by linarith
  have hκ := polKappa_pos hr0 hr1
  exact {
    contDiff := contDiff_chart hr0.le hr1' (isReparam_pol hr0 hr1)
    range_eq := range_chart hr0 hr1 (isReparam_pol hr0 hr1)
    fibers := chart_eq_iff hr0 hr1' (isReparam_pol hr0 hr1)
    immersion := injective_of_boozer (boozer_pol_fst hr0 hr1) (boozer_pol_snd hr0 hr1)
      (by intro h; nlinarith)
    coefficients := ⟨-(polKappa r) / 4, 0, 0, -1, boozer_pol_fst hr0 hr1,
      boozer_pol_snd hr0 hr1⟩ }

/-- The strength along the poloidal chart, as a function of the first angle. -/
def polStrength (r θ : ℝ) : ℝ :=
  √((-2 * rho r (reparam (polWeight r) θ) * zeta r (reparam (polWeight r) θ)) ^ 2 + 0 ^ 2 +
    (4 * (rho r (reparam (polWeight r) θ) ^ 2 - 1) +
      2 * zeta r (reparam (polWeight r) θ) ^ 2) ^ 2)

theorem hasPrimitivePhase_pol (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    HasPrimitivePhase (varying - resonant) (polChart r) 1 0 (polStrength r) := by
  have hr1' : r < 1 := by linarith
  have hw := continuous_polWeight hr0.le hr1'
  have hp := polWeight_periodic (r := r) hr0.le hr1'
  have hpos := polWeight_pos hr0 hr1
  refine ⟨by decide, fun θ => ?_, ?_, fun u => ?_⟩
  · simp only [polStrength, reparam_add_period hw hp hpos,
      rho_periodic (r := r) (reparam (polWeight r) θ),
      zeta_periodic (r := r) (reparam (polWeight r) θ)]
  · refine ⟨0, thetaOf (polWeight r) (π / 2), ?_⟩
    have hA0 : reparam (polWeight r) 0 = 0 := reparam_zero hw hp hpos
    have hAπ : reparam (polWeight r) (thetaOf (polWeight r) (π / 2)) = π / 2 :=
      reparam_thetaOf hw hp hpos (π / 2)
    simp only [polStrength, hA0, hAπ]
    have z0 : zeta r 0 = 0 := by simp [zeta]
    have r0 : rho r 0 ^ 2 = 1 + r := by rw [rho_sq hr0.le hr1', cos_zero]; ring
    have rπ : rho r (π / 2) = 1 := by simp [rho]
    have zπ : zeta r (π / 2) = -r := by simp [zeta, rπ]
    rw [z0, zπ, rπ, r0]
    intro h
    have h2 := congrArg (fun x => x ^ 2) h
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h2
    have h3 : 4 * r ^ 2 * (3 - r ^ 2) = 0 := by linear_combination h2
    have h4 : 0 < 4 * r ^ 2 * (3 - r ^ 2) := mul_pos (by positivity) (by nlinarith)
    linarith
  · simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, sub_zero, polStrength]
    rw [polChart_apply, poloidal_frame, norm_frame]

/-- **Every leaf of the poloidal band has a primitive representation.** -/
theorem angularLeaves_poloidal : HasAngularLeaves (U \ Γ) (varying - resonant) s I := by
  intro t ht
  obtain ⟨h0, h1⟩ := sqrt_bounds ht
  rw [leaf_sqrt ht]
  exact ⟨polChart √t, 1, 0, polStrength √t, isJointChart_pol h0 h1, hasPrimitivePhase_pol h0 h1⟩

/-! ### The rotation -/

theorem cross_poloidal_north (x : E3) :
    cross ((varying - resonant) x) (cross north x) = gradient (-s) x := by
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  rw [gradient_neg_s, cross_north_apply, poloidal_apply]
  apply ext3 <;>
    simp only [cross_apply0, cross_apply1, cross_apply2, fin3_apply0, fin3_apply1, fin3_apply2,
      K] <;> rw [hqd] <;> ring

theorem primitive_poloidal : IsActionPrimitive (U \ Γ) (varying - resonant) (cross north) (-s) where
  smooth := (contDiff_s _).neg.contDiffOn
  gradient_eq x _ := (cross_poloidal_north x).symm

theorem rep_poloidal {t : ℝ} (ht : t ∈ I) :
    ∃ (X₀ : ℝ × ℝ → E3) (M₀ N₀ : ℤ) (b₀ : ℝ → ℝ) (ε₀ : ℝ),
      IsPrimitiveRepresentation (leaf (U \ Γ) s t) (varying - resonant) s X₀ M₀ N₀ b₀ ∧
        (ε₀ = 1 ∨ ε₀ = -1) ∧ HasAngularOrbit (rotatePoint 0 north) (cross north) X₀ M₀ N₀ ε₀ := by
  obtain ⟨h0, h1⟩ := sqrt_bounds ht
  rw [leaf_sqrt ht]
  exact ⟨polChart √t, 1, 0, polStrength √t, 1,
    ⟨isJointChart_pol h0 h1, hasPrimitivePhase_pol h0 h1⟩, Or.inl rfl,
    hasAngularOrbit_chart h0.le (by linarith) (isReparam_pol h0 h1)⟩

theorem decomposition_poloidal (x : E3) :
    strengthSq (varying - resonant) x • cross north x =
      (0 : ℝ) • (varying - resonant) x +
        (-1 : ℝ) • cross (gradient s x) ((varying - resonant) x) := by
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  simp only [strengthSq]
  rw [norm_sq_eq3, gradient_s, cross_north_apply, poloidal_apply]
  apply ext3 <;>
    simp only [cross_apply0, cross_apply1, cross_apply2, fin3_apply0, fin3_apply1, fin3_apply2,
      K, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] <;> rw [hqd] <;> ring

/-- **The rotation with `Ψ = -s`, `A = 0`, `a = -1` on the poloidal band.** -/
theorem regular_poloidal :
    IsRegularAngularAction (U \ Γ) (varying - resonant) s I (rotatePoint 0 north) (cross north)
      (-s) (fun _ => 0) (fun _ => -1) :=
  isRegularAngularAction_rot (isRegularBand_poloidal 0)
    (fun _ _ hx => rot_mem_UΓ hx) (fun _ hx => q_ne_zero_of_mem_U hx.1)
    (fun x _ v => poloidal_rot v x) (fun x _ v => s_rot v x) (fun _ ht => rep_poloidal ht)
    contDiffOn_const contDiffOn_const (fun _ _ => Or.inr (by norm_num))
    primitive_poloidal
    ⟨fun t => -t, contDiffOn_id.neg, fun t _ => (hasDerivAt_id' t).neg, fun _ _ => rfl⟩
    (fun x _ => by
      simp only [angularPairing]
      rw [cross_north_apply, inner_eq3, poloidal_apply]
      simp only [fin3_apply0, fin3_apply1, fin3_apply2]
      ring)
    (fun x _ => by
      rw [gradient_neg_s, gradient_s]
      apply ext3 <;> simp)
    (fun x _ => decomposition_poloidal x)

end

end QS.RotationExample
