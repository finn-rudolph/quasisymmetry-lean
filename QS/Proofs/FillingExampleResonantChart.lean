module

public import QS.Proofs.FillingExampleResonant
public import QS.Proofs.FillingExampleBoozer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! The preferred joint chart of the resonant field on each level: both Boozer
rows, the primitive phase `(1, 0)` and the windings `(-1, 0)` and `(0, 1)`. -/

@[expose] public section

namespace QS.FillingExample

open Real

noncomputable section

variable {r : ℝ}

theorem norm_frame (ψ a b c : ℝ) : ‖frame ψ a b c‖ = √(a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [← norm_sq_frame ψ, Real.sqrt_sq (norm_nonneg _)]

/-- The normalizing constant of the resonant meridian speed. -/
def resKappa (r : ℝ) : ℝ := prim (resWeight r) (2 * π) / (2 * π)

theorem resKappa_pos (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 < resKappa r := by
  unfold resKappa
  exact div_pos (prim_period_pos (continuous_resWeight hr0 hr1) (resWeight_pos hr0 hr1))
    (by positivity)

theorem aux_div (A' D P : ℝ) (hD : D ≠ 0) (hP : P ≠ 0) :
    A' * (-D / (4 * P ^ 3)) / D = -(A' * (P ^ 3)⁻¹) / 4 := by
  field_simp

theorem boozer_res_fst (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    HasBoozerCoefficients resonant s (resChart r) (1, 0) 0 (-(resKappa r) / 4) := by
  have hr1' : r < 1 := by linarith
  have hw := continuous_resWeight hr0.le hr1'
  have hp := resWeight_periodic (r := r)
  have hpos := resWeight_pos hr0.le hr1'
  intro u
  dsimp only
  unfold resChart
  rw [fderiv_chart_fst hr0.le hr1' (isReparam_res hr0.le hr1') u]
  set a := reparam (resWeight r) u.1
  set A' := reparamDeriv (resWeight r) u.1
  have hP := rho_pos hr0.le hr1' a
  rw [show chart r (reparam (resWeight r)) (fun _ => 0) u =
    frame (u.2 + 0) (rho r a) 0 (zeta r a) from rfl, resonant_frame hP.ne']
  refine ⟨?_, ?_⟩
  · rw [inner_frame]; ring
  · rw [c_row_frame]
    have hnum := meridian_numerator hr0.le hr1' a
    have hden := gradient_norm_ne_zero hr0 hr1 a
    have hκ : A' * (rho r a ^ 3)⁻¹ = prim (resWeight r) (2 * π) / (2 * π) :=
      reparamDeriv_mul hw hp hpos u.1
    have e1 : rho r a * (4 * (rho r a ^ 2 - 1) + 2 * zeta r a ^ 2) *
          ((rho r a)⁻¹ * (dzeta r a * A') - 0 * (rho r a * 0)) +
        2 * rho r a ^ 2 * zeta r a * (0 * (rho r a * 0) - (rho r a)⁻¹ * (drho r a * A')) =
        A' * ((4 * (rho r a ^ 2 - 1) + 2 * zeta r a ^ 2) * dzeta r a -
          2 * rho r a * zeta r a * drho r a) := by
      field_simp; ring
    rw [e1, hnum, aux_div _ _ _ hden hP.ne']
    unfold resKappa
    rw [← hκ]

theorem boozer_res_snd (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    HasBoozerCoefficients resonant s (resChart r) (0, 1) 1 0 := by
  have hr1' : r < 1 := by linarith
  intro u
  dsimp only
  unfold resChart
  rw [fderiv_chart_snd hr0.le hr1' (isReparam_res hr0.le hr1') u]
  set a := reparam (resWeight r) u.1
  have hP := rho_pos hr0.le hr1' a
  rw [show chart r (reparam (resWeight r)) (fun _ => 0) u =
    frame (u.2 + 0) (rho r a) 0 (zeta r a) from rfl, resonant_frame hP.ne']
  refine ⟨?_, ?_⟩
  · rw [inner_frame]; field_simp; ring
  · rw [c_row_frame]; simp

theorem isJointChart_res (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    IsJointChart (leaf (U \ Γ) s (r ^ 2)) resonant s (resChart r) := by
  have hr1' : r < 1 := by linarith
  have hκ := resKappa_pos hr0.le hr1'
  exact {
    contDiff := contDiff_chart hr0.le hr1' (isReparam_res hr0.le hr1')
    range_eq := range_chart hr0 hr1 (isReparam_res hr0.le hr1')
    fibers := chart_eq_iff hr0 hr1' (isReparam_res hr0.le hr1')
    immersion := injective_of_boozer (boozer_res_fst hr0 hr1) (boozer_res_snd hr0 hr1)
      (by intro h; nlinarith)
    coefficients := ⟨0, 1, -(resKappa r) / 4, 0, boozer_res_fst hr0 hr1, boozer_res_snd hr0 hr1⟩ }

/-- The strength along the resonant chart, as a function of the first angle. -/
def resStrength (r θ : ℝ) : ℝ := (rho r (reparam (resWeight r) θ))⁻¹

theorem hasPrimitivePhase_res (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    HasPrimitivePhase resonant (resChart r) 1 0 (resStrength r) := by
  have hr1' : r < 1 := by linarith
  have hw := continuous_resWeight hr0.le hr1'
  have hp := resWeight_periodic (r := r)
  have hpos := resWeight_pos hr0.le hr1'
  refine ⟨by decide, fun θ => ?_, ?_, fun u => ?_⟩
  · simp only [resStrength, reparam_add_period hw hp hpos,
      rho_periodic (r := r) (reparam (resWeight r) θ)]
  · refine ⟨0, thetaOf (resWeight r) π, ?_⟩
    simp only [resStrength, reparam_zero hw hp hpos, reparam_thetaOf hw hp hpos]
    intro h
    have h' := congrArg (fun x => x⁻¹ ^ 2) h
    simp only [inv_inv] at h'
    rw [rho_sq hr0.le hr1', rho_sq hr0.le hr1', cos_zero, cos_pi] at h'
    linarith
  · simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, sub_zero, resStrength]
    unfold resChart
    rw [show chart r (reparam (resWeight r)) (fun _ => 0) u =
      frame (u.2 + 0) (rho r (reparam (resWeight r) u.1)) 0
        (zeta r (reparam (resWeight r) u.1)) from rfl,
      resonant_frame (rho_pos hr0.le hr1' _).ne', norm_frame]
    have := rho_pos hr0.le hr1' (reparam (resWeight r) u.1)
    rw [show (0 : ℝ) ^ 2 + (rho r (reparam (resWeight r) u.1))⁻¹ ^ 2 + 0 ^ 2 =
      ((rho r (reparam (resWeight r) u.1))⁻¹) ^ 2 by ring, Real.sqrt_sq (inv_pos.2 this).le]

/-! ### Windings of the resonant chart -/

/-- The unit horizontal direction `e₁`. -/
def east : E3 := !₂[1, 0, 0]

theorem coreProjection_frame {P : ℝ} (hP : 0 < P) (ψ Z : ℝ) :
    coreProjection 0 north 1 (frame ψ P 0 Z) = (P - 1, Z) := by
  have hin : inner ℝ (frame ψ P 0 Z) north = Z := by
    rw [inner_eq3]; simp [north, frame_apply2]
  have hsub : frame ψ P 0 Z - Z • north = frame ψ P 0 0 := by
    apply ext3 <;> simp [frame, north]
  simp only [coreProjection, sub_zero, hin, hsub, norm_frame]
  rw [show P ^ 2 + 0 ^ 2 + 0 ^ 2 = P ^ 2 by ring, Real.sqrt_sq hP.le]

theorem azimuthProjection_frame (ψ P Z : ℝ) :
    azimuthProjection 0 north east (frame ψ P 0 Z) = (P * cos ψ, P * sin ψ) := by
  have hc : cross north east = !₂[0, 1, 0] := by
    apply ext3 <;> simp [cross_apply0, cross_apply1, cross_apply2, north, east]
  simp only [azimuthProjection, sub_zero, hc, inner_eq3]
  simp [frame, east]

theorem hasWinding_meridian (hr0 : 0 < r) (hr1 : r < 1) {A : ℝ → ℝ} (hA : Continuous A)
    (hA0 : A 0 = 0) (hA2 : A (2 * π) = 2 * π) :
    HasWinding (fun θ => (rho r (A θ) - 1, zeta r (A θ))) (-1) := by
  set X1 : ℝ → ℝ := fun a => (rho r a + 1)⁻¹
  set X2 : ℝ → ℝ := fun a => (rho r a)⁻¹
  set xf : ℝ → ℝ := fun a => X1 a * cos a ^ 2 + X2 a * sin a ^ 2
  set yf : ℝ → ℝ := fun a => -((X2 a - X1 a) * sin a * cos a)
  have hρ := rho_pos hr0.le hr1
  have hX1 : ∀ a, 0 < X1 a := fun a => by
    show 0 < (rho r a + 1)⁻¹; exact inv_pos.2 (add_pos (hρ a) one_pos)
  have hX2 : ∀ a, 0 < X2 a := fun a => by show 0 < (rho r a)⁻¹; exact inv_pos.2 (hρ a)
  have hxf : ∀ a, 0 < xf a := by
    intro a
    simp only [xf]
    have h1 := hX1 a
    have h2 := hX2 a
    rcases eq_or_ne (cos a) 0 with hc | hc
    · have : sin a ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq a]
      rw [hc, this]; simp; exact h2
    · have : 0 < cos a ^ 2 := by positivity
      have : 0 ≤ X2 a * sin a ^ 2 := by positivity
      nlinarith
  have hcont_rho := continuous_rho hr0.le hr1
  have hcX1 : Continuous X1 :=
    (hcont_rho.add continuous_const).inv₀ fun a => (add_pos (hρ a) one_pos).ne'
  have hcX2 : Continuous X2 := hcont_rho.inv₀ fun a => (hρ a).ne'
  have hcxf : Continuous xf := by
    simp only [xf]; fun_prop
  have hcyf : Continuous yf := by
    simp only [yf]; fun_prop
  set L : ℝ → ℝ := fun θ => -A θ + arctan (yf (A θ) / xf (A θ))
  have hcL : Continuous L := by
    simp only [L]
    exact hA.neg.add (continuous_arctan.comp ((hcyf.comp hA).div (hcxf.comp hA)
      fun θ => (hxf (A θ)).ne'))
  have hper : ∀ f : ℝ → ℝ, Function.Periodic f (2 * π) → f (A (2 * π)) = f (A 0) := by
    intro f hf; rw [hA2, hA0, ← zero_add (2 * π), hf]
  have hrho_p : Function.Periodic (rho r) (2 * π) := rho_periodic
  refine ⟨?_, ?_, L, hcL.continuousOn, ?_, fun θ _ => ?_⟩
  · exact (((hcont_rho.comp hA).sub continuous_const).prodMk
      ((continuous_zeta hr0.le hr1).comp hA)).continuousOn
  · simp only [hper (rho r) rho_periodic, hper (zeta r) zeta_periodic]
  · have hx : xf (A (2 * π)) = xf (A 0) := hper xf (fun a => by
      simp only [xf, X1, X2, hrho_p a, cos_add_two_pi, sin_add_two_pi])
    have hy : yf (A (2 * π)) = yf (A 0) := hper yf (fun a => by
      simp only [yf, X1, X2, hrho_p a, cos_add_two_pi, sin_add_two_pi])
    show (-A (2 * π) + arctan (yf (A (2 * π)) / xf (A (2 * π)))) -
      (-A 0 + arctan (yf (A 0) / xf (A 0))) = (-1 : ℤ) * (2 * π)
    rw [hx, hy, hA2, hA0]
    push_cast; ring
  · set a := A θ
    have hxa := hxf a
    obtain ⟨e1, e2⟩ := rotate_polar (x := xf a) (y := yf a) (A := -a) hxa
    have hP := hρ a
    have hP2 := rho_sq hr0.le hr1 a
    refine ⟨r * √(xf a ^ 2 + yf a ^ 2),
      mul_pos hr0 (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hxa 2) (sq_nonneg _))), ?_⟩
    have l1 : xf a * cos (-a) - yf a * sin (-a) = X1 a * cos a := by
      simp only [cos_neg, sin_neg, xf, yf]
      linear_combination X1 a * cos a * sin_sq_add_cos_sq a
    have l2 : xf a * sin (-a) + yf a * cos (-a) = -(X2 a * sin a) := by
      simp only [cos_neg, sin_neg, xf, yf]
      linear_combination (-(X2 a * sin a)) * sin_sq_add_cos_sq a
    rw [l1] at e1
    rw [l2] at e2
    simp only [L]
    have hm1 : rho r a - 1 = r * (X1 a * cos a) := by
      simp only [X1]; field_simp; linear_combination hP2
    have hm2 : zeta r a = r * (-(X2 a * sin a)) := by
      simp only [X2, zeta]; field_simp
    rw [hm1, hm2, e1, e2]
    ext <;> simp only [] <;> ring

theorem isPreferredMarking_res (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    IsPreferredMarking resonant 0 north 1 (resChart r) := by
  have hr1' : r < 1 := by linarith
  have hw := continuous_resWeight hr0.le hr1'
  have hp := resWeight_periodic (r := r)
  have hpos := resWeight_pos hr0.le hr1'
  have hA0 := reparam_zero hw hp hpos
  have hA2 : reparam (resWeight r) (2 * π) = 2 * π := by
    have := reparam_add_period hw hp hpos 0; rw [zero_add, hA0, zero_add] at this; exact this
  have hP0 := rho_pos hr0.le hr1' 0
  have hpt : ∀ u : ℝ × ℝ, resChart r u = frame (u.2 + 0) (rho r (reparam (resWeight r) u.1)) 0
      (zeta r (reparam (resWeight r) u.1)) := fun u => rfl
  refine ⟨north, east, Or.inl rfl, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [norm_eq3]; simp [east]
  · rw [inner_eq3]; simp [east, north]
  · rw [inner_eq3]
    simp [resonant, q, east, north, cross_apply0, cross_apply1, cross_apply2]
  · have : (fun u => coreProjection 0 north 1 (resChart r (u, 0))) =
        fun θ => (rho r (reparam (resWeight r) θ) - 1, zeta r (reparam (resWeight r) θ)) := by
      funext θ; rw [hpt, coreProjection_frame (rho_pos hr0.le hr1' _)]
    rw [this]
    exact hasWinding_meridian hr0 hr1' (continuous_reparam hw hp hpos) hA0 hA2
  · have hfun : (fun u => coreProjection 0 north 1 (resChart r (0, u))) =
        fun _ => (rho r 0 - 1, (0 : ℝ)) := by
      funext u; rw [hpt, coreProjection_frame (rho_pos hr0.le hr1' _)]
      simp [hA0, zeta]
    rw [hfun]
    have hpos0 : 0 < rho r 0 - 1 := by
      have : rho r 0 ^ 2 = 1 + r := by rw [rho_sq hr0.le hr1', cos_zero, mul_one]
      nlinarith
    exact hasWinding_const_angle continuousOn_const rfl (ρf := fun _ => rho r 0 - 1)
      (fun _ => hpos0) 0 (fun _ => by simp)
  · refine hasWinding_const_angle (ρf := fun θ => rho r (reparam (resWeight r) θ)) ?_ ?_
      (fun θ => rho_pos hr0.le hr1' _) 0 ?_
    · have : (fun u => azimuthProjection 0 north east (resChart r (u, 0))) =
          fun θ => (rho r (reparam (resWeight r) θ), (0 : ℝ)) := by
        funext θ; rw [hpt, azimuthProjection_frame]; simp
      rw [this]
      exact (((continuous_rho hr0.le hr1').comp (continuous_reparam hw hp hpos)).prodMk
        continuous_const).continuousOn
    · have h2 : rho r (2 * π) = rho r 0 := by simpa using rho_periodic (r := r) 0
      simp only [hpt, azimuthProjection_frame, hA2, hA0, h2]
    · intro θ; rw [hpt, azimuthProjection_frame]; simp
  · refine hasWinding_circle (P := rho r 0) hP0 fun u => ?_
    rw [hpt, azimuthProjection_frame]; simp [hA0]

theorem fderiv_res_snd (hr0 : 0 < r) (hr1 : r < 1 / 2) (u : ℝ × ℝ) :
    fderiv ℝ (resChart r) u (0, 1) = q (resChart r u) • resonant (resChart r u) := by
  have hr1' : r < 1 := by linarith
  unfold resChart
  rw [fderiv_chart_snd hr0.le hr1' (isReparam_res hr0.le hr1') u]
  have hP := rho_pos hr0.le hr1' (reparam (resWeight r) u.1)
  rw [show chart r (reparam (resWeight r)) (fun _ => 0) u =
    frame (u.2 + 0) (rho r (reparam (resWeight r) u.1)) 0
      (zeta r (reparam (resWeight r) u.1)) from rfl, resonant_frame hP.ne', q_frame, frame_smul]
  congr 1 <;> field_simp <;> ring

end

end QS.FillingExample

namespace QS.FillingExample

open Real

theorem sqrt_bounds {t : ℝ} (ht : t ∈ I) : 0 < √t ∧ √t < 1 / 2 := by
  refine ⟨Real.sqrt_pos.2 ht.1, ?_⟩
  rw [show (1 / 2 : ℝ) = √(1 / 4) by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt ht.1.le ht.2

theorem leaf_sqrt {t : ℝ} (ht : t ∈ I) : leaf (U \ Γ) s t = leaf (U \ Γ) s (√t ^ 2) := by
  rw [Real.sq_sqrt ht.1.le]

theorem isConnected_leaf {t : ℝ} (ht : t ∈ I) : IsConnected (leaf (U \ Γ) s t) := by
  obtain ⟨h0, h1⟩ := sqrt_bounds ht
  rw [leaf_sqrt ht, ← (isJointChart_res h0 h1).range_eq]
  exact isConnected_range (isJointChart_res h0 h1).contDiff.continuous

theorem cross_zero_left (v : E3) : cross 0 v = 0 := by
  apply ext3 <;> simp [cross_apply0, cross_apply1, cross_apply2]

end QS.FillingExample
