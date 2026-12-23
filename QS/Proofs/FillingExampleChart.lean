module

public import QS.Proofs.FillingExampleGeometry
public import QS.Proofs.FillingExampleAngles
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Leaf charts of the explicit fillings.

`frame ψ a b c = a e_R + b e_φ + c e_z` at azimuth `ψ`. The meridian of the level `s = r²` is
`α ↦ (rho r α, zeta r α)` in `(R, z)`, clockwise in `(R² - 1, R z) = (r cos α, -r sin α)`.
`chart r A g (θ, φ)` puts the meridian angle `A θ` at azimuth `φ + g θ`. -/

@[expose] public section

namespace QS.FillingExample

open Real

noncomputable section

/-! ### The rotating frame -/

/-- The vector `a e_R + b e_φ + c e_z` at azimuth `ψ`. -/
def frame (ψ a b c : ℝ) : E3 := !₂[a * cos ψ - b * sin ψ, a * sin ψ + b * cos ψ, c]

theorem frame_apply0 (ψ a b c : ℝ) : frame ψ a b c 0 = a * cos ψ - b * sin ψ := by simp [frame]
theorem frame_apply1 (ψ a b c : ℝ) : frame ψ a b c 1 = a * sin ψ + b * cos ψ := by simp [frame]
theorem frame_apply2 (ψ a b c : ℝ) : frame ψ a b c 2 = c := by simp [frame]

theorem inner_frame (ψ a b c a' b' c' : ℝ) :
    inner ℝ (frame ψ a b c) (frame ψ a' b' c') = a * a' + b * b' + c * c' := by
  rw [inner_eq3, frame_apply0, frame_apply0, frame_apply1, frame_apply1, frame_apply2,
    frame_apply2]
  linear_combination (a * a' + b * b') * sin_sq_add_cos_sq ψ

theorem cross_frame (ψ a b c a' b' c' : ℝ) :
    cross (frame ψ a b c) (frame ψ a' b' c') =
      frame ψ (b * c' - c * b') (c * a' - a * c') (a * b' - b * a') := by
  apply ext3
  · rw [cross_apply0]; simp only [frame_apply0, frame_apply1, frame_apply2]; ring
  · rw [cross_apply1]; simp only [frame_apply0, frame_apply1, frame_apply2]; ring
  · rw [cross_apply2]; simp only [frame_apply0, frame_apply1, frame_apply2]
    linear_combination (a * b' - b * a') * sin_sq_add_cos_sq ψ

theorem norm_sq_frame (ψ a b c : ℝ) : ‖frame ψ a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_frame]; ring

theorem q_frame (ψ a b c : ℝ) : q (frame ψ a b c) = a ^ 2 + b ^ 2 := by
  simp only [q, frame_apply0, frame_apply1]
  linear_combination (a ^ 2 + b ^ 2) * sin_sq_add_cos_sq ψ

theorem frame_ne_zero {ψ a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 ≠ 0) : frame ψ a b c ≠ 0 := by
  intro h0
  apply h
  rw [← norm_sq_frame ψ, h0, norm_zero]; ring

theorem frame_add (ψ a b c a' b' c' : ℝ) :
    frame ψ a b c + frame ψ a' b' c' = frame ψ (a + a') (b + b') (c + c') := by
  apply ext3 <;> simp [frame] <;> ring

theorem frame_smul (ψ k a b c : ℝ) : k • frame ψ a b c = frame ψ (k * a) (k * b) (k * c) := by
  apply ext3 <;> simp [frame] <;> ring

/-- The gradient of the label at a frame point. -/
theorem gradient_s_frame (ψ P Z : ℝ) :
    gradient s (frame ψ P 0 Z) =
      frame ψ (P * (4 * (P ^ 2 - 1) + 2 * Z ^ 2)) 0 (2 * P ^ 2 * Z) := by
  rw [gradient_s]
  have hq := q_frame ψ P 0 Z
  simp only [K, hq, frame_apply0, frame_apply1, frame_apply2]
  apply ext3 <;> simp [frame] <;> ring

/-! ### The meridian -/

/-- Cylindrical radius on the meridian. -/
def rho (r α : ℝ) : ℝ := √(1 + r * cos α)

/-- Height on the meridian. -/
def zeta (r α : ℝ) : ℝ := -(r * sin α) / rho r α

/-- The derivative of `rho r`. -/
def drho (r α : ℝ) : ℝ := r * -sin α / (2 * rho r α)

/-- The derivative of `zeta r`. -/
def dzeta (r α : ℝ) : ℝ :=
  (-(r * cos α) * rho r α - -(r * sin α) * drho r α) / rho r α ^ 2

variable {r : ℝ}

theorem one_add_pos (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) : 0 < 1 + r * cos α := by
  have := neg_one_le_cos α
  nlinarith

theorem rho_pos (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) : 0 < rho r α :=
  Real.sqrt_pos.2 (one_add_pos hr0 hr1 α)

theorem rho_sq (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) : rho r α ^ 2 = 1 + r * cos α :=
  Real.sq_sqrt (one_add_pos hr0 hr1 α).le

theorem hasDerivAt_rho (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) :
    HasDerivAt (rho r) (drho r α) α := by
  have h := ((hasDerivAt_cos α).const_mul r).const_add 1
  exact h.sqrt (one_add_pos hr0 hr1 α).ne'

theorem hasDerivAt_zeta (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) :
    HasDerivAt (zeta r) (dzeta r α) α := by
  have h := ((hasDerivAt_sin α).const_mul r).neg
  have := h.div (hasDerivAt_rho hr0 hr1 α) (rho_pos hr0 hr1 α).ne'
  refine HasDerivAt.congr_deriv this ?_
  unfold dzeta; simp only [Pi.neg_apply]

theorem contDiff_rho (hr0 : 0 ≤ r) (hr1 : r < 1) : ContDiff ℝ 1 (rho r) := by
  unfold rho
  exact (contDiff_const.add (contDiff_const.mul contDiff_cos)).sqrt
    fun α => (one_add_pos hr0 hr1 α).ne'

theorem contDiff_zeta (hr0 : 0 ≤ r) (hr1 : r < 1) : ContDiff ℝ 1 (zeta r) := by
  unfold zeta
  exact (contDiff_const.mul contDiff_sin).neg.div (contDiff_rho hr0 hr1)
    fun α => (rho_pos hr0 hr1 α).ne'

theorem continuous_rho (hr0 : 0 ≤ r) (hr1 : r < 1) : Continuous (rho r) :=
  (contDiff_rho hr0 hr1).continuous

theorem continuous_zeta (hr0 : 0 ≤ r) (hr1 : r < 1) : Continuous (zeta r) :=
  (contDiff_zeta hr0 hr1).continuous

theorem rho_add_int_mul (α : ℝ) (k : ℤ) : rho r (α + k * (2 * π)) = rho r α := by
  simp only [rho, (cos_periodic.int_mul k) α]

theorem zeta_add_int_mul (α : ℝ) (k : ℤ) : zeta r (α + k * (2 * π)) = zeta r α := by
  simp only [zeta, rho_add_int_mul, (sin_periodic.int_mul k) α]

theorem rho_periodic : Function.Periodic (rho r) (2 * π) := fun α => by
  simpa using rho_add_int_mul (r := r) α 1

theorem zeta_periodic : Function.Periodic (zeta r) (2 * π) := fun α => by
  simpa using zeta_add_int_mul (r := r) α 1

/-- The label on a meridian point, with `r cos α = ρ² - 1` and `r sin α = -ρ ζ`. -/
theorem s_frame_meridian (hr0 : 0 ≤ r) (hr1 : r < 1) (ψ α : ℝ) :
    s (frame ψ (rho r α) 0 (zeta r α)) = r ^ 2 := by
  have hP := rho_pos hr0 hr1 α
  have hP2 := rho_sq hr0 hr1 α
  unfold s
  rw [q_frame, frame_apply2, zeta]
  field_simp
  rw [hP2]
  linear_combination (r ^ 2 + r ^ 3 * cos α) * sin_sq_add_cos_sq α

/-! ### Charts -/

/-- The chart: meridian angle `A θ` at azimuth `φ + g θ`. -/
def chart (r : ℝ) (A g : ℝ → ℝ) (u : ℝ × ℝ) : E3 :=
  frame (u.2 + g u.1) (rho r (A u.1)) 0 (zeta r (A u.1))

/-- Hypotheses on the reparametrization `A` of the meridian and the azimuthal shift `g`. -/
structure IsReparam (A g A' g' : ℝ → ℝ) : Prop where
  contDiffA : ContDiff ℝ 1 A
  contDiffg : ContDiff ℝ 1 g
  derivA : ∀ θ, HasDerivAt A (A' θ) θ
  derivg : ∀ θ, HasDerivAt g (g' θ) θ
  addA : ∀ θ (k : ℤ), A (θ + k * (2 * π)) = A θ + k * (2 * π)
  injA : Function.Injective A
  surjA : Function.Surjective A
  perg : Function.Periodic g (2 * π)

variable {A g A' g' : ℝ → ℝ}

theorem IsReparam.sameAngle_iff (h : IsReparam A g A' g') {a b : ℝ} :
    SameAngle (A a) (A b) ↔ SameAngle a b := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : A a = A (b + k * (2 * π)) := by rw [h.addA]; linarith
    have := h.injA this
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [show a = b + k * (2 * π) by linarith, h.addA]; ring

theorem IsReparam.g_eq_of_sameAngle (h : IsReparam A g A' g') {a b : ℝ} (hab : SameAngle a b) :
    g a = g b := by
  obtain ⟨k, hk⟩ := hab
  rw [show a = b + k * (2 * π) by linarith]
  exact (h.perg.int_mul k) b

theorem chart_s (hr0 : 0 ≤ r) (hr1 : r < 1) (u : ℝ × ℝ) : s (chart r A g u) = r ^ 2 :=
  s_frame_meridian hr0 hr1 _ _

theorem sq_mem_I {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) : r ^ 2 ∈ I :=
  ⟨by positivity, by nlinarith⟩

theorem chart_mem_leaf (hr0 : 0 < r) (hr1 : r < 1 / 2) (u : ℝ × ℝ) :
    chart r A g u ∈ leaf (U \ Γ) s (r ^ 2) := by
  rw [leaf_eq (sq_mem_I hr0 hr1)]
  exact chart_s hr0.le (by linarith) u

theorem range_chart (hr0 : 0 < r) (hr1 : r < 1 / 2) (h : IsReparam A g A' g') :
    Set.range (chart r A g) = leaf (U \ Γ) s (r ^ 2) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩; exact chart_mem_leaf hr0 hr1 u
  rw [leaf_eq (sq_mem_I hr0 hr1)]
  intro x (hx : s x = r ^ 2)
  have hs4 : s x < 1 / 4 := by rw [hx]; nlinarith
  have hq := q_pos hs4
  set R := √(q x) with hR
  have hRpos : 0 < R := Real.sqrt_pos.2 hq
  have hR2 : R ^ 2 = q x := Real.sq_sqrt hq.le
  -- azimuth
  have hxx : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
    have : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
    rw [← this]; exact hq.ne'
  obtain ⟨ψ, hψ0, hψ1⟩ := exists_polar hxx
  have hsq : √(x 0 ^ 2 + x 1 ^ 2) = R := rfl
  rw [hsq] at hψ0 hψ1
  -- meridian angle
  set ξ := q x - 1
  set η := R * x 2
  have hξη : ξ ^ 2 + η ^ 2 = r ^ 2 := by
    rw [← hx]; unfold s; simp only [ξ, η]; rw [mul_pow, hR2]
  have hne : ξ ^ 2 + η ^ 2 ≠ 0 := by rw [hξη]; positivity
  obtain ⟨β, hβ0, hβ1⟩ := exists_polar hne
  rw [hξη, Real.sqrt_sq hr0.le] at hβ0 hβ1
  obtain ⟨θ, hθ⟩ := h.surjA (-β)
  refine ⟨(θ, ψ - g θ), ?_⟩
  have hrho : rho r (A θ) = R := by
    unfold rho; rw [hθ, cos_neg, ← hβ0]; simp only [ξ]; congr 1; ring
  apply ext3
  · simp only [chart, frame_apply0, hrho]; rw [hψ0]; ring_nf
  · simp only [chart, frame_apply1, hrho]; rw [hψ1]; ring_nf
  · simp only [chart, frame_apply2, zeta, hrho]
    rw [hθ, sin_neg]
    have h1 : r * sin β = R * x 2 := hβ1.symm
    rw [div_eq_iff hRpos.ne']
    linear_combination h1

theorem chart_eq_iff (hr0 : 0 < r) (hr1 : r < 1) (h : IsReparam A g A' g') (u v : ℝ × ℝ) :
    chart r A g u = chart r A g v ↔ SameAngle u.1 v.1 ∧ SameAngle u.2 v.2 := by
  constructor
  · intro huv
    have hq := congrArg q huv
    simp only [chart, q_frame] at hq
    have h2 := congrArg (fun x : E3 => x 2) huv
    simp only [chart, frame_apply2] at h2
    have hrho : rho r (A u.1) = rho r (A v.1) := by
      have h1 := rho_pos hr0.le hr1 (A u.1)
      have h2 := rho_pos hr0.le hr1 (A v.1)
      nlinarith
    have hcos : cos (A u.1) = cos (A v.1) := by
      have e1 := rho_sq hr0.le hr1 (A u.1)
      have e2 := rho_sq hr0.le hr1 (A v.1)
      rw [hrho] at e1
      have : r * cos (A u.1) = r * cos (A v.1) := by linarith
      exact mul_left_cancel₀ hr0.ne' this
    have hsin : sin (A u.1) = sin (A v.1) := by
      simp only [zeta, hrho] at h2
      have hP := rho_pos hr0.le hr1 (A v.1)
      rw [div_left_inj₀ hP.ne', neg_inj] at h2
      exact mul_left_cancel₀ hr0.ne' h2
    have hθ : SameAngle u.1 v.1 := h.sameAngle_iff.1 (sameAngle_of_cos_sin hcos hsin)
    refine ⟨hθ, ?_⟩
    have hg := h.g_eq_of_sameAngle hθ
    have h0 := congrArg (fun x : E3 => x 0) huv
    have h1 := congrArg (fun x : E3 => x 1) huv
    simp only [chart, frame_apply0, frame_apply1, hrho, hg, zero_mul, sub_zero, add_zero] at h0 h1
    have hP := (rho_pos hr0.le hr1 (A v.1)).ne'
    have hc := mul_left_cancel₀ hP h0
    have hs := mul_left_cancel₀ hP h1
    obtain ⟨k, hk⟩ := sameAngle_of_cos_sin hc hs
    exact ⟨k, by linarith⟩
  · rintro ⟨hθ, hφ⟩
    have hA := h.sameAngle_iff.2 hθ
    have hg := h.g_eq_of_sameAngle hθ
    have hψ : SameAngle (u.2 + g u.1) (v.2 + g v.1) := by
      obtain ⟨k, hk⟩ := hφ; exact ⟨k, by rw [hg]; linarith⟩
    have hc := cos_eq_of_sameAngle hA
    have hs := sin_eq_of_sameAngle hA
    have hcψ := cos_eq_of_sameAngle hψ
    have hsψ := sin_eq_of_sameAngle hψ
    have hrho : rho r (A u.1) = rho r (A v.1) := by simp only [rho, hc]
    have hzeta : zeta r (A u.1) = zeta r (A v.1) := by simp only [zeta, hs, hrho]
    simp only [chart, frame, hrho, hzeta, hcψ, hsψ]

theorem contDiff_chart (hr0 : 0 ≤ r) (hr1 : r < 1) (h : IsReparam A g A' g') :
    ContDiff ℝ 1 (chart r A g) := by
  have hA : ContDiff ℝ 1 fun u : ℝ × ℝ => A u.1 := h.contDiffA.comp contDiff_fst
  have hψ : ContDiff ℝ 1 fun u : ℝ × ℝ => u.2 + g u.1 :=
    contDiff_snd.add (h.contDiffg.comp contDiff_fst)
  have hP : ContDiff ℝ 1 fun u : ℝ × ℝ => rho r (A u.1) := (contDiff_rho hr0 hr1).comp hA
  have hZ : ContDiff ℝ 1 fun u : ℝ × ℝ => zeta r (A u.1) := (contDiff_zeta hr0 hr1).comp hA
  have hc : ContDiff ℝ 1 fun u : ℝ × ℝ => cos (u.2 + g u.1) := contDiff_cos.comp hψ
  have hs : ContDiff ℝ 1 fun u : ℝ × ℝ => sin (u.2 + g u.1) := contDiff_sin.comp hψ
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simp only [chart, frame]; simpa using hP.mul hc
  · simp only [chart, frame]; simpa using hP.mul hs
  · simp only [chart, frame]; simpa using hZ

theorem hasDerivAt_chart_fst (hr0 : 0 ≤ r) (hr1 : r < 1) (h : IsReparam A g A' g')
    (θ φ : ℝ) :
    HasDerivAt (fun θ => chart r A g (θ, φ))
      (frame (φ + g θ) (drho r (A θ) * A' θ) (rho r (A θ) * g' θ) (dzeta r (A θ) * A' θ)) θ := by
  have hP := (hasDerivAt_rho hr0 hr1 (A θ)).comp θ (h.derivA θ)
  have hZ := (hasDerivAt_zeta hr0 hr1 (A θ)).comp θ (h.derivA θ)
  have hψ := (h.derivg θ).const_add φ
  have hc := hψ.cos
  have hs := hψ.sin
  have := hasDerivAt_vec3 ((hP.mul hc).sub ((hasDerivAt_const θ (0 : ℝ)).mul hs))
    ((hP.mul hs).add ((hasDerivAt_const θ (0 : ℝ)).mul hc)) hZ
  refine HasDerivAt.congr_deriv this ?_
  apply ext3 <;> simp [frame] <;> ring

theorem hasDerivAt_chart_snd (θ φ : ℝ) :
    HasDerivAt (fun φ => chart r A g (θ, φ)) (frame (φ + g θ) 0 (rho r (A θ)) 0) φ := by
  have hψ := (hasDerivAt_id φ).add_const (g θ)
  have hc := hψ.cos
  have hs := hψ.sin
  have := hasDerivAt_vec3 (((hasDerivAt_const φ (rho r (A θ))).mul hc).sub
      ((hasDerivAt_const φ (0 : ℝ)).mul hs))
    (((hasDerivAt_const φ (rho r (A θ))).mul hs).add ((hasDerivAt_const φ (0 : ℝ)).mul hc))
    (hasDerivAt_const φ (zeta r (A θ)))
  refine HasDerivAt.congr_deriv this ?_
  apply ext3 <;> simp [frame]

theorem fderiv_chart_fst (hr0 : 0 ≤ r) (hr1 : r < 1) (h : IsReparam A g A' g') (u : ℝ × ℝ) :
    fderiv ℝ (chart r A g) u (1, 0) =
      frame (u.2 + g u.1) (drho r (A u.1) * A' u.1) (rho r (A u.1) * g' u.1)
        (dzeta r (A u.1) * A' u.1) := by
  rw [fderiv_prod_fst ((contDiff_chart hr0 hr1 h).differentiable one_ne_zero u)]
  exact (hasDerivAt_chart_fst hr0 hr1 h u.1 u.2).deriv

theorem fderiv_chart_snd (hr0 : 0 ≤ r) (hr1 : r < 1) (h : IsReparam A g A' g') (u : ℝ × ℝ) :
    fderiv ℝ (chart r A g) u (0, 1) = frame (u.2 + g u.1) 0 (rho r (A u.1)) 0 := by
  rw [fderiv_prod_snd ((contDiff_chart hr0 hr1 h).differentiable one_ne_zero u)]
  exact (hasDerivAt_chart_snd u.1 u.2).deriv

/-! ### The meridian identity behind both `c` rows -/

/-- The shared numerator `K ζ' - 2 ρ ζ ρ'` of the angular rows. -/
theorem meridian_numerator (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) :
    (4 * (rho r α ^ 2 - 1) + 2 * zeta r α ^ 2) * dzeta r α -
        2 * rho r α * zeta r α * drho r α =
      -((rho r α * (4 * (rho r α ^ 2 - 1) + 2 * zeta r α ^ 2)) ^ 2 +
          (2 * rho r α ^ 2 * zeta r α) ^ 2) / (4 * rho r α ^ 3) := by
  have hP := rho_pos hr0 hr1 α
  have hP2 := rho_sq hr0 hr1 α
  have hc : r * cos α = rho r α ^ 2 - 1 := by linarith
  unfold dzeta drho zeta
  rw [show -(r * cos α) = -(rho r α ^ 2 - 1) by rw [hc]]
  field_simp
  ring

end

end QS.FillingExample
