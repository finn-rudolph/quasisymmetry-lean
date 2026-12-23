module

public import QS.Proofs.ForceFreeExampleSolid
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Leaf charts of the force-free example. In the disk coordinates
`(q - 1, 2 √(2 - q) z) = (r cos α, -r sin α)` the meridian of the level `lab = r²` is
`α ↦ (rho r α, zet r α)` in `(R, z)`, with `rho r α = √(1 + r cos α)`,
`sig r α = √(1 - r cos α) = √(2 - ρ²)` and `zet r α = -r sin α / (2 sig r α)`.
`mchart r A g (θ, φ)` puts the meridian angle `A θ` at azimuth `φ + g θ`. -/

@[expose] public section

namespace QS.ForceFreeExample

open QS.FillingExample Real

noncomputable section

/-! ### The meridian -/

/-- `√(2 - ρ²)` on the meridian. -/
def sig (r α : ℝ) : ℝ := √(1 - r * cos α)

/-- The derivative of `sig r`. -/
def dsig (r α : ℝ) : ℝ := r * sin α / (2 * sig r α)

/-- Height on the meridian. -/
def zet (r α : ℝ) : ℝ := -(r * sin α) / (2 * sig r α)

/-- The derivative of `zet r`. -/
def dzet (r α : ℝ) : ℝ :=
  (-(r * cos α) * (2 * sig r α) - -(r * sin α) * (2 * dsig r α)) / (2 * sig r α) ^ 2

variable {r : ℝ}

theorem one_sub_pos (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) : 0 < 1 - r * cos α := by
  have := cos_le_one α
  nlinarith

theorem sig_pos (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) : 0 < sig r α :=
  Real.sqrt_pos.2 (one_sub_pos hr0 hr1 α)

theorem sig_sq (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) : sig r α ^ 2 = 1 - r * cos α :=
  Real.sq_sqrt (one_sub_pos hr0 hr1 α).le

theorem hasDerivAt_sig (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) :
    HasDerivAt (sig r) (dsig r α) α := by
  have h := (((hasDerivAt_cos α).const_mul r).const_sub 1).sqrt (one_sub_pos hr0 hr1 α).ne'
  refine HasDerivAt.congr_deriv h ?_
  unfold dsig sig; ring

theorem hasDerivAt_zet (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) :
    HasDerivAt (zet r) (dzet r α) α := by
  have h := ((hasDerivAt_sin α).const_mul r).neg
  have := h.div ((hasDerivAt_sig hr0 hr1 α).const_mul 2)
    (mul_pos two_pos (sig_pos hr0 hr1 α)).ne'
  refine HasDerivAt.congr_deriv this ?_
  unfold dzet; simp only [Pi.neg_apply]

theorem contDiff_sig (hr0 : 0 ≤ r) (hr1 : r < 1) : ContDiff ℝ 1 (sig r) := by
  unfold sig
  exact (contDiff_const.sub (contDiff_const.mul contDiff_cos)).sqrt
    fun α => (one_sub_pos hr0 hr1 α).ne'

theorem contDiff_zet (hr0 : 0 ≤ r) (hr1 : r < 1) : ContDiff ℝ 1 (zet r) := by
  unfold zet
  exact (contDiff_const.mul contDiff_sin).neg.div (contDiff_const.mul (contDiff_sig hr0 hr1))
    fun α => (mul_pos two_pos (sig_pos hr0 hr1 α)).ne'

theorem continuous_sig (hr0 : 0 ≤ r) (hr1 : r < 1) : Continuous (sig r) :=
  (contDiff_sig hr0 hr1).continuous

theorem continuous_zet (hr0 : 0 ≤ r) (hr1 : r < 1) : Continuous (zet r) :=
  (contDiff_zet hr0 hr1).continuous

theorem sig_add_int_mul (α : ℝ) (k : ℤ) : sig r (α + k * (2 * π)) = sig r α := by
  simp only [sig, (cos_periodic.int_mul k) α]

theorem zet_add_int_mul (α : ℝ) (k : ℤ) : zet r (α + k * (2 * π)) = zet r α := by
  simp only [zet, sig_add_int_mul, (sin_periodic.int_mul k) α]

theorem sig_periodic : Function.Periodic (sig r) (2 * π) := fun α => by
  simpa using sig_add_int_mul (r := r) α 1

theorem zet_periodic : Function.Periodic (zet r) (2 * π) := fun α => by
  simpa using zet_add_int_mul (r := r) α 1

/-- The label on a meridian point. -/
theorem lab_frame_meridian (hr0 : 0 ≤ r) (hr1 : r < 1) (ψ α : ℝ) :
    lab (frame ψ (rho r α) 0 (zet r α)) = r ^ 2 := by
  have hS := sig_pos hr0 hr1 α
  have hP2 := rho_sq hr0 hr1 α
  have hS2 := sig_sq hr0 hr1 α
  rw [lab_frame, hP2]
  have e : 2 - (1 + r * cos α + 0 ^ 2) = sig r α ^ 2 := by rw [hS2]; ring
  rw [e, zet]
  field_simp
  linear_combination 4 * r ^ 2 * sin_sq_add_cos_sq α

theorem q_frame_meridian (hr0 : 0 ≤ r) (hr1 : r < 1) (ψ α : ℝ) :
    q (frame ψ (rho r α) 0 (zet r α)) = 1 + r * cos α := by
  rw [q_frame, rho_sq hr0 hr1 α]; ring

/-! ### Charts -/

/-- The chart: meridian angle `A θ` at azimuth `φ + g θ`. -/
def mchart (r : ℝ) (A g : ℝ → ℝ) (u : ℝ × ℝ) : E3 :=
  frame (u.2 + g u.1) (rho r (A u.1)) 0 (zet r (A u.1))

variable {A g A' g' : ℝ → ℝ}

theorem sq_mem_I' {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) : r ^ 2 ∈ I :=
  ⟨by positivity, by nlinarith⟩

theorem mchart_mem_leaf (hr0 : 0 < r) (hr1 : r < 1 / 2) (u : ℝ × ℝ) :
    mchart r A g u ∈ leaf (dom \ Γ) lab (r ^ 2) := by
  rw [leaf_dom_eq (sq_mem_I' hr0 hr1)]
  refine ⟨?_, lab_frame_meridian hr0.le (by linarith) _ _⟩
  unfold mchart
  rw [q_frame_meridian hr0.le (by linarith)]
  have := cos_le_one (A u.1)
  nlinarith

theorem range_mchart (hr0 : 0 < r) (hr1 : r < 1 / 2) (h : IsReparam A g A' g') :
    Set.range (mchart r A g) = leaf (dom \ Γ) lab (r ^ 2) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩; exact mchart_mem_leaf hr0 hr1 u
  rw [leaf_dom_eq (sq_mem_I' hr0 hr1)]
  rintro x ⟨hq2, hx⟩
  have hs4 : lab x < 1 / 4 := by rw [hx]; nlinarith
  have hb := dom_q_bounds hq2 hs4
  have hq : 0 < q x := by linarith
  set R := √(q x) with hR
  have hRpos : 0 < R := Real.sqrt_pos.2 hq
  have hR2 : R ^ 2 = q x := Real.sq_sqrt hq.le
  set S := √(2 - q x) with hS
  have hSpos : 0 < S := Real.sqrt_pos.2 (by linarith)
  have hS2 : S ^ 2 = 2 - q x := Real.sq_sqrt (by linarith)
  -- azimuth
  have hxx : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
    have : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
    rw [← this]; exact hq.ne'
  obtain ⟨ψ, hψ0, hψ1⟩ := exists_polar hxx
  have hsq : √(x 0 ^ 2 + x 1 ^ 2) = R := rfl
  rw [hsq] at hψ0 hψ1
  -- meridian angle
  set ξ := q x - 1
  set η := 2 * S * x 2
  have hξη : ξ ^ 2 + η ^ 2 = r ^ 2 := by
    rw [← hx]; unfold lab; simp only [ξ, η]
    rw [show (2 * S * x 2) ^ 2 = 4 * S ^ 2 * x 2 ^ 2 by ring, hS2]
  have hne : ξ ^ 2 + η ^ 2 ≠ 0 := by rw [hξη]; positivity
  obtain ⟨β, hβ0, hβ1⟩ := exists_polar hne
  rw [hξη, Real.sqrt_sq hr0.le] at hβ0 hβ1
  obtain ⟨θ, hθ⟩ := h.surjA (-β)
  refine ⟨(θ, ψ - g θ), ?_⟩
  have hrho : rho r (A θ) = R := by
    unfold rho; rw [hθ, cos_neg, ← hβ0]; simp only [ξ]; congr 1; ring
  have hsig : sig r (A θ) = S := by
    unfold sig; rw [hθ, cos_neg, ← hβ0]; simp only [ξ]; congr 1; ring
  apply ext3
  · simp only [mchart, frame_apply0, hrho]; rw [hψ0]; ring_nf
  · simp only [mchart, frame_apply1, hrho]; rw [hψ1]; ring_nf
  · simp only [mchart, frame_apply2, zet, hsig]
    rw [hθ, sin_neg]
    have h1 : r * sin β = 2 * S * x 2 := hβ1.symm
    rw [div_eq_iff (by positivity)]
    linear_combination h1

theorem mchart_eq_iff (hr0 : 0 < r) (hr1 : r < 1) (h : IsReparam A g A' g') (u v : ℝ × ℝ) :
    mchart r A g u = mchart r A g v ↔ SameAngle u.1 v.1 ∧ SameAngle u.2 v.2 := by
  constructor
  · intro huv
    have hq := congrArg q huv
    simp only [mchart, q_frame] at hq
    have h2 := congrArg (fun x : E3 => x 2) huv
    simp only [mchart, frame_apply2] at h2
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
    have hsig : sig r (A u.1) = sig r (A v.1) := by simp only [sig, hcos]
    have hsin : sin (A u.1) = sin (A v.1) := by
      simp only [zet, hsig] at h2
      have hS := sig_pos hr0.le hr1 (A v.1)
      rw [div_left_inj₀ (by positivity), neg_inj] at h2
      exact mul_left_cancel₀ hr0.ne' h2
    have hθ : SameAngle u.1 v.1 := h.sameAngle_iff.1 (sameAngle_of_cos_sin hcos hsin)
    refine ⟨hθ, ?_⟩
    have hg := h.g_eq_of_sameAngle hθ
    have h0 := congrArg (fun x : E3 => x 0) huv
    have h1 := congrArg (fun x : E3 => x 1) huv
    simp only [mchart, frame_apply0, frame_apply1, hrho, hg, zero_mul, sub_zero, add_zero] at h0 h1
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
    have hzet : zet r (A u.1) = zet r (A v.1) := by simp only [zet, sig, hs, hc]
    simp only [mchart, frame, hrho, hzet, hcψ, hsψ]

theorem contDiff_mchart (hr0 : 0 ≤ r) (hr1 : r < 1) (h : IsReparam A g A' g') :
    ContDiff ℝ 1 (mchart r A g) := by
  have hA : ContDiff ℝ 1 fun u : ℝ × ℝ => A u.1 := h.contDiffA.comp contDiff_fst
  have hψ : ContDiff ℝ 1 fun u : ℝ × ℝ => u.2 + g u.1 :=
    contDiff_snd.add (h.contDiffg.comp contDiff_fst)
  have hP : ContDiff ℝ 1 fun u : ℝ × ℝ => rho r (A u.1) := (contDiff_rho hr0 hr1).comp hA
  have hZ : ContDiff ℝ 1 fun u : ℝ × ℝ => zet r (A u.1) := (contDiff_zet hr0 hr1).comp hA
  have hc : ContDiff ℝ 1 fun u : ℝ × ℝ => cos (u.2 + g u.1) := contDiff_cos.comp hψ
  have hs : ContDiff ℝ 1 fun u : ℝ × ℝ => sin (u.2 + g u.1) := contDiff_sin.comp hψ
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simp only [mchart, frame]; simpa using hP.mul hc
  · simp only [mchart, frame]; simpa using hP.mul hs
  · simp only [mchart, frame]; simpa using hZ

theorem hasDerivAt_mchart_fst (hr0 : 0 ≤ r) (hr1 : r < 1) (h : IsReparam A g A' g')
    (θ φ : ℝ) :
    HasDerivAt (fun θ => mchart r A g (θ, φ))
      (frame (φ + g θ) (drho r (A θ) * A' θ) (rho r (A θ) * g' θ) (dzet r (A θ) * A' θ)) θ :=
  hasDerivAt_frame ((h.derivg θ).const_add φ) ((hasDerivAt_rho hr0 hr1 (A θ)).comp θ (h.derivA θ))
    ((hasDerivAt_zet hr0 hr1 (A θ)).comp θ (h.derivA θ))

theorem hasDerivAt_mchart_snd (θ φ : ℝ) :
    HasDerivAt (fun φ => mchart r A g (θ, φ)) (frame (φ + g θ) 0 (rho r (A θ)) 0) φ := by
  have := hasDerivAt_frame ((hasDerivAt_id' φ).add_const (g θ))
    (hasDerivAt_const φ (rho r (A θ))) (hasDerivAt_const φ (zet r (A θ)))
  refine HasDerivAt.congr_deriv this ?_
  simp

theorem fderiv_mchart_fst (hr0 : 0 ≤ r) (hr1 : r < 1) (h : IsReparam A g A' g') (u : ℝ × ℝ) :
    fderiv ℝ (mchart r A g) u (1, 0) =
      frame (u.2 + g u.1) (drho r (A u.1) * A' u.1) (rho r (A u.1) * g' u.1)
        (dzet r (A u.1) * A' u.1) := by
  rw [fderiv_prod_fst ((contDiff_mchart hr0 hr1 h).differentiable one_ne_zero u)]
  exact (hasDerivAt_mchart_fst hr0 hr1 h u.1 u.2).deriv

theorem fderiv_mchart_snd (hr0 : 0 ≤ r) (hr1 : r < 1) (h : IsReparam A g A' g') (u : ℝ × ℝ) :
    fderiv ℝ (mchart r A g) u (0, 1) = frame (u.2 + g u.1) 0 (rho r (A u.1)) 0 := by
  rw [fderiv_prod_snd ((contDiff_mchart hr0 hr1 h).differentiable one_ne_zero u)]
  exact (hasDerivAt_mchart_snd u.1 u.2).deriv

/-! ### The meridian identity -/

/-- `|∇ lab|²` along the meridian. -/
def gd (r α : ℝ) : ℝ :=
  (4 * rho r α * (rho r α ^ 2 - 1 - 2 * zet r α ^ 2)) ^ 2 + (8 * (2 - rho r α ^ 2) * zet r α) ^ 2

/-- The cross product of `∇ lab` with the meridian tangent: `lab_R ζ' - lab_z ρ' = -|∇ lab|²/(8 ρ σ)`. -/
theorem meridian_identity (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) :
    4 * rho r α * (rho r α ^ 2 - 1 - 2 * zet r α ^ 2) * dzet r α -
        8 * (2 - rho r α ^ 2) * zet r α * drho r α =
      -gd r α / (8 * rho r α * sig r α) := by
  have hP := rho_pos hr0 hr1 α
  have hS := sig_pos hr0 hr1 α
  have hP2 := rho_sq hr0 hr1 α
  have hS2 := sig_sq hr0 hr1 α
  have e1 : rho r α ^ 2 - 1 = r * cos α := by linarith
  have e2 : 2 - rho r α ^ 2 = sig r α ^ 2 := by linarith
  unfold gd
  rw [e1, e2]
  unfold dzet dsig drho zet
  field_simp
  ring

theorem gd_pos (hr0 : 0 < r) (hr1 : r < 1) (α : ℝ) : 0 < gd r α := by
  have hP := rho_pos hr0.le hr1 α
  have hS := sig_pos hr0.le hr1 α
  have hP2 := rho_sq hr0.le hr1 α
  have hS2 := sig_sq hr0.le hr1 α
  have e1 : rho r α ^ 2 - 1 = r * cos α := by linarith
  have e2 : 2 - rho r α ^ 2 = sig r α ^ 2 := by linarith
  unfold gd
  rw [e1, e2]
  rcases eq_or_ne (sin α) 0 with hs | hs
  · have hc : cos α ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq α]
    have hz : zet r α = 0 := by simp [zet, hs]
    rw [hz]
    have hc0 : cos α ≠ 0 := by intro h; rw [h] at hc; norm_num at hc
    have : 4 * rho r α * (r * cos α - 2 * 0 ^ 2) ≠ 0 := by
      rw [show r * cos α - 2 * 0 ^ 2 = r * cos α by ring]; positivity
    positivity
  · have hz : zet r α ≠ 0 := by
      unfold zet
      exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero hr0.ne' hs)) (by positivity)
    have : 8 * sig r α ^ 2 * zet r α ≠ 0 := by positivity
    positivity

end

end QS.ForceFreeExample
