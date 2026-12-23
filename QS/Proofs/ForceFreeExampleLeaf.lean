module

public import QS.Proofs.ForceFreeExampleChart
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The joint chart of the force-free field on each level. On `lab = r²` the swirl is
`swr r = √(1 - 2 r²)`; the `φ` row is `(swr r, -1/4)`. The meridian runs with the weight
`wgt = (|∇lab|² + 16 swr²)/(ρ² σ)`, proportional to `|B|²/σ`, and the azimuth is shifted by
`g θ = (β θ - ∫₀^{A θ} b_α)/swr r`, so that both rows are constant: `(β, (-κ/128 - β/4)/swr r)`. -/

@[expose] public section

namespace QS.ForceFreeExample

open QS.FillingExample Real

noncomputable section

variable {r : ℝ}

/-- The swirl on the level `lab = r²`. -/
def swr (r : ℝ) : ℝ := √(1 - 2 * r ^ 2)

/-- The `b` row of the field along the meridian angle. -/
def bnum (r α : ℝ) : ℝ := -gd r α / (32 * rho r α ^ 2 * sig r α)

/-- The meridian weight. -/
def wgt (r α : ℝ) : ℝ := (gd r α + 16 * swr r ^ 2) / (rho r α ^ 2 * sig r α)

/-- The mean of `bnum` over a period. -/
def bet (r : ℝ) : ℝ := prim (bnum r) (2 * π) / (2 * π)

def ffA (r : ℝ) : ℝ → ℝ := reparam (wgt r)
def ffA' (r : ℝ) : ℝ → ℝ := reparamDeriv (wgt r)

/-- The azimuthal shift. -/
def ffG (r θ : ℝ) : ℝ := (bet r * θ - prim (bnum r) (ffA r θ)) / swr r
def ffG' (r θ : ℝ) : ℝ := (bet r - bnum r (ffA r θ) * ffA' r θ) / swr r

/-- The joint chart on the level `lab = r²`. -/
def leafChart (r : ℝ) : ℝ × ℝ → E3 := mchart r (ffA r) (ffG r)

/-- The normalizing constant of the meridian speed. -/
def kap (r : ℝ) : ℝ := prim (wgt r) (2 * π) / (2 * π)

theorem contDiff_prim' {f : ℝ → ℝ} (hf : Continuous f) : ContDiff ℝ 1 (prim f) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_prim hf x).differentiableAt, ?_⟩
  have : deriv (prim f) = f := funext fun x => (hasDerivAt_prim hf x).deriv
  rw [this]; exact hf

section

set_option linter.unusedSectionVars false

variable (hr0 : 0 < r) (hr1 : r < 1 / 2)
include hr0 hr1

theorem swr_pos : 0 < swr r := Real.sqrt_pos.2 (by nlinarith)

theorem swr_sq : swr r ^ 2 = 1 - 2 * r ^ 2 := Real.sq_sqrt (by nlinarith)

theorem continuous_gd : Continuous (gd r) := by
  have h1 := continuous_rho hr0.le (by linarith : r < 1)
  have h2 := continuous_zet hr0.le (by linarith : r < 1)
  unfold gd; fun_prop

theorem gd_periodic : Function.Periodic (gd r) (2 * π) := fun α => by
  simp only [gd, rho_periodic (r := r) α, zet_periodic (r := r) α]

theorem continuous_bnum : Continuous (bnum r) := by
  have h1 := continuous_rho hr0.le (by linarith : r < 1)
  have h2 := continuous_sig hr0.le (by linarith : r < 1)
  unfold bnum
  exact (continuous_gd hr0 hr1).neg.div (by fun_prop)
    fun α => by
      have := rho_pos hr0.le (by linarith : r < 1) α
      have := sig_pos hr0.le (by linarith : r < 1) α
      positivity

theorem bnum_periodic : Function.Periodic (bnum r) (2 * π) := fun α => by
  simp only [bnum, gd_periodic hr0 hr1 α, rho_periodic (r := r) α, sig_periodic (r := r) α]

theorem continuous_wgt : Continuous (wgt r) := by
  have h1 := continuous_rho hr0.le (by linarith : r < 1)
  have h2 := continuous_sig hr0.le (by linarith : r < 1)
  unfold wgt
  exact ((continuous_gd hr0 hr1).add continuous_const).div (by fun_prop)
    fun α => by
      have := rho_pos hr0.le (by linarith : r < 1) α
      have := sig_pos hr0.le (by linarith : r < 1) α
      positivity

theorem wgt_periodic : Function.Periodic (wgt r) (2 * π) := fun α => by
  simp only [wgt, gd_periodic hr0 hr1 α, rho_periodic (r := r) α, sig_periodic (r := r) α]

theorem wgt_pos (α : ℝ) : 0 < wgt r α := by
  have := rho_pos hr0.le (by linarith : r < 1) α
  have := sig_pos hr0.le (by linarith : r < 1) α
  have := gd_pos hr0 (by linarith : r < 1) α
  have := swr_pos hr0 hr1
  unfold wgt
  positivity

theorem isReparam_leaf : IsReparam (ffA r) (ffG r) (ffA' r) (ffG' r) := by
  have hw := continuous_wgt hr0 hr1
  have hp := wgt_periodic hr0 hr1
  have hpos := wgt_pos hr0 hr1
  have hn := continuous_bnum hr0 hr1
  have hnp := bnum_periodic hr0 hr1
  have hA := contDiff_reparam hw hp hpos
  exact {
    contDiffA := hA
    contDiffg := ((contDiff_const.mul contDiff_id).sub ((contDiff_prim' hn).comp hA)).div_const _
    derivA := hasDerivAt_reparam hw hp hpos
    derivg := fun θ => by
      have h1 := (hasDerivAt_id θ).const_mul (bet r)
      have h2 := (hasDerivAt_prim hn (ffA r θ)).comp θ (hasDerivAt_reparam hw hp hpos θ)
      refine ((h1.sub h2).div_const (swr r)).congr_deriv ?_
      simp only [ffG', ffA', ffA]; ring
    addA := reparam_add_int_mul hw hp hpos
    injA := (reparam_strictMono hw hp hpos).injective
    surjA := fun α => ⟨thetaOf (wgt r) α, reparam_thetaOf hw hp hpos α⟩
    perg := fun θ => by
      simp only [ffG]
      congr 1
      simp only [ffA, reparam_add_period hw hp hpos, prim_add_period hn hnp, bet]
      field_simp
      ring }

theorem kap_pos : 0 < kap r := by
  unfold kap
  exact div_pos (prim_period_pos (continuous_wgt hr0 hr1) (wgt_pos hr0 hr1)) (by positivity)

/-- The swirl along a meridian point of the level. -/
theorem swirl_meridian (ψ α : ℝ) : swirl (frame ψ (rho r α) 0 (zet r α)) = swr r := by
  unfold swirl swr; rw [lab_frame_meridian hr0.le (by linarith)]

end

theorem leafChart_apply (u : ℝ × ℝ) :
    leafChart r u = frame (u.2 + ffG r u.1) (rho r (ffA r u.1)) 0 (zet r (ffA r u.1)) := rfl

theorem boozer_leaf_fst (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    HasBoozerCoefficients field lab (leafChart r) (1, 0) (bet r)
      ((-(kap r) / 128 - bet r / 4) / swr r) := by
  have hr1' : r < 1 := by linarith
  have hw := continuous_wgt hr0 hr1
  have hp := wgt_periodic hr0 hr1
  have hpos := wgt_pos hr0 hr1
  have hF := swr_pos hr0 hr1
  intro u
  dsimp only
  rw [show fderiv ℝ (leafChart r) u (1, 0) = _ from
    fderiv_mchart_fst hr0.le hr1' (isReparam_leaf hr0 hr1) u, leafChart_apply,
    field_frame (rho_pos hr0.le hr1' _).ne', swirl_meridian hr0 hr1]
  have hnum := meridian_identity hr0.le hr1' (ffA r u.1)
  have hden := gd_pos hr0 hr1' (ffA r u.1)
  have hκ : ffA' r u.1 * ((gd r (ffA r u.1) + 16 * swr r ^ 2) /
      (rho r (ffA r u.1) ^ 2 * sig r (ffA r u.1))) = kap r := reparamDeriv_mul hw hp hpos u.1
  have hG : ffG' r u.1 = (bet r - -gd r (ffA r u.1) /
      (32 * rho r (ffA r u.1) ^ 2 * sig r (ffA r u.1)) * ffA' r u.1) / swr r := rfl
  set a := ffA r u.1
  set A' := ffA' r u.1
  set P := rho r a
  set Z := zet r a
  set S := sig r a
  have hP : 0 < P := rho_pos hr0.le hr1' a
  have hS : 0 < S := sig_pos hr0.le hr1' a
  refine ⟨?_, ?_⟩
  · rw [inner_frame]
    have e : (-2 * (2 - P ^ 2) * Z / P) * drho r a + (P ^ 2 - 1 - 2 * Z ^ 2) * dzet r a =
        (4 * P * (P ^ 2 - 1 - 2 * Z ^ 2) * dzet r a - 8 * (2 - P ^ 2) * Z * drho r a) / (4 * P) := by
      field_simp; ring
    rw [hnum] at e
    rw [hG]
    linear_combination (norm := skip) A' * e
    field_simp
    ring
  · rw [c_row_lab, show (4 * P * (P ^ 2 - 1 - 2 * Z ^ 2)) ^ 2 + (8 * (2 - P ^ 2) * Z) ^ 2 = gd r a
      from rfl]
    have e2 : 4 * P * (P ^ 2 - 1 - 2 * Z ^ 2) *
          (swr r / P * (dzet r a * A') - (P ^ 2 - 1 - 2 * Z ^ 2) * (P * ffG' r u.1)) +
        8 * (2 - P ^ 2) * Z * (-2 * (2 - P ^ 2) * Z / P * (P * ffG' r u.1) -
          swr r / P * (drho r a * A')) =
        swr r * A' / P * (4 * P * (P ^ 2 - 1 - 2 * Z ^ 2) * dzet r a -
          8 * (2 - P ^ 2) * Z * drho r a) - ffG' r u.1 * gd r a / 4 := by
      unfold gd; field_simp; ring
    rw [e2, hnum, ← hκ, hG]
    field_simp
    ring

theorem boozer_leaf_snd (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    HasBoozerCoefficients field lab (leafChart r) (0, 1) (swr r) (-1 / 4) := by
  have hr1' : r < 1 := by linarith
  intro u
  dsimp only
  rw [show fderiv ℝ (leafChart r) u (0, 1) = _ from
    fderiv_mchart_snd hr0.le hr1' (isReparam_leaf hr0 hr1) u, leafChart_apply,
    field_frame (rho_pos hr0.le hr1' _).ne', swirl_meridian hr0 hr1]
  have hden := gd_pos hr0 hr1' (ffA r u.1)
  set a := ffA r u.1
  set P := rho r a
  set Z := zet r a
  have hP : 0 < P := rho_pos hr0.le hr1' a
  refine ⟨?_, ?_⟩
  · rw [inner_frame]; field_simp; ring
  · rw [c_row_lab, show (4 * P * (P ^ 2 - 1 - 2 * Z ^ 2)) ^ 2 + (8 * (2 - P ^ 2) * Z) ^ 2 = gd r a
      from rfl, div_eq_iff hden.ne']
    unfold gd
    field_simp
    ring

theorem isJointChart_leaf (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    IsJointChart (leaf (dom \ Γ) lab (r ^ 2)) field lab (leafChart r) := by
  have hr1' : r < 1 := by linarith
  have hκ := kap_pos hr0 hr1
  have hF := swr_pos hr0 hr1
  have hdet : bet r * (-1 / 4) - swr r * ((-(kap r) / 128 - bet r / 4) / swr r) = kap r / 128 := by
    field_simp; ring
  exact {
    contDiff := contDiff_mchart hr0.le hr1' (isReparam_leaf hr0 hr1)
    range_eq := range_mchart hr0 hr1 (isReparam_leaf hr0 hr1)
    fibers := mchart_eq_iff hr0 hr1' (isReparam_leaf hr0 hr1)
    immersion := injective_of_boozer (boozer_leaf_fst hr0 hr1) (boozer_leaf_snd hr0 hr1)
      (by rw [hdet]; positivity)
    coefficients := ⟨bet r, swr r, (-(kap r) / 128 - bet r / 4) / swr r, -1 / 4,
      boozer_leaf_fst hr0 hr1, boozer_leaf_snd hr0 hr1⟩ }

/-- The strength along the leaf chart, as a function of the first angle. -/
def str (r θ : ℝ) : ℝ :=
  √((-2 * (2 - rho r (ffA r θ) ^ 2) * zet r (ffA r θ) / rho r (ffA r θ)) ^ 2 +
    (swr r / rho r (ffA r θ)) ^ 2 + (rho r (ffA r θ) ^ 2 - 1 - 2 * zet r (ffA r θ) ^ 2) ^ 2)

theorem hasPrimitivePhase_leaf (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    HasPrimitivePhase field (leafChart r) 1 0 (str r) := by
  have hr1' : r < 1 := by linarith
  have hw := continuous_wgt hr0 hr1
  have hp := wgt_periodic hr0 hr1
  have hpos := wgt_pos hr0 hr1
  have hF2 := swr_sq hr0 hr1
  refine ⟨by decide, fun θ => ?_, ?_, fun u => ?_⟩
  · simp only [str, ffA, reparam_add_period hw hp hpos,
      rho_periodic (r := r) (reparam (wgt r) θ), zet_periodic (r := r) (reparam (wgt r) θ)]
  · refine ⟨0, thetaOf (wgt r) π, ?_⟩
    have hA0 : ffA r 0 = 0 := reparam_zero hw hp hpos
    have hAπ : ffA r (thetaOf (wgt r) π) = π := reparam_thetaOf hw hp hpos π
    simp only [str, hA0, hAπ]
    have z0 : zet r 0 = 0 := by simp [zet]
    have zπ : zet r π = 0 := by simp [zet]
    have r0 : rho r 0 ^ 2 = 1 + r := by rw [rho_sq hr0.le hr1', cos_zero]; ring
    have rπ : rho r π ^ 2 = 1 - r := by rw [rho_sq hr0.le hr1', cos_pi]; ring
    have p0 := rho_pos hr0.le hr1' 0
    have pπ := rho_pos hr0.le hr1' π
    rw [z0, zπ]
    intro h
    have h2 := congrArg (fun x => x ^ 2) h
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), div_pow, div_pow, r0, rπ, hF2]
      at h2
    have hr2 : 0 < 1 - 2 * r ^ 2 := by nlinarith
    have h1r : 0 < 1 - r := by linarith
    field_simp at h2
    nlinarith
  · simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, sub_zero, str]
    rw [leafChart_apply, field_frame (rho_pos hr0.le hr1' _).ne', swirl_meridian hr0 hr1,
      norm_frame]

/-! ### Levels -/

theorem leaf_sqrt' {t : ℝ} (ht : t ∈ I) :
    leaf (dom \ Γ) lab t = leaf (dom \ Γ) lab (√t ^ 2) := by
  rw [Real.sq_sqrt ht.1.le]

theorem isConnected_leaf_dom {t : ℝ} (ht : t ∈ I) : IsConnected (leaf (dom \ Γ) lab t) := by
  obtain ⟨h0, h1⟩ := sqrt_bounds ht
  rw [leaf_sqrt' ht, ← (isJointChart_leaf h0 h1).range_eq]
  exact isConnected_range (isJointChart_leaf h0 h1).contDiff.continuous

/-- On each level, a primitive representation of the force-free field with phase `(1, 0)`. -/
theorem angular_leaf {t : ℝ} (ht : t ∈ I) :
    ∃ (X : ℝ × ℝ → E3) (M N : ℤ) (b : ℝ → ℝ),
      IsPrimitiveRepresentation (leaf (dom \ Γ) lab t) field lab X M N b := by
  obtain ⟨h0, h1⟩ := sqrt_bounds ht
  rw [leaf_sqrt' ht]
  exact ⟨leafChart √t, 1, 0, str √t, isJointChart_leaf h0 h1, hasPrimitivePhase_leaf h0 h1⟩

end

end QS.ForceFreeExample
