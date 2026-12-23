module

public import QS.Proofs.FillingExampleChart
public import QS.Defs.Curves
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The solid-torus chart of `U` and the magnetic axis of both fillings.
`solidChart (a, ξ, η) = (√(1 + ξ/2) cos a, √(1 + ξ/2) sin a, η / (2 √(1 + ξ/2)))` and
`s ∘ solidChart = (ξ² + η²)/4`; the axis is the unit circle in magnetic time. -/

@[expose] public section

namespace QS.FillingExample

open Real

noncomputable section

theorem frame_eq_zero_iff (ψ a b c : ℝ) : frame ψ a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have h2 := norm_sq_frame ψ a b c
    rw [h, norm_zero] at h2
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  · rintro ⟨rfl, rfl, rfl⟩
    apply ext3 <;> simp [frame]

theorem s_frame (ψ a b c : ℝ) : s (frame ψ a b c) = (a ^ 2 + b ^ 2 - 1) ^ 2 + (a ^ 2 + b ^ 2) * c ^ 2 := by
  unfold s; rw [q_frame, frame_apply2]

theorem hasDerivAt_frame {ψ P Z : ℝ → ℝ} {ψ' P' Z' t : ℝ} (hψ : HasDerivAt ψ ψ' t)
    (hP : HasDerivAt P P' t) (hZ : HasDerivAt Z Z' t) :
    HasDerivAt (fun h => frame (ψ h) (P h) 0 (Z h)) (frame (ψ t) P' (P t * ψ') Z') t := by
  have hc := hψ.cos
  have hs := hψ.sin
  have := hasDerivAt_vec3 ((hP.mul hc).sub ((hasDerivAt_const t (0 : ℝ)).mul hs))
    ((hP.mul hs).add ((hasDerivAt_const t (0 : ℝ)).mul hc)) hZ
  refine HasDerivAt.congr_deriv this ?_
  apply ext3 <;> simp [frame] <;> ring

/-! ### The solid chart -/

/-- The radius of the solid chart. -/
def solidR (u : ℝ × ℝ × ℝ) : ℝ := √(1 + u.2.1 / 2)

/-- A smooth embedding of the solid torus onto `U`. -/
def solidChart (u : ℝ × ℝ × ℝ) : E3 := frame u.1 (solidR u) 0 (u.2.2 / (2 * solidR u))

theorem isOpen_solidCover : IsOpen solidCover := by
  unfold solidCover
  exact isOpen_lt (by fun_prop) continuous_const

theorem solidCover_pos {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) : 0 < 1 + u.2.1 / 2 := by
  have h : u.2.1 ^ 2 + u.2.2 ^ 2 < 1 := hu
  nlinarith [sq_nonneg u.2.2, sq_nonneg (u.2.1 + 1)]

theorem solidR_pos {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) : 0 < solidR u :=
  Real.sqrt_pos.2 (solidCover_pos hu)

theorem solidR_sq {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) : solidR u ^ 2 = 1 + u.2.1 / 2 :=
  Real.sq_sqrt (solidCover_pos hu).le

theorem contDiffOn_solidR : ContDiffOn ℝ ⊤ solidR solidCover := by
  unfold solidR
  exact ContDiffOn.sqrt (by fun_prop) fun u hu => (solidCover_pos hu).ne'

theorem contDiffOn_solidChart : ContDiffOn ℝ ⊤ solidChart solidCover := by
  have hR := contDiffOn_solidR
  have hZ : ContDiffOn ℝ ⊤ (fun u : ℝ × ℝ × ℝ => u.2.2 / (2 * solidR u)) solidCover :=
    ContDiffOn.div (by fun_prop) (contDiffOn_const.mul hR) fun u hu =>
      (mul_pos two_pos (solidR_pos hu)).ne'
  rw [contDiffOn_piLp]
  intro i
  fin_cases i
  · show ContDiffOn ℝ ⊤ (fun u : ℝ × ℝ × ℝ => solidR u * cos u.1 - 0 * sin u.1) solidCover
    exact (hR.mul (by fun_prop)).sub (by fun_prop)
  · show ContDiffOn ℝ ⊤ (fun u : ℝ × ℝ × ℝ => solidR u * sin u.1 + 0 * cos u.1) solidCover
    exact (hR.mul (by fun_prop)).add (by fun_prop)
  · show ContDiffOn ℝ ⊤ (fun u : ℝ × ℝ × ℝ => u.2.2 / (2 * solidR u)) solidCover
    exact hZ

theorem s_solidChart {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) :
    s (solidChart u) = (u.2.1 ^ 2 + u.2.2 ^ 2) / 4 := by
  have hR := solidR_pos hu
  have hR2 := solidR_sq hu
  unfold solidChart
  rw [s_frame]
  field_simp
  rw [hR2]
  ring

theorem image_solidChart : solidChart '' solidCover = U := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    show s _ < 1 / 4
    rw [s_solidChart hu]
    have : u.2.1 ^ 2 + u.2.2 ^ 2 < 1 := hu
    linarith
  · intro x (hx : s x < 1 / 4)
    have hq := q_pos hx
    set R := √(q x)
    have hRpos : 0 < R := Real.sqrt_pos.2 hq
    have hR2 : R ^ 2 = q x := Real.sq_sqrt hq.le
    have hxx : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
      have : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
      rw [← this]; exact hq.ne'
    obtain ⟨ψ, hψ0, hψ1⟩ := exists_polar hxx
    have hsq : √(x 0 ^ 2 + x 1 ^ 2) = R := rfl
    rw [hsq] at hψ0 hψ1
    have hmem : (ψ, 2 * (q x - 1), 2 * R * x 2) ∈ solidCover := by
      show (2 * (q x - 1)) ^ 2 + (2 * R * x 2) ^ 2 < 1
      have : s x = (q x - 1) ^ 2 + q x * x 2 ^ 2 := rfl
      nlinarith
    refine ⟨_, hmem, ?_⟩
    have hsR : solidR (ψ, 2 * (q x - 1), 2 * R * x 2) = R := by
      unfold solidR; congr 1; simp only; ring
    unfold solidChart
    rw [hsR]
    apply ext3
    · rw [frame_apply0, hψ0]; ring
    · rw [frame_apply1, hψ1]; ring
    · rw [frame_apply2]; field_simp

theorem solidChart_eq_iff {u v : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) (hv : v ∈ solidCover) :
    solidChart u = solidChart v ↔ u.2 = v.2 ∧ SameAngle u.1 v.1 := by
  constructor
  · intro h
    have hq := congrArg q h
    simp only [solidChart, q_frame] at hq
    rw [show (0 : ℝ) ^ 2 = 0 by ring, add_zero, add_zero, solidR_sq hu, solidR_sq hv] at hq
    have hξ : u.2.1 = v.2.1 := by linarith
    have hR : solidR u = solidR v := by unfold solidR; rw [hξ]
    have h2 := congrArg (fun x : E3 => x 2) h
    simp only [solidChart, frame_apply2, hR] at h2
    have hRv := solidR_pos hv
    have hη : u.2.2 = v.2.2 := by
      field_simp at h2; linarith
    have h0 := congrArg (fun x : E3 => x 0) h
    have h1 := congrArg (fun x : E3 => x 1) h
    simp only [solidChart, frame_apply0, frame_apply1, hR, zero_mul, sub_zero, add_zero] at h0 h1
    refine ⟨Prod.ext hξ hη, sameAngle_of_cos_sin ?_ ?_⟩
    · exact mul_left_cancel₀ hRv.ne' h0
    · exact mul_left_cancel₀ hRv.ne' h1
  · rintro ⟨h2, h1⟩
    have hR : solidR u = solidR v := by unfold solidR; rw [h2]
    unfold solidChart
    rw [hR, h2, show frame u.1 = frame v.1 from by
      funext a b c; simp only [frame, cos_eq_of_sameAngle h1, sin_eq_of_sameAngle h1]]

theorem hasDerivAt_solidChart_line {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) (v : ℝ × ℝ × ℝ) :
    HasDerivAt (fun h : ℝ => solidChart (u + h • v))
      (frame u.1 (v.2.1 / 2 / (2 * solidR u)) (solidR u * v.1)
        ((v.2.2 * (2 * solidR u) - u.2.2 * (2 * (v.2.1 / 2 / (2 * solidR u)))) /
          (2 * solidR u) ^ 2)) 0 := by
  have hpos := solidCover_pos hu
  have hfun : (fun h : ℝ => solidChart (u + h • v)) = fun h =>
      frame (u.1 + h * v.1) (√(1 + (u.2.1 + h * v.2.1) / 2)) 0
        ((u.2.2 + h * v.2.2) / (2 * √(1 + (u.2.1 + h * v.2.1) / 2))) := by
    funext h; simp [solidChart, solidR]
  rw [hfun]
  have hψ : HasDerivAt (fun h : ℝ => u.1 + h * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add u.1
  have hin : HasDerivAt (fun h : ℝ => 1 + (u.2.1 + h * v.2.1) / 2) (v.2.1 / 2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add u.2.1).div_const 2
      |>.const_add 1
  have hP : HasDerivAt (fun h : ℝ => √(1 + (u.2.1 + h * v.2.1) / 2))
      (v.2.1 / 2 / (2 * solidR u)) 0 := by
    have := hin.sqrt (by simpa using hpos.ne')
    simpa [solidR] using this
  have hη : HasDerivAt (fun h : ℝ => u.2.2 + h * v.2.2) v.2.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add u.2.2
  have hden : HasDerivAt (fun h : ℝ => 2 * √(1 + (u.2.1 + h * v.2.1) / 2))
      (2 * (v.2.1 / 2 / (2 * solidR u))) 0 := hP.const_mul 2
  have hZ := hη.div hden (by simpa [solidR] using (mul_pos two_pos (solidR_pos hu)).ne')
  have := hasDerivAt_frame hψ hP hZ
  simpa [solidR] using this

theorem fderiv_solidChart {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ solidChart u v =
      frame u.1 (v.2.1 / 2 / (2 * solidR u)) (solidR u * v.1)
        ((v.2.2 * (2 * solidR u) - u.2.2 * (2 * (v.2.1 / 2 / (2 * solidR u)))) /
          (2 * solidR u) ^ 2) := by
  have hdiff : DifferentiableAt ℝ solidChart u :=
    (contDiffOn_solidChart.contDiffAt (isOpen_solidCover.mem_nhds hu)).differentiableAt
      (by simp)
  have hl : HasDerivAt (fun h : ℝ => u + h • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have h1 : HasFDerivAt solidChart (fderiv ℝ solidChart u) ((fun h : ℝ => u + h • v) 0) := by
    simpa using hdiff.hasFDerivAt
  have := h1.comp_hasDerivAt (0 : ℝ) hl
  exact this.unique (hasDerivAt_solidChart_line hu v)

theorem bijective_fderiv_solidChart {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) :
    Function.Bijective (fderiv ℝ solidChart u) := by
  have hR := solidR_pos hu
  have hinj : Function.Injective (fderiv ℝ solidChart u) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [fderiv_solidChart hu, frame_eq_zero_iff] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    have e1 : v.2.1 = 0 := by field_simp at h1; linarith
    have e2 : v.1 = 0 := (mul_eq_zero.1 h2).resolve_left hR.ne'
    rw [e1] at h3
    have e3 : v.2.2 = 0 := by
      field_simp at h3
      have h3' : v.2.2 * (4 * solidR u ^ 2) = 0 := by linarith
      exact (mul_eq_zero.1 h3').resolve_right (by positivity)
    ext <;> simp [e1, e2, e3]
  have hfin : Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ E3 := by simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := (fderiv ℝ solidChart u).toLinearMap)).1 hinj⟩

theorem isOpenSolidTorus_U : IsOpenSolidTorus U :=
  ⟨solidChart, contDiffOn_solidChart.of_le le_top, image_solidChart, fun _ hu => bijective_fderiv_solidChart hu,
    fun _ hu _ hv => solidChart_eq_iff hu hv⟩

/-! ### The axis -/

/-- The unit circle in magnetic time. -/
def axisCurve (t : ℝ) : E3 := frame t 1 0 0

theorem hasDerivAt_axisCurve (t : ℝ) : HasDerivAt axisCurve (frame t 0 1 0) t := by
  refine (hasDerivAt_frame (hasDerivAt_id t) (hasDerivAt_const t (1 : ℝ))
    (hasDerivAt_const t (0 : ℝ))).congr_deriv ?_
  simp

theorem isMagneticAxis_of {B : E3 → E3} (hB : ∀ t, B (frame t 1 0 0) = frame t 0 1 0) :
    IsMagneticAxis U Γ B := by
  refine ⟨Γ_subset_U, axisCurve, 2 * π, ⟨by positivity, fun t => ?_, ?_, ?_, fun t => ?_⟩, ?_,
    fun t => ?_⟩
  · simp [axisCurve, frame]
  · rw [contDiff_piLp]
    intro i
    fin_cases i
    · show ContDiff ℝ 1 fun t : ℝ => 1 * cos t - 0 * sin t
      fun_prop
    · show ContDiff ℝ 1 fun t : ℝ => 1 * sin t + 0 * cos t
      fun_prop
    · show ContDiff ℝ 1 fun _ : ℝ => (0 : ℝ)
      fun_prop
  · intro a ha b hb hab
    have h0 := congrArg (fun x : E3 => x 0) hab
    have h1 := congrArg (fun x : E3 => x 1) hab
    simp [axisCurve, frame] at h0 h1
    exact eq_of_sameAngle_Ico ha hb (sameAngle_of_cos_sin h0 h1)
  · rw [(hasDerivAt_axisCurve t).deriv]
    exact frame_ne_zero (by norm_num)
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      show q (frame t 1 0 0) = 1 ∧ (frame t 1 0 0) 2 = 0
      rw [q_frame, frame_apply2]; norm_num
    · rintro ⟨hq, hz⟩
      have hxx : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
        have : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
        rw [← this, hq]; norm_num
      obtain ⟨ψ, hψ0, hψ1⟩ := exists_polar hxx
      have hsq : √(x 0 ^ 2 + x 1 ^ 2) = 1 := by
        have : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
        rw [← this, hq, Real.sqrt_one]
      rw [hsq] at hψ0 hψ1
      refine ⟨ψ, ?_⟩
      apply ext3
      · rw [axisCurve, frame_apply0, hψ0]; ring
      · rw [axisCurve, frame_apply1, hψ1]; ring
      · rw [axisCurve, frame_apply2, hz]
  · rw [(hasDerivAt_axisCurve t).deriv, axisCurve, hB]

end

end QS.FillingExample
