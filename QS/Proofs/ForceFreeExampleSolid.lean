module

public import QS.Proofs.ForceFreeExampleField
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The solid-torus chart of `dom` and the magnetic axis of the force-free example.
`solChart (a, ξ, η) = frame a √(1 + ξ/2) 0 (η / (4 √(1 - ξ/2)))` and
`lab ∘ solChart = (ξ² + η²)/4`. The axis is the unit circle in magnetic time, since the field
is `e_φ` on `Γ`. -/

@[expose] public section

namespace QS.ForceFreeExample

open QS.FillingExample Real

noncomputable section

/-- The cylindrical radius of the solid chart. -/
def solR (u : ℝ × ℝ × ℝ) : ℝ := √(1 + u.2.1 / 2)

/-- `√(2 - q)` along the solid chart. -/
def solS (u : ℝ × ℝ × ℝ) : ℝ := √(1 - u.2.1 / 2)

/-- A smooth embedding of the solid torus onto `dom`. -/
def solChart (u : ℝ × ℝ × ℝ) : E3 := frame u.1 (solR u) 0 (u.2.2 / (4 * solS u))

theorem solidCover_lt {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) : u.2.1 < 1 := by
  have h : u.2.1 ^ 2 + u.2.2 ^ 2 < 1 := hu
  nlinarith [sq_nonneg u.2.2, sq_nonneg (u.2.1 - 1)]

theorem solidCover_pos' {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) : 0 < 1 - u.2.1 / 2 := by
  have := solidCover_lt hu; linarith

theorem solR_pos {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) : 0 < solR u :=
  Real.sqrt_pos.2 (solidCover_pos hu)

theorem solS_pos {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) : 0 < solS u :=
  Real.sqrt_pos.2 (solidCover_pos' hu)

theorem solR_sq {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) : solR u ^ 2 = 1 + u.2.1 / 2 :=
  Real.sq_sqrt (solidCover_pos hu).le

theorem solS_sq {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) : solS u ^ 2 = 1 - u.2.1 / 2 :=
  Real.sq_sqrt (solidCover_pos' hu).le

theorem contDiffOn_solR : ContDiffOn ℝ ⊤ solR solidCover := by
  unfold solR
  exact ContDiffOn.sqrt (by fun_prop) fun u hu => (solidCover_pos hu).ne'

theorem contDiffOn_solS : ContDiffOn ℝ ⊤ solS solidCover := by
  unfold solS
  exact ContDiffOn.sqrt (by fun_prop) fun u hu => (solidCover_pos' hu).ne'

theorem contDiffOn_solChart : ContDiffOn ℝ ⊤ solChart solidCover := by
  have hR := contDiffOn_solR
  have hZ : ContDiffOn ℝ ⊤ (fun u : ℝ × ℝ × ℝ => u.2.2 / (4 * solS u)) solidCover :=
    ContDiffOn.div (by fun_prop) (contDiffOn_const.mul contDiffOn_solS) fun u hu =>
      (mul_pos four_pos (solS_pos hu)).ne'
  rw [contDiffOn_piLp]
  intro i
  fin_cases i
  · show ContDiffOn ℝ ⊤ (fun u : ℝ × ℝ × ℝ => solR u * cos u.1 - 0 * sin u.1) solidCover
    exact (hR.mul (by fun_prop)).sub (by fun_prop)
  · show ContDiffOn ℝ ⊤ (fun u : ℝ × ℝ × ℝ => solR u * sin u.1 + 0 * cos u.1) solidCover
    exact (hR.mul (by fun_prop)).add (by fun_prop)
  · show ContDiffOn ℝ ⊤ (fun u : ℝ × ℝ × ℝ => u.2.2 / (4 * solS u)) solidCover
    exact hZ

theorem q_solChart {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) : q (solChart u) = 1 + u.2.1 / 2 := by
  unfold solChart; rw [q_frame, ← solR_sq hu]; ring

theorem lab_solChart {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) :
    lab (solChart u) = (u.2.1 ^ 2 + u.2.2 ^ 2) / 4 := by
  have hS := solS_pos hu
  have hS2 := solS_sq hu
  have hR2 := solR_sq hu
  unfold solChart
  rw [lab_frame, hR2]
  have h2 : 2 - (1 + u.2.1 / 2 + 0 ^ 2) = solS u ^ 2 := by rw [hS2]; ring
  rw [h2]
  field_simp
  ring

theorem image_solChart : solChart '' solidCover = dom := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [q_solChart hu]; linarith [solidCover_lt hu]
    · rw [lab_solChart hu]
      have : u.2.1 ^ 2 + u.2.2 ^ 2 < 1 := hu
      linarith
  · rintro x ⟨hq2, hx⟩
    have hb := dom_q_bounds hq2 hx
    have hq : 0 < q x := by linarith
    set R := √(q x)
    have hRpos : 0 < R := Real.sqrt_pos.2 hq
    have hR2 : R ^ 2 = q x := Real.sq_sqrt hq.le
    set S := √(2 - q x)
    have hSpos : 0 < S := Real.sqrt_pos.2 (by linarith)
    have hS2 : S ^ 2 = 2 - q x := Real.sq_sqrt (by linarith)
    have hxx : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
      have : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
      rw [← this]; exact hq.ne'
    obtain ⟨ψ, hψ0, hψ1⟩ := exists_polar hxx
    have hsq : √(x 0 ^ 2 + x 1 ^ 2) = R := rfl
    rw [hsq] at hψ0 hψ1
    have hmem : (ψ, 2 * (q x - 1), 4 * S * x 2) ∈ solidCover := by
      show (2 * (q x - 1)) ^ 2 + (4 * S * x 2) ^ 2 < 1
      have : lab x = (q x - 1) ^ 2 + 4 * (2 - q x) * x 2 ^ 2 := rfl
      have e : (4 * S * x 2) ^ 2 = 16 * S ^ 2 * x 2 ^ 2 := by ring
      rw [e, hS2]
      nlinarith
    refine ⟨_, hmem, ?_⟩
    have hsR : solR (ψ, 2 * (q x - 1), 4 * S * x 2) = R := by
      unfold solR; congr 1; simp only; ring
    have hsS : solS (ψ, 2 * (q x - 1), 4 * S * x 2) = S := by
      unfold solS; congr 1; simp only; ring
    unfold solChart
    rw [hsR, hsS]
    apply ext3
    · rw [frame_apply0, hψ0]; ring
    · rw [frame_apply1, hψ1]; ring
    · rw [frame_apply2]; field_simp

theorem solChart_eq_iff {u v : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) (hv : v ∈ solidCover) :
    solChart u = solChart v ↔ u.2 = v.2 ∧ SameAngle u.1 v.1 := by
  constructor
  · intro h
    have hq := congrArg q h
    rw [q_solChart hu, q_solChart hv] at hq
    have hξ : u.2.1 = v.2.1 := by linarith
    have hR : solR u = solR v := by unfold solR; rw [hξ]
    have hS : solS u = solS v := by unfold solS; rw [hξ]
    have h2 := congrArg (fun x : E3 => x 2) h
    simp only [solChart, frame_apply2, hS] at h2
    have hSv := solS_pos hv
    have hη : u.2.2 = v.2.2 := by
      field_simp at h2; linarith
    have h0 := congrArg (fun x : E3 => x 0) h
    have h1 := congrArg (fun x : E3 => x 1) h
    simp only [solChart, frame_apply0, frame_apply1, hR, zero_mul, sub_zero, add_zero] at h0 h1
    have hRv := solR_pos hv
    refine ⟨Prod.ext hξ hη, sameAngle_of_cos_sin ?_ ?_⟩
    · exact mul_left_cancel₀ hRv.ne' h0
    · exact mul_left_cancel₀ hRv.ne' h1
  · rintro ⟨h2, h1⟩
    have hR : solR u = solR v := by unfold solR; rw [h2]
    have hS : solS u = solS v := by unfold solS; rw [h2]
    unfold solChart
    rw [hR, hS, h2, show frame u.1 = frame v.1 from by
      funext a b c; simp only [frame, cos_eq_of_sameAngle h1, sin_eq_of_sameAngle h1]]

theorem hasDerivAt_solChart_line {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) (v : ℝ × ℝ × ℝ) :
    HasDerivAt (fun h : ℝ => solChart (u + h • v))
      (frame u.1 (v.2.1 / 2 / (2 * solR u)) (solR u * v.1)
        ((v.2.2 * (4 * solS u) - u.2.2 * (4 * (-(v.2.1 / 2) / (2 * solS u)))) /
          (4 * solS u) ^ 2)) 0 := by
  have hpos := solidCover_pos hu
  have hpos' := solidCover_pos' hu
  have hfun : (fun h : ℝ => solChart (u + h • v)) = fun h =>
      frame (u.1 + h * v.1) (√(1 + (u.2.1 + h * v.2.1) / 2)) 0
        ((u.2.2 + h * v.2.2) / (4 * √(1 - (u.2.1 + h * v.2.1) / 2))) := by
    funext h; simp [solChart, solR, solS]
  rw [hfun]
  have hψ : HasDerivAt (fun h : ℝ => u.1 + h * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add u.1
  have hlin : HasDerivAt (fun h : ℝ => (u.2.1 + h * v.2.1) / 2) (v.2.1 / 2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add u.2.1).div_const 2
  have hP : HasDerivAt (fun h : ℝ => √(1 + (u.2.1 + h * v.2.1) / 2))
      (v.2.1 / 2 / (2 * solR u)) 0 := by
    have := (hlin.const_add 1).sqrt (by simpa using hpos.ne')
    simpa [solR] using this
  have hS : HasDerivAt (fun h : ℝ => √(1 - (u.2.1 + h * v.2.1) / 2))
      (-(v.2.1 / 2) / (2 * solS u)) 0 := by
    have := (hlin.const_sub 1).sqrt (by simpa using hpos'.ne')
    simpa [solS] using this
  have hη : HasDerivAt (fun h : ℝ => u.2.2 + h * v.2.2) v.2.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add u.2.2
  have hden : HasDerivAt (fun h : ℝ => 4 * √(1 - (u.2.1 + h * v.2.1) / 2))
      (4 * (-(v.2.1 / 2) / (2 * solS u))) 0 := hS.const_mul 4
  have hZ := hη.div hden (by simpa [solS] using (mul_pos four_pos (solS_pos hu)).ne')
  have := hasDerivAt_frame hψ hP hZ
  simpa [solR, solS] using this

theorem fderiv_solChart {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ solChart u v =
      frame u.1 (v.2.1 / 2 / (2 * solR u)) (solR u * v.1)
        ((v.2.2 * (4 * solS u) - u.2.2 * (4 * (-(v.2.1 / 2) / (2 * solS u)))) /
          (4 * solS u) ^ 2) := by
  have hdiff : DifferentiableAt ℝ solChart u :=
    (contDiffOn_solChart.contDiffAt (isOpen_solidCover.mem_nhds hu)).differentiableAt
      (by simp)
  have hl : HasDerivAt (fun h : ℝ => u + h • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have h1 : HasFDerivAt solChart (fderiv ℝ solChart u) ((fun h : ℝ => u + h • v) 0) := by
    simpa using hdiff.hasFDerivAt
  have := h1.comp_hasDerivAt (0 : ℝ) hl
  exact this.unique (hasDerivAt_solChart_line hu v)

theorem bijective_fderiv_solChart {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) :
    Function.Bijective (fderiv ℝ solChart u) := by
  have hR := solR_pos hu
  have hS := solS_pos hu
  have hinj : Function.Injective (fderiv ℝ solChart u) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [fderiv_solChart hu, frame_eq_zero_iff] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    have e1 : v.2.1 = 0 := by field_simp at h1; linarith
    have e2 : v.1 = 0 := (mul_eq_zero.1 h2).resolve_left hR.ne'
    rw [e1] at h3
    have e3 : v.2.2 = 0 := by
      have h3' : v.2.2 * (4 * solS u) = 0 := by
        have hd : (4 * solS u) ^ 2 ≠ 0 := by positivity
        have := (div_eq_zero_iff.1 h3).resolve_right hd
        simpa only [zero_div, neg_zero, mul_zero, sub_zero] using this
      exact (mul_eq_zero.1 h3').resolve_right (by positivity)
    ext <;> simp [e1, e2, e3]
  have hfin : Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ E3 := by simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := (fderiv ℝ solChart u).toLinearMap)).1 hinj⟩

theorem isOpenSolidTorus_dom : IsOpenSolidTorus dom :=
  ⟨solChart, contDiffOn_solChart.of_le le_top, image_solChart,
    fun _ hu => bijective_fderiv_solChart hu, fun _ hu _ hv => solChart_eq_iff hu hv⟩

/-! ### The axis -/

theorem swirl_axis (t : ℝ) : swirl (frame t 1 0 0) = 1 := by
  unfold swirl; rw [lab_frame]; norm_num

theorem isMagneticAxis_dom : IsMagneticAxis dom Γ field :=
  ⟨Γ_subset_dom, (isMagneticAxis_of (B := field) fun t => by
    rw [field_frame one_ne_zero, swirl_axis]; norm_num).2⟩

end

end QS.ForceFreeExample
