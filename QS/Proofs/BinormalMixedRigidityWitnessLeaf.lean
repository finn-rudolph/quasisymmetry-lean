module

public import QS.Proofs.BinormalMixedRigidityWitnessWeights
import QS.Proofs.FillingExampleBoozer
import QS.Proofs.FillingExampleSolid
import QS.Proofs.FillingExampleCalculus
import QS.Proofs.RotationExampleOrbit
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The two Boozer rows for the actual field. The phase is recovered using the inverse
of the weighted polar map at zero slack. -/

public section

namespace QS.BinormalMixedRigidityWitness.Leaf

open Real FillingExample RotationExample CoreExample
open scoped ContDiff

namespace Hyp

variable {A : Axi} {r t : ℝ} {ρ : ℝ → ℝ} (h : Hyp A r t ρ)
include h

/-! ### The chart -/

theorem contDiff_chart : ContDiff ℝ 1 (chart A ρ) := by
  have hrep := h.isReparam
  have hA : ContDiff ℝ 1 fun u : ℝ × ℝ => ang A ρ u.1 := hrep.contDiffA.comp contDiff_fst
  have hψ : ContDiff ℝ 1 fun u : ℝ × ℝ => u.2 + shift A ρ u.1 :=
    contDiff_snd.add (hrep.contDiffg.comp contDiff_fst)
  have hP : ContDiff ℝ 1 fun u : ℝ × ℝ => √(m1 ρ (ang A ρ u.1)) := h.contDiff_R.comp hA
  have hZ : ContDiff ℝ 1 fun u : ℝ × ℝ => m2 ρ (ang A ρ u.1) := h.contDiff_m2.comp hA
  have hc : ContDiff ℝ 1 fun u : ℝ × ℝ => cos (u.2 + shift A ρ u.1) := contDiff_cos.comp hψ
  have hs : ContDiff ℝ 1 fun u : ℝ × ℝ => sin (u.2 + shift A ρ u.1) := contDiff_sin.comp hψ
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simp only [chart, frame]; simpa using hP.mul hc
  · simp only [chart, frame]; simpa using hP.mul hs
  · simp only [chart, frame]; simpa using hZ

theorem hasDerivAt_chart_fst (θ φ : ℝ) :
    HasDerivAt (fun θ => chart A ρ (θ, φ))
      (frame (φ + shift A ρ θ) (dm1 ρ (ang A ρ θ) / (2 * √(m1 ρ (ang A ρ θ))) * ang' A ρ θ)
        (√(m1 ρ (ang A ρ θ)) * shift' A ρ θ) (dm2 ρ (ang A ρ θ) * ang' A ρ θ)) θ := by
  have hrep := h.isReparam
  have hR := (h.hasDerivAt_R (ang A ρ θ)).comp θ (hrep.derivA θ)
  have hZ := (h.hasDerivAt_m2 (ang A ρ θ)).comp θ (hrep.derivA θ)
  have hψ := (hrep.derivg θ).const_add φ
  exact hasDerivAt_frame hψ hR hZ

omit h in
theorem hasDerivAt_chart_snd (θ φ : ℝ) :
    HasDerivAt (fun φ => chart A ρ (θ, φ))
      (frame (φ + shift A ρ θ) 0 (√(m1 ρ (ang A ρ θ))) 0) φ := by
  have hψ := (hasDerivAt_id φ).add_const (shift A ρ θ)
  have := hasDerivAt_frame hψ (hasDerivAt_const φ (√(m1 ρ (ang A ρ θ))))
    (hasDerivAt_const φ (m2 ρ (ang A ρ θ)))
  simp only [mul_one] at this
  exact this

theorem fderiv_chart_fst (u : ℝ × ℝ) :
    fderiv ℝ (chart A ρ) u (1, 0) =
      frame (u.2 + shift A ρ u.1)
        (dm1 ρ (ang A ρ u.1) / (2 * √(m1 ρ (ang A ρ u.1))) * ang' A ρ u.1)
        (√(m1 ρ (ang A ρ u.1)) * shift' A ρ u.1) (dm2 ρ (ang A ρ u.1) * ang' A ρ u.1) := by
  rw [fderiv_prod_fst ((h.contDiff_chart).differentiable one_ne_zero u)]
  exact (h.hasDerivAt_chart_fst u.1 u.2).deriv

theorem fderiv_chart_snd (u : ℝ × ℝ) :
    fderiv ℝ (chart A ρ) u (0, 1) = frame (u.2 + shift A ρ u.1) 0 (√(m1 ρ (ang A ρ u.1))) 0 := by
  rw [fderiv_prod_snd ((h.contDiff_chart).differentiable one_ne_zero u)]
  exact (hasDerivAt_chart_snd u.1 u.2).deriv

theorem orbit : HasAngularOrbit (rotatePoint 0 north) (cross north) (chart A ρ) 1 0 1 := by
  have hk : (1 : ℝ) • (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)) = ((0 : ℝ), (1 : ℝ)) := by simp
  show ∀ u : ℝ × ℝ, cross north (chart A ρ u) =
      fderiv ℝ (chart A ρ) u ((1 : ℝ) • (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ))) ∧
      ∀ v : ℝ, rotatePoint 0 north v (chart A ρ u) =
        chart A ρ (u + v • ((1 : ℝ) • (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ))))
  intro u
  rw [hk]
  refine ⟨?_, fun v => ?_⟩
  · rw [h.fderiv_chart_snd u, chart, cross_north_frame, neg_zero]
  · simp only [chart, rot_frame, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_zero,
      add_zero, mul_one]
    congr 1; ring

theorem q_chart (u : ℝ × ℝ) : q (chart A ρ u) = m1 ρ (ang A ρ u.1) := by
  rw [chart, q_frame, Real.sq_sqrt (h.m1_pos _).le]; ring

omit h in
theorem chart_apply2 (u : ℝ × ℝ) : chart A ρ u 2 = m2 ρ (ang A ρ u.1) := by
  rw [chart, frame_apply2]

theorem chart_mem_leaf {b : ℝ} (hb : t < b) (u : ℝ × ℝ) :
    chart A ρ u ∈ leaf (A.starSolid r b \ Γ) A.psi t := by
  have hm := h.m1_pos (ang A ρ u.1)
  have hq := h.q_chart u
  have hz := chart_apply2 (A := A) (ρ := ρ) u
  have hpsi : A.psi (chart A ρ u) = t := by
    rw [Axi.psi_eq_g, add_sub_cancel, hq, hz]; exact h.rad.level _
  have hdisk : (q (chart A ρ u) - 1)^2 + chart A ρ u 2 ^ 2 =
      len (phase (ang A ρ u.1)) (ρ (ang A ρ u.1)) := by
    rw [hq, hz]; exact len_ray (phase (ang A ρ u.1)) (ρ (ang A ρ u.1))
  refine ⟨⟨⟨by rw [hq]; exact hm, by rw [hdisk]; exact h.rad.lt _,
    by rw [hpsi]; exact hb⟩, fun hΓ => ?_⟩, hpsi⟩
  have hpos := len_pos (y := phase (ang A ρ u.1)) (by rw [phase_size]; norm_num)
    (h.rad.pos (ang A ρ u.1))
  rw [← hdisk, hΓ.1, hΓ.2] at hpos
  norm_num at hpos

theorem range_chart {b : ℝ} (hb : t < b) :
    Set.range (chart A ρ) = leaf (A.starSolid r b \ Γ) A.psi t := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    exact h.chart_mem_leaf hb u
  · rintro x ⟨⟨⟨hq, hd, -⟩, hΓ⟩, hxt⟩
    have hpos := Axi.sq_ne_zero_of_not_Γ hΓ
    obtain ⟨β, hβ⟩ := h.rad.onto _ _ hpos hd (by rw [add_sub_cancel]; exact hxt)
    rw [add_sub_cancel] at hβ
    have hxx : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := hq.ne'
    obtain ⟨ψ, hψ0, hψ1⟩ := exists_polar hxx
    have hsq : √(x 0 ^ 2 + x 1 ^ 2) = √(q x) := rfl
    rw [hsq] at hψ0 hψ1
    have hw := h.continuous_wt
    have hp := h.wt_periodic
    have hwp := h.wt_pos
    set θ := thetaOf (wt A ρ) β with hθdef
    have hθ : ang A ρ θ = β := reparam_thetaOf hw hp hwp β
    have hm1 : m1 ρ β = q x := congrArg Prod.fst hβ
    have hm2 : m2 ρ β = x 2 := congrArg Prod.snd hβ
    refine ⟨(θ, ψ - shift A ρ θ), ?_⟩
    simp only [chart, hθ, hm1, hm2, sub_add_cancel]
    apply ext3
    · rw [frame_apply0, hψ0]; ring_nf
    · rw [frame_apply1, hψ1]; ring_nf
    · rw [frame_apply2]

theorem chart_eq_iff (u v : ℝ × ℝ) :
    chart A ρ u = chart A ρ v ↔ SameAngle u.1 v.1 ∧ SameAngle u.2 v.2 := by
  have hrep := h.isReparam
  constructor
  · intro huv
    have hq := congrArg q huv
    rw [h.q_chart, h.q_chart] at hq
    have h2 := congrArg (fun x : E3 => x 2) huv
    simp only [chart_apply2] at h2
    have h0 := congrArg (fun x : E3 => x 0) huv
    have h1 := congrArg (fun x : E3 => x 1) huv
    simp only [chart, frame_apply0, frame_apply1, zero_mul, sub_zero, add_zero] at h0 h1
    have hpair : ray (phase (ang A ρ u.1)) (ρ (ang A ρ u.1)) =
        ray (phase (ang A ρ v.1)) (ρ (ang A ρ v.1)) := Prod.ext hq h2
    have he := congrArg (back A t) hpair
    rw [h.rad.inverse,h.rad.inverse] at he
    have hcos : cos (ang A ρ u.1) = cos (ang A ρ v.1) := congrArg Prod.fst he
    have hsin : sin (ang A ρ u.1) = sin (ang A ρ v.1) := congrArg Prod.snd he
    have hθ : SameAngle u.1 v.1 := hrep.sameAngle_iff.1 (sameAngle_of_cos_sin hcos hsin)
    refine ⟨hθ, ?_⟩
    have hg := hrep.g_eq_of_sameAngle hθ
    have hR : √(m1 ρ (ang A ρ u.1)) = √(m1 ρ (ang A ρ v.1)) := by rw [hq]
    rw [hR, hg] at h0 h1
    have hP := (Real.sqrt_pos.2 (h.m1_pos (ang A ρ v.1))).ne'
    have hc' := mul_left_cancel₀ hP h0
    have hs' := mul_left_cancel₀ hP h1
    obtain ⟨k, hk⟩ := sameAngle_of_cos_sin hc' hs'
    exact ⟨k, by linarith⟩
  · rintro ⟨hθ, hφ⟩
    have hA := hrep.sameAngle_iff.2 hθ
    have hg := hrep.g_eq_of_sameAngle hθ
    have hψ : SameAngle (u.2 + shift A ρ u.1) (v.2 + shift A ρ v.1) := by
      obtain ⟨k, hk⟩ := hφ; exact ⟨k, by rw [hg]; linarith⟩
    have hc := cos_eq_of_sameAngle hA
    have hs := sin_eq_of_sameAngle hA
    have hcψ := cos_eq_of_sameAngle hψ
    have hsψ := sin_eq_of_sameAngle hψ
    have hρ' : ρ (ang A ρ u.1) = ρ (ang A ρ v.1) := by
      obtain ⟨k, hk⟩ := hA
      rw [show ang A ρ u.1 = ang A ρ v.1 + k * (2 * π) by linarith]
      exact (h.rad.periodic.int_mul k) _
    have hm1 : m1 ρ (ang A ρ u.1) = m1 ρ (ang A ρ v.1) := by simp only [m1, hρ', hc]
    have hm2 : m2 ρ (ang A ρ u.1) = m2 ρ (ang A ρ v.1) := by simp only [m2, hρ', hs]
    simp only [chart, frame, hm1, hm2, hcψ, hsψ]

/-! ### The field and the Boozer rows -/

theorem q_pos_chart (u : ℝ × ℝ) : 0 < q (chart A ρ u) := by
  rw [h.q_chart]; exact h.m1_pos _

theorem gradient_chart (u : ℝ × ℝ) :
    gradient A.psi (chart A ρ u) = frame (u.2 + shift A ρ u.1)
      (2 * √(m1 ρ (ang A ρ u.1)) * gt A ρ (ang A ρ u.1)) 0 (gz A ρ (ang A ρ u.1)) := by
  have hm := h.m1_pos (ang A ρ u.1)
  rw [chart, LevelChart.gradient_frame h.good (Real.sqrt_pos.2 hm), Real.sq_sqrt hm.le]
  rfl

theorem field_chart (u : ℝ × ℝ) :
    rankOneField A.psi (chart A ρ u) = frame (u.2 + shift A ρ u.1)
      (gz A ρ (ang A ρ u.1) / √(m1 ρ (ang A ρ u.1))) (1 / √(m1 ρ (ang A ρ u.1)))
      (-2 * gt A ρ (ang A ρ u.1)) := by
  have hm := h.m1_pos (ang A ρ u.1)
  rw [Axi.rankOneField_eq h.good (h.q_pos_chart u), chart, LevelChart.field_frame A (Real.sqrt_pos.2 hm),
    Real.sq_sqrt hm.le]
  rfl

theorem gradient_chart_ne (u : ℝ × ℝ) : gradient A.psi (chart A ρ u) ≠ 0 := by
  rw [h.gradient_chart]
  apply frame_ne_zero
  have hm := h.m1_pos (ang A ρ u.1)
  have hN := h.nrm_pos (ang A ρ u.1)
  have e : (2 * √(m1 ρ (ang A ρ u.1)) * gt A ρ (ang A ρ u.1)) ^ 2 + 0 ^ 2 +
      gz A ρ (ang A ρ u.1) ^ 2 = nrm A ρ (ang A ρ u.1) := by
    rw [nrm, mul_pow, mul_pow, Real.sq_sqrt hm.le]; ring
  rw [e]; exact hN.ne'

/-- **The poloidal Boozer row** `(β, β + κ)`. -/
theorem boozer_fst :
    HasBoozerCoefficients (rankOneField A.psi) A.psi (chart A ρ) (1, 0) (beta A ρ)
      (beta A ρ + kappa A ρ) := by
  intro u
  dsimp only
  rw [h.fderiv_chart_fst u, h.field_chart u, h.gradient_chart u]
  have hm := h.m1_pos (ang A ρ u.1)
  have hR : 0 < √(m1 ρ (ang A ρ u.1)) := Real.sqrt_pos.2 hm
  have hR2 : √(m1 ρ (ang A ρ u.1)) ^ 2 = m1 ρ (ang A ρ u.1) := Real.sq_sqrt hm.le
  have hN := h.nrm_pos (ang A ρ u.1)
  have hκ := h.ang_kappa u.1
  set α := ang A ρ u.1 with hα
  set R := √(m1 ρ α) with hRdef
  have hR' := hR.ne'
  refine ⟨?_, ?_⟩
  · rw [inner_frame]
    simp only [shift', num, ← hα]
    rw [← hR2]
    field_simp
    ring
  · rw [cross_frame, inner_frame, norm_sq_frame]
    have e : (2 * R * gt A ρ α) ^ 2 + 0 ^ 2 + gz A ρ α ^ 2 = nrm A ρ α := by
      rw [nrm, mul_pow, mul_pow, hR2]; ring
    have hN2 := hN.ne'
    have hkN : kappa A ρ * nrm A ρ α = -(ang' A ρ u.1 * num A ρ α * (nrm A ρ α + 1)) := by
      rw [← hκ]; unfold wt; field_simp
    rw [e, div_eq_iff hN2, add_mul, hkN]
    simp only [shift', num, nrm, ← hα]
    rw [← hR2]
    field_simp
    ring

/-- **The chart of the level.** -/
theorem isRotChart {b : ℝ} (hb : t < b) :
    A.IsRotChart (leaf (A.starSolid r b \ Γ) A.psi t) (chart A ρ) where
  contDiff := h.contDiff_chart
  range_eq := h.range_chart hb
  fibers := h.chart_eq_iff
  immersion := injective_of_boozer h.boozer_fst
    (Axi.boozer_toroidal h.good h.orbit h.q_pos_chart h.gradient_chart_ne)
    (by have := h.kappa_pos; intro h0; linarith)
  orbit := h.orbit
  poloidal := ⟨_, _, h.boozer_fst⟩

end Hyp

theorem exists_rotChart {A : Axi} {r b t : ℝ} (h : Region A r b) (ht : t ∈ Set.Ioo 0 b) :
    ∃ X, A.IsRotChart (leaf (A.starSolid r b \ Γ) A.psi t) X :=
  ⟨_, Hyp.isRotChart ⟨h.good,level h ht,h.toLocal⟩ ht.2⟩

end QS.BinormalMixedRigidityWitness.Leaf
