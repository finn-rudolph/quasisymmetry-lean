module

public import QS.Proofs.FlatFrontierPhaseGeometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Ring

/-! Normalize all phase coefficients by evaluating fixed smooth forms on
the compact square containing (r,1)/√(1+r²). -/

@[expose] public section

namespace QS.FrontierStrip

open Set FlatCollar
open scoped ContDiff

def square : Set Plane := Icc (-1) 1 ×ˢ Icc (-1) 1
noncomputable def direction (r : ℝ) : Plane := (r / slopeNorm r, 1 / slopeNorm r)

theorem direction_mem (r : ℝ) : direction r ∈ square := by
  have hh : |r| ≤ slopeNorm r := by
    unfold slopeNorm
    rw [Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs]
    linarith
  constructor
  · apply abs_le.mp
    change |r / slopeNorm r| ≤ 1
    rw [abs_div,abs_of_pos (slopeNorm_pos r)]
    exact (div_le_one (slopeNorm_pos r)).mpr hh
  · obtain h := slopeNorm_one_le r
    change (1 / slopeNorm r : ℝ) ∈ Icc (-1) 1
    exact ⟨le_trans (by norm_num) (div_nonneg zero_le_one (slopeNorm_pos r).le),
      (div_le_one (slopeNorm_pos r)).mpr h⟩

def Uniform (ε : ℝ) (f : ℝ → Plane → ℝ) : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, ∀ r : ℝ, ∀ y : Plane, y.1 ∈ Icc 0 ε → ∀ i ≤ j,
    ‖iteratedFDeriv ℝ i (f r) y‖ ≤ C

variable {ε L : ℝ}

theorem uniform_of_form (hε : 0 < ε) (hL : 0 < L)
    {f : ℝ → Plane → ℝ} (g : Plane × Plane → ℝ)
    (hs : ∀ p : Plane, ∀ y : Plane, y.1 ∈ Icc 0 ε → ContDiffAt ℝ ∞ g (p,y))
    (hm : ∀ p : Plane, ∀ y : Plane, y.1 ∈ Icc 0 ε → g (p,y+(0,L)) = g (p,y))
    (hf : ∀ r : ℝ, ∀ y : Plane, y.1 ∈ Icc 0 ε → ContDiffAt ℝ ∞ (f r) y)
    (he : ∀ r : ℝ, ∀ y : Plane, y.1 ∈ Icc 0 ε → f r y = g (direction r,y)) :
    Uniform ε f := by
  have hk : IsCompact square := isCompact_Icc.prod isCompact_Icc
  have hd : UniqueDiffOn ℝ (Icc 0 ε ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc hε).prod uniqueDiffOn_univ
  intro j
  obtain ⟨C,h⟩ := family_periodic hε hL hk (f := g) (fun p _ => hs p) (fun p _ => hm p) j
  refine ⟨C,fun r y hy i hi => ?_⟩
  have hh := jets_on hd ⟨hy,trivial⟩ (hf r y hy)
    (g := fun z => g (direction r,z))
    ((hs _ _ hy).comp y (contDiffAt_const.prodMk contDiffAt_id)) (fun z hz => he r z hz.1) i
  rw [hh]
  exact h _ (direction_mem r) y hy i hi

theorem uniform_linear (hε : 0 < ε) (hL : 0 < L)
    {f : ℝ → Plane → ℝ} {a b : Plane → ℝ}
    (ha : SmoothPeriod ε L a) (hb : SmoothPeriod ε L b)
    (hf : ∀ r : ℝ, ∀ y : Plane, y.1 ∈ Icc 0 ε → ContDiffAt ℝ ∞ (f r) y)
    (he : ∀ r : ℝ, ∀ y : Plane, y.1 ∈ Icc 0 ε → f r y = (r * a y - b y) / slopeNorm r) :
    Uniform ε f := by
  refine uniform_of_form hε hL (fun z => z.1.1 * a z.2 - z.1.2 * b z.2) ?_ ?_ hf ?_
  · intro p y hy
    exact (contDiffAt_fst.fst.mul ((ha.smooth y hy).comp (p,y) contDiffAt_snd)).sub
      (contDiffAt_fst.snd.mul ((hb.smooth y hy).comp (p,y) contDiffAt_snd))
  · intro p y hy
    rw [ha.step _ hy,hb.step _ hy]
  · intro r y hy
    rw [he r y hy]
    unfold direction
    dsimp only
    ring

variable {d : FlatCollar} (hv : d.Valid) (hε : 0 < ε) (hle : ε ≤ d.ε)
    {θ γ : Plane → ℝ} (ht : Lift ε d.L θ) (hg : Lift ε d.L γ)

include hv hε hle ht hg

theorem phase_uniform_C : Uniform ε (fun r y => d.phaseCoeff θ γ r y / slopeNorm r) := by
  have hw : SmoothPeriod ε d.L d.omega := over_base hv hle hv.regular.smooth_omega
  have htg := hg.T hv hε hle
  have hb : SmoothPeriod ε d.L (fun y => d.chartT γ y + d.omega y) :=
    ⟨fun y hy => (htg.smooth _ hy).add (hw.smooth _ hy),fun y hy => by rw [htg.step _ hy,hw.step _ hy]⟩
  refine uniform_linear hε hv.length (ht.T hv hε hle) hb ?_ ?_
  · intro r y hy
    exact ((((ht.phase_lift hg r).T hv hε hle).smooth y hy).sub (hw.smooth y hy)).div_const _
  · intro r y hy
    rw [phaseCoeff,T_linear d r ((ht.smooth y hy).differentiableAt (by simp))
      ((hg.smooth y hy).differentiableAt (by simp))]
    ring

theorem phase_uniform_J : Uniform ε (fun r y => d.phaseJ θ γ r y / slopeNorm r) := by
  refine uniform_linear hε hv.length ((ht.X hε).lift.T hv hε hle)
    ((hg.X hε).lift.T hv hε hle) ?_ ?_
  · intro r y hy
    exact ((((ht.phase_lift hg r).X hε).lift.T hv hε hle).smooth y hy).div_const _
  · intro r y hy
    rw [J_linear hε ht hg d r hy]

theorem phase_uniform_G : Uniform ε (fun r y => d.phaseG θ γ r y / slopeNorm r ^ 2) := by
  let a := d.chartT θ
  let b := d.chartT γ
  let c (y) := d.frame.ℓ (d.base y) ^ 2
  let w (y) := (d.frame.ρ (d.base y) ^ 2)⁻¹
  have hl := over_base hv hle hv.regular.smooth_ell
  have hr := over_base hv hle hv.regular.smooth_rho
  have hc : SmoothPeriod ε d.L c :=
    ⟨fun y hy => (hl.smooth _ hy).pow _,fun y hy => congrArg (· ^ 2) (hl.step _ hy)⟩
  have hw : SmoothPeriod ε d.L w := by
    refine ⟨fun y hy => ((hr.smooth _ hy).pow 2).inv ?_,
      fun y hy => congrArg (fun z : ℝ => (z ^ 2)⁻¹) (hr.step _ hy)⟩
    exact pow_ne_zero 2 (hv.regular.rho_pos (hv.regular_slab hle
      (show d.base y ∈ d.slab ε from ⟨(y.1,y.2,0),⟨hy,trivial⟩,rfl⟩))).ne'
  have ha : SmoothPeriod ε d.L a := ht.T hv hε hle
  have hb : SmoothPeriod ε d.L b := hg.T hv hε hle
  refine uniform_of_form hε hv.length
    (fun z => c z.2 * w z.2 * z.1.2 ^ 2 + c z.2 * (z.1.1 * a z.2 - z.1.2 * b z.2) ^ 2)
    ?_ ?_ ?_ ?_
  · intro p y hy
    have H := (hc.smooth y hy).comp (p,y) contDiffAt_snd
    exact ((H.mul ((hw.smooth y hy).comp (p,y) contDiffAt_snd)).mul
      (contDiffAt_fst.snd.pow 2)).add (H.mul (((contDiffAt_fst.fst.mul
      ((ha.smooth y hy).comp (p,y) contDiffAt_snd)).sub (contDiffAt_fst.snd.mul
      ((hb.smooth y hy).comp (p,y) contDiffAt_snd))).pow 2))
  · intro p y hy
    rw [hc.step _ hy,hw.step _ hy,ha.step _ hy,hb.step _ hy]
  · intro r y hy
    have H := hc.smooth y hy
    exact ((H.mul (hw.smooth _ hy)).add (H.mul
      ((((ht.phase_lift hg r).T hv hε hle).smooth y hy).pow 2))).div_const _
  · intro r y hy
    unfold phaseG
    rw [T_linear d r ((ht.smooth y hy).differentiableAt (by simp))
      ((hg.smooth y hy).differentiableAt (by simp))]
    dsimp only [direction,a,b,c,w]
    ring

end QS.FrontierStrip
