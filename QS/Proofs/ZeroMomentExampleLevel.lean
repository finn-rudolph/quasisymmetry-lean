module

public import QS.Proofs.ZeroMomentExampleChart
public import QS.Proofs.ZeroMomentExampleField
public import QS.Proofs.CoreExampleBoozer
public import QS.Proofs.FillingExampleReparam
public import QS.Proofs.FillingExampleChart
import QS.Proofs.CoreActionImplicit
import QS.Proofs.CoreExampleStar
import QS.Proofs.FillingExampleAngles
import QS.Proofs.FillingExampleCalculus
import QS.Proofs.FillingExampleSolid
import QS.Proofs.RotationExampleOrbit
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-! Equivariant charts of the leaves of the small solid of the signed witness
(`exists_levelChart`) with meridian label `f`.

**The level curve.** Along each ray from `(1, 0)` the label increases strictly from `0` to at
least `b` at radius `r` (`IsStarData`), so the level `f = t`, `0 < t < b`, meets the ray once, at
the polar radius `ρ(α) ∈ (0, r)` (`IsPolarLevel`). `ρ` is smooth by the implicit function theorem
(`CoreAction.exists_implicit_root`).

**The chart.** Write `m(α) = (1 + ρ cos α, ρ sin α)` for the meridian point, `g_t, g_z` for
the partial derivatives of `f` there and `N = 4 m₁ g_t² + g_z² = |∇v|²`. On the leaf `v = t`
the field `B = rankOneField (ε v²)` is the rotational field of `c v` with `c = 2εt`. In the
chart `X(θ, φ) = frame (φ + G θ) √(m₁(a θ)) 0 (m₂(a θ))` the poloidal rows with label `v` are
`B·X_θ = G' + c a' μ(a θ)` and `∇v·(B × X_θ)/|∇v|² = c G' - a' μ/N`, with
`μ = g_z m₁'/(2 m₁) - 2 g_t m₂'` (`num`). Tangency and `IsStarData.star` give `μ < 0`. The
meridian runs with the positive weight `w = -μ (c² N + 1)/N` (`a = reparam w`) and the azimuth
is shifted by `G θ = c (β θ - ∫₀^{a θ} μ)`, `β` the mean of `μ`; the rows are then `c β` and
`c² β + κ`, `κ > 0` the mean of `w`. Against the toroidal row `(1, c)` the determinant is
`-κ`, so the chart is an immersion. The weight is positive for both signs of `c`. -/

@[expose] public section

namespace QS.ZeroMomentExample

open Real FillingExample RotationExample
open scoped ContDiff Topology

noncomputable section

theorem polar_norm_sq (s α : ℝ) : (s * cos α) ^ 2 + (s * sin α) ^ 2 = s ^ 2 := by
  linear_combination s ^ 2 * sin_sq_add_cos_sq α

/-! ### The level curve -/

/-- A smooth periodic polar radius of the level `f = t` about `(1, 0)`, unique in `(0, r)`. -/
structure IsPolarLevel (f : ℝ × ℝ → ℝ) (r t : ℝ) (ρ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  periodic : Function.Periodic ρ (2 * π)
  pos : ∀ α, 0 < ρ α
  lt : ∀ α, ρ α < r
  level : ∀ α, f (1 + ρ α * cos α, ρ α * sin α) = t
  unique : ∀ α s, 0 < s → s < r → f (1 + s * cos α, s * sin α) = t → s = ρ α

/-- The polar radius of the level `t` in direction `α`. -/
def polarRadius (f : ℝ × ℝ → ℝ) (r t α : ℝ) : ℝ :=
  Classical.epsilon fun s => s ∈ Set.Ioo 0 r ∧ f (1 + s * cos α, s * sin α) = t

variable {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {r b t : ℝ}

namespace IsStarData

theorem exists_level_ray (h : IsMeridianLabel D f) (hs : IsStarData D f r b)
    (ht : t ∈ Set.Ioo 0 b) (α : ℝ) :
    ∃ s, s ∈ Set.Ioo 0 r ∧ f (1 + s * cos α, s * sin α) = t := by
  have hr0 := hs.r_pos
  have hcont := hs.continuousOn_ray h (u := cos α) (z := sin α) (S := r) fun s hs' => by
    rw [polar_norm_sq]; exact pow_le_pow_left₀ hs'.1 hs'.2 2
  have h0 : f (1 + 0 * cos α, 0 * sin α) = 0 := by simpa using h.value
  have h1 : b ≤ f (1 + r * cos α, r * sin α) := hs.boundary _ _ (polar_norm_sq r α)
  have hmem : t ∈ Set.Ioo (f (1 + 0 * cos α, 0 * sin α)) (f (1 + r * cos α, r * sin α)) :=
    ⟨by rw [h0]; exact ht.1, by linarith [ht.2]⟩
  obtain ⟨s, hs1, hst⟩ := intermediate_value_Ioo hr0.le hcont hmem
  exact ⟨s, hs1, hst⟩

theorem strictMonoOn_polar (h : IsMeridianLabel D f) (hs : IsStarData D f r b) (α : ℝ) :
    StrictMonoOn (fun s => f (1 + s * cos α, s * sin α)) (Set.Icc 0 r) :=
  hs.strictMonoOn_ray h (by rw [cos_sq_add_sin_sq]; norm_num)
    (by rw [cos_sq_add_sin_sq, mul_one])

theorem polarRadius_spec (h : IsMeridianLabel D f) (hs : IsStarData D f r b)
    (ht : t ∈ Set.Ioo 0 b) (α : ℝ) :
    polarRadius f r t α ∈ Set.Ioo 0 r ∧
      f (1 + polarRadius f r t α * cos α, polarRadius f r t α * sin α) = t :=
  Classical.epsilon_spec (hs.exists_level_ray h ht α)

theorem polarRadius_unique (h : IsMeridianLabel D f) (hs : IsStarData D f r b)
    (ht : t ∈ Set.Ioo 0 b) (α s : ℝ) (hs0 : 0 < s) (hsr : s < r)
    (hst : f (1 + s * cos α, s * sin α) = t) : s = polarRadius f r t α := by
  obtain ⟨hmem, hroot⟩ := hs.polarRadius_spec h ht α
  exact (hs.strictMonoOn_polar h α).injOn ⟨hs0.le, hsr.le⟩ ⟨hmem.1.le, hmem.2.le⟩
    (hst.trans hroot.symm)

theorem contDiffAt_polarRadius (h : IsMeridianLabel D f) (hs : IsStarData D f r b)
    (ht : t ∈ Set.Ioo 0 b) (α₀ : ℝ) : ContDiffAt ℝ ∞ (polarRadius f r t) α₀ := by
  set O : Set (ℝ × ℝ) := {p | 0 < p.2} ∩ {p | p.2 < r} with hOdef
  have hO : IsOpen O :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  set F : ℝ × ℝ → ℝ := fun p => f (1 + p.2 * cos p.1, p.2 * sin p.1) - t with hFdef
  have hF : ContDiffOn ℝ ∞ F O := by
    have hm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((1 + p.2 * cos p.1, p.2 * sin p.1) : ℝ × ℝ)) := by
      fun_prop
    have := h.smooth.comp hm.contDiffOn (s := O) fun p hp => hs.disk _ _ (by
      rw [polar_norm_sq]; exact pow_le_pow_left₀ hp.1.le hp.2.le 2)
    exact this.sub contDiffOn_const
  obtain ⟨hmem, hroot⟩ := hs.polarRadius_spec h ht α₀
  set s₀ := polarRadius f r t α₀ with hs₀
  have hu : (α₀, s₀) ∈ O := ⟨hmem.1, hmem.2⟩
  have h0 : F (α₀, s₀) = 0 := by simp only [hFdef]; rw [hroot]; ring
  have hd : 0 < fderiv ℝ F (α₀, s₀) (0, 1) := by
    have hdiff : DifferentiableAt ℝ F (α₀, s₀) :=
      (hF.contDiffAt (hO.mem_nhds hu)).differentiableAt (by simp)
    have hsq : (s₀ * cos α₀) ^ 2 + (s₀ * sin α₀) ^ 2 ≤ r ^ 2 := by
      rw [polar_norm_sq]; exact pow_le_pow_left₀ hmem.1.le hmem.2.le 2
    have hray := (hs.hasDerivAt_ray' h (u := cos α₀) (z := sin α₀) hsq).sub_const t
    rw [CoreAction.fderiv_apply_zero_one hdiff hray]
    have hst := hs.star (s₀ * cos α₀) (s₀ * sin α₀)
      (by rw [polar_norm_sq]; exact pow_pos hmem.1 2) hsq
    have : 0 < s₀ * (cos α₀ * pt f (1 + s₀ * cos α₀, s₀ * sin α₀) +
        sin α₀ * pz f (1 + s₀ * cos α₀, s₀ * sin α₀)) := by linarith
    exact pos_of_mul_pos_right this hmem.1.le
  obtain ⟨ε, hε, W, hW, hαW, τ, hτ, hτ0, hτW, hbox⟩ :=
    CoreAction.exists_implicit_root hO hF hu h0 hd
  have heq : ∀ α ∈ W, polarRadius f r t α = τ α := fun α hα => by
    obtain ⟨h1, h2, -⟩ := hτW α hα
    have hO' := hbox α hα (τ α) h1
    have h2' : f (1 + τ α * cos α, τ α * sin α) = t := by
      simp only [hFdef] at h2; linarith
    exact (hs.polarRadius_unique h ht α (τ α) hO'.1 hO'.2 h2').symm
  exact (hτ.contDiffAt (hW.mem_nhds hαW)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hW.mem_nhds hαW) heq)

/-- **The level curve** of `f = t` in polar form. -/
theorem isPolarLevel (h : IsMeridianLabel D f) (hs : IsStarData D f r b) (ht : t ∈ Set.Ioo 0 b) :
    IsPolarLevel f r t (polarRadius f r t) where
  smooth := contDiff_iff_contDiffAt.2 fun α => hs.contDiffAt_polarRadius h ht α
  periodic := fun α => by simp only [polarRadius, cos_add_two_pi, sin_add_two_pi]
  pos := fun α => (hs.polarRadius_spec h ht α).1.1
  lt := fun α => (hs.polarRadius_spec h ht α).1.2
  level := fun α => (hs.polarRadius_spec h ht α).2
  unique := hs.polarRadius_unique h ht

end IsStarData

/-! ### Calculus at frame points -/

theorem mer_frame (ψ R Z : ℝ) : mer (frame ψ R 0 Z) = (R ^ 2, Z) := by
  simp [mer, q_frame, frame_apply2]

theorem gradient_mer_frame {g : ℝ × ℝ → ℝ} {ψ R Z : ℝ} (hg : DifferentiableAt ℝ g (R ^ 2, Z)) :
    gradient (fun y => g (mer y)) (frame ψ R 0 Z) =
      frame ψ (2 * R * pt g (R ^ 2, Z)) 0 (pz g (R ^ 2, Z)) := by
  have hmer := mer_frame ψ R Z
  rw [gradient_mer (by rw [hmer]; exact hg), hmer]
  apply ext3
  · simp only [fin3_apply0, frame_apply0]; ring
  · simp only [fin3_apply1, frame_apply1]; ring
  · simp only [fin3_apply2, frame_apply2]

theorem rankOneField_mer_frame {g : ℝ × ℝ → ℝ} {ψ R Z : ℝ} (hR : 0 < R)
    (hg : DifferentiableAt ℝ g (R ^ 2, Z)) :
    rankOneField (fun y => g (mer y)) (frame ψ R 0 Z) =
      frame ψ (pz g (R ^ 2, Z) / R) (1 / R) (-2 * pt g (R ^ 2, Z)) := by
  have hmer := mer_frame ψ R Z
  have hq : q (frame ψ R 0 Z) = R ^ 2 := by rw [q_frame]; ring
  have hR' := hR.ne'
  rw [rankOneField_mer (by rw [hmer]; exact hg) (by rw [hq]; positivity), hmer, hq]
  apply ext3
  · simp only [fin3_apply0, frame_apply0, frame_apply1]; field_simp; ring
  · simp only [fin3_apply1, frame_apply0, frame_apply1]; field_simp; ring
  · simp only [fin3_apply2, frame_apply2]

theorem pt_sq (ε : ℝ) {p : ℝ × ℝ} (hd : DifferentiableAt ℝ f p) :
    pt (fun p => ε * f p ^ 2) p = 2 * ε * f p * pt f p ∧
      pz (fun p => ε * f p ^ 2) p = 2 * ε * f p * pz f p := by
  have hF : HasFDerivAt (fun p => ε * f p ^ 2) ((2 * ε * f p) • fderiv ℝ f p) p := by
    have h1 := (hd.hasFDerivAt.pow 2).const_mul ε
    refine h1.congr_fderiv ?_
    rw [smul_smul]
    congr 1
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  unfold pt pz
  rw [hF.fderiv]
  exact ⟨by simp, by simp⟩

theorem contDiff_iprim {w : ℝ → ℝ} (hw : Continuous w) : ContDiff ℝ 1 (FillingExample.prim w) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (FillingExample.hasDerivAt_prim hw x).differentiableAt, ?_⟩
  have : deriv (FillingExample.prim w) = w :=
    funext fun x => (FillingExample.hasDerivAt_prim hw x).deriv
  rw [this]; exact hw

/-! ### The chart of a level -/

namespace LeafChart

variable (f : ℝ × ℝ → ℝ) (ρ : ℝ → ℝ) (c : ℝ)

/-- The meridian point `q = R²`. -/
def m1 (α : ℝ) : ℝ := 1 + ρ α * cos α
/-- The meridian point `z`. -/
def m2 (α : ℝ) : ℝ := ρ α * sin α
def dm1 (α : ℝ) : ℝ := deriv ρ α * cos α - ρ α * sin α
def dm2 (α : ℝ) : ℝ := deriv ρ α * sin α + ρ α * cos α
/-- `∂_q f` on the level. -/
def gt (α : ℝ) : ℝ := pt f (m1 ρ α, m2 ρ α)
/-- `∂_z f` on the level. -/
def gz (α : ℝ) : ℝ := pz f (m1 ρ α, m2 ρ α)
/-- `|∇v|²` on the level. -/
def nrm (α : ℝ) : ℝ := 4 * m1 ρ α * gt f ρ α ^ 2 + gz f ρ α ^ 2
/-- The `b` row of the meridian velocity, up to the factor `c`. -/
def num (α : ℝ) : ℝ := gz f ρ α * dm1 ρ α / (2 * m1 ρ α) - 2 * gt f ρ α * dm2 ρ α
/-- The meridian weight. -/
def wt (α : ℝ) : ℝ := -num f ρ α * (c ^ 2 * nrm f ρ α + 1) / nrm f ρ α
def beta : ℝ := FillingExample.prim (num f ρ) (2 * π) / (2 * π)
def kappa : ℝ := FillingExample.prim (wt f ρ c) (2 * π) / (2 * π)
def ang : ℝ → ℝ := reparam (wt f ρ c)
def ang' : ℝ → ℝ := reparamDeriv (wt f ρ c)
/-- The azimuthal shift. -/
def shift (θ : ℝ) : ℝ := c * (beta f ρ * θ - FillingExample.prim (num f ρ) (ang f ρ c θ))
def shift' (θ : ℝ) : ℝ := c * (beta f ρ - num f ρ (ang f ρ c θ) * ang' f ρ c θ)
/-- The chart of the level. -/
def chart (u : ℝ × ℝ) : E3 :=
  frame (u.2 + shift f ρ c u.1) (√(m1 ρ (ang f ρ c u.1))) 0 (m2 ρ (ang f ρ c u.1))

/-- The standing hypotheses. -/
structure Hyp (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (r b t : ℝ) (ρ : ℝ → ℝ) : Prop where
  label : IsMeridianLabel D f
  star : IsStarData D f r b
  rad : IsPolarLevel f r t ρ

variable {f ρ}

namespace Hyp

variable (h : Hyp D f r b t ρ)
include h

theorem r_pos : 0 < r := h.star.r_pos

theorem mem (α : ℝ) : ((m1 ρ α, m2 ρ α) : ℝ × ℝ) ∈ D :=
  h.star.disk (ρ α * cos α) (ρ α * sin α) (by
    rw [polar_norm_sq]; exact pow_le_pow_left₀ (h.rad.pos α).le (h.rad.lt α).le 2)

theorem m1_pos (α : ℝ) : 0 < m1 ρ α := h.label.pos _ (h.mem α)

theorem differentiableAt (α : ℝ) : DifferentiableAt ℝ f (m1 ρ α, m2 ρ α) :=
  differentiableAt_of_smooth h.label.isOpen h.label.smooth (h.mem α)

theorem hasDerivAt_rho (α : ℝ) : HasDerivAt ρ (deriv ρ α) α :=
  ((h.rad.smooth.differentiable (by simp)) α).hasDerivAt

theorem continuous_deriv_rho : Continuous (deriv ρ) := h.rad.smooth.continuous_deriv (by simp)

theorem deriv_rho_periodic : Function.Periodic (deriv ρ) (2 * π) := fun α => by
  rw [← deriv_comp_add_const]
  congr 1
  funext x; exact h.rad.periodic x

theorem hasDerivAt_m1 (α : ℝ) : HasDerivAt (m1 ρ) (dm1 ρ α) α := by
  have := ((h.hasDerivAt_rho α).mul (hasDerivAt_cos α)).const_add 1
  refine this.congr_deriv ?_
  simp only [dm1]; ring

theorem hasDerivAt_m2 (α : ℝ) : HasDerivAt (m2 ρ) (dm2 ρ α) α := by
  have := (h.hasDerivAt_rho α).mul (hasDerivAt_sin α)
  refine this.congr_deriv ?_
  simp only [dm2]

theorem hasDerivAt_R (α : ℝ) :
    HasDerivAt (fun α => √(m1 ρ α)) (dm1 ρ α / (2 * √(m1 ρ α))) α :=
  (h.hasDerivAt_m1 α).sqrt (h.m1_pos α).ne'

theorem contDiff_rho1 : ContDiff ℝ 1 ρ := h.rad.smooth.of_le (by simp)

theorem contDiff_m1 : ContDiff ℝ 1 (m1 ρ) := contDiff_const.add (h.contDiff_rho1.mul contDiff_cos)

theorem contDiff_m2 : ContDiff ℝ 1 (m2 ρ) := h.contDiff_rho1.mul contDiff_sin

theorem contDiff_R : ContDiff ℝ 1 (fun α => √(m1 ρ α)) :=
  h.contDiff_m1.sqrt fun α => (h.m1_pos α).ne'

theorem continuous_m1 : Continuous (m1 ρ) := h.contDiff_m1.continuous

theorem continuous_m2 : Continuous (m2 ρ) := h.contDiff_m2.continuous

theorem continuous_dm1 : Continuous (dm1 ρ) :=
  (h.continuous_deriv_rho.mul continuous_cos).sub (h.rad.smooth.continuous.mul continuous_sin)

theorem continuous_dm2 : Continuous (dm2 ρ) :=
  (h.continuous_deriv_rho.mul continuous_sin).add (h.rad.smooth.continuous.mul continuous_cos)

theorem continuous_gt : Continuous (gt f ρ) :=
  (pt_smooth h.label.isOpen h.label.smooth).continuousOn.comp_continuous
    (h.continuous_m1.prodMk h.continuous_m2) h.mem

theorem continuous_gz : Continuous (gz f ρ) :=
  (pz_smooth h.label.isOpen h.label.smooth).continuousOn.comp_continuous
    (h.continuous_m1.prodMk h.continuous_m2) h.mem

theorem m1_periodic : Function.Periodic (m1 ρ) (2 * π) := fun α => by
  simp only [m1, h.rad.periodic α, cos_add_two_pi]

theorem m2_periodic : Function.Periodic (m2 ρ) (2 * π) := fun α => by
  simp only [m2, h.rad.periodic α, sin_add_two_pi]

theorem dm1_periodic : Function.Periodic (dm1 ρ) (2 * π) := fun α => by
  simp only [dm1, h.deriv_rho_periodic α, h.rad.periodic α, cos_add_two_pi, sin_add_two_pi]

theorem dm2_periodic : Function.Periodic (dm2 ρ) (2 * π) := fun α => by
  simp only [dm2, h.deriv_rho_periodic α, h.rad.periodic α, cos_add_two_pi, sin_add_two_pi]

theorem gt_periodic : Function.Periodic (gt f ρ) (2 * π) := fun α => by
  simp only [gt, h.m1_periodic α, h.m2_periodic α]

theorem gz_periodic : Function.Periodic (gz f ρ) (2 * π) := fun α => by
  simp only [gz, h.m1_periodic α, h.m2_periodic α]

theorem nrm_periodic : Function.Periodic (nrm f ρ) (2 * π) := fun α => by
  simp only [nrm, h.m1_periodic α, h.gt_periodic α, h.gz_periodic α]

theorem num_periodic : Function.Periodic (num f ρ) (2 * π) := fun α => by
  simp only [num, h.m1_periodic α, h.gt_periodic α, h.gz_periodic α, h.dm1_periodic α,
    h.dm2_periodic α]

theorem wt_periodic (c : ℝ) : Function.Periodic (wt f ρ c) (2 * π) := fun α => by
  simp only [wt, h.num_periodic α, h.nrm_periodic α]

/-! ### Signs -/

/-- The level is tangent to the meridian velocity. -/
theorem tangent (α : ℝ) : gt f ρ α * dm1 ρ α + gz f ρ α * dm2 ρ α = 0 := by
  have hd : HasDerivAt (fun α => f (m1 ρ α, m2 ρ α))
      (dm1 ρ α * pt f (m1 ρ α, m2 ρ α) + dm2 ρ α * pz f (m1 ρ α, m2 ρ α)) α := by
    refine ((h.differentiableAt α).hasFDerivAt.comp_hasDerivAt α
      ((h.hasDerivAt_m1 α).prodMk (h.hasDerivAt_m2 α))).congr_deriv ?_
    rw [apply_pair]; rfl
  have hc : (fun α => f (m1 ρ α, m2 ρ α)) = fun _ => t := funext fun α => h.rad.level α
  rw [hc] at hd
  have := hd.unique (hasDerivAt_const α t)
  simp only [gt, gz]; linarith

theorem radial_pos (α : ℝ) : 0 < cos α * gt f ρ α + sin α * gz f ρ α := by
  have hρ0 := h.rad.pos α
  have hst := h.star.star (ρ α * cos α) (ρ α * sin α) (by rw [polar_norm_sq]; exact pow_pos hρ0 2)
    (by rw [polar_norm_sq]; exact pow_le_pow_left₀ hρ0.le (h.rad.lt α).le 2)
  have : 0 < ρ α * (cos α * gt f ρ α + sin α * gz f ρ α) := by
    simp only [gt, gz, m1, m2]; linarith
  exact pos_of_mul_pos_right this hρ0.le

theorem nrm_pos (α : ℝ) : 0 < nrm f ρ α := by
  have ha := h.radial_pos α
  have hm := h.m1_pos α
  unfold nrm
  by_contra hn
  push Not at hn
  have h1 : gt f ρ α ^ 2 * m1 ρ α ≤ 0 := by nlinarith [sq_nonneg (gz f ρ α)]
  have h2 : gt f ρ α = 0 := by
    have : gt f ρ α ^ 2 ≤ 0 := by
      by_contra h3; push Not at h3; nlinarith [mul_pos h3 hm]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  have h3 : gz f ρ α = 0 := by
    rw [h2] at hn
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by nlinarith) (sq_nonneg _))
  rw [h2, h3] at ha
  simp at ha

theorem two_m1_num (α : ℝ) :
    2 * m1 ρ α * num f ρ α = gz f ρ α * dm1 ρ α - 4 * m1 ρ α * gt f ρ α * dm2 ρ α := by
  have := (h.m1_pos α).ne'
  unfold num
  field_simp
  ring

theorem num_identity (α : ℝ) :
    (cos α * gt f ρ α + sin α * gz f ρ α) * (2 * m1 ρ α * num f ρ α) = -(ρ α * nrm f ρ α) := by
  rw [h.two_m1_num α]
  have hT := h.tangent α
  unfold dm1 dm2 at hT ⊢
  unfold nrm
  linear_combination (gz f ρ α * cos α - 4 * m1 ρ α * gt f ρ α * sin α) * hT -
    ρ α * (4 * m1 ρ α * gt f ρ α ^ 2 + gz f ρ α ^ 2) * sin_sq_add_cos_sq α

theorem num_neg (α : ℝ) : num f ρ α < 0 := by
  have ha := h.radial_pos α
  have hm := h.m1_pos α
  have hid := h.num_identity α
  have hρN := mul_pos (h.rad.pos α) (h.nrm_pos α)
  by_contra hn
  push Not at hn
  have : 0 ≤ (cos α * gt f ρ α + sin α * gz f ρ α) * (2 * m1 ρ α * num f ρ α) :=
    mul_nonneg ha.le (mul_nonneg (by linarith) hn)
  linarith

theorem wt_pos (c α : ℝ) : 0 < wt f ρ c α := by
  have hN := h.nrm_pos α
  have hc : 0 < c ^ 2 * nrm f ρ α + 1 := by
    have := mul_nonneg (sq_nonneg c) hN.le; linarith
  unfold wt
  exact div_pos (mul_pos (neg_pos.2 (h.num_neg α)) hc) hN

theorem continuous_nrm : Continuous (nrm f ρ) :=
  ((continuous_const.mul h.continuous_m1).mul (h.continuous_gt.pow 2)).add (h.continuous_gz.pow 2)

theorem continuous_num : Continuous (num f ρ) :=
  ((h.continuous_gz.mul h.continuous_dm1).div (continuous_const.mul h.continuous_m1)
    fun α => mul_ne_zero two_ne_zero (h.m1_pos α).ne').sub
    ((continuous_const.mul h.continuous_gt).mul h.continuous_dm2)

theorem continuous_wt (c : ℝ) : Continuous (wt f ρ c) :=
  (h.continuous_num.neg.mul ((continuous_const.mul h.continuous_nrm).add continuous_const)).div
    h.continuous_nrm fun α => (h.nrm_pos α).ne'

theorem kappa_pos (c : ℝ) : 0 < kappa f ρ c :=
  div_pos (FillingExample.prim_period_pos (h.continuous_wt c) (h.wt_pos c)) (by positivity)

/-! ### The reparametrization -/

theorem isReparam (c : ℝ) : IsReparam (ang f ρ c) (shift f ρ c) (ang' f ρ c) (shift' f ρ c) := by
  have hw := h.continuous_wt c
  have hp := h.wt_periodic c
  have hpos := h.wt_pos c
  have hn := h.continuous_num
  have hnp := h.num_periodic
  have hA := contDiff_reparam hw hp hpos
  exact {
    contDiffA := hA
    contDiffg := contDiff_const.mul
      ((contDiff_const.mul contDiff_id).sub ((contDiff_iprim hn).comp hA))
    derivA := hasDerivAt_reparam hw hp hpos
    derivg := fun θ => by
      have h1 := (hasDerivAt_id θ).const_mul (beta f ρ)
      have h2 := (FillingExample.hasDerivAt_prim hn (ang f ρ c θ)).comp θ
        (hasDerivAt_reparam hw hp hpos θ)
      refine ((h1.sub h2).const_mul c).congr_deriv ?_
      simp only [shift', ang', ang]; ring
    addA := reparam_add_int_mul hw hp hpos
    injA := (reparam_strictMono hw hp hpos).injective
    surjA := fun α => ⟨thetaOf (wt f ρ c) α, reparam_thetaOf hw hp hpos α⟩
    perg := fun θ => by
      simp only [shift, ang, reparam_add_period hw hp hpos,
        FillingExample.prim_add_period hn hnp, beta]
      field_simp
      ring }

theorem ang_kappa (c θ : ℝ) : ang' f ρ c θ * wt f ρ c (ang f ρ c θ) = kappa f ρ c :=
  reparamDeriv_mul (h.continuous_wt c) (h.wt_periodic c) (h.wt_pos c) θ

/-! ### The chart -/

theorem contDiff_chart (c : ℝ) : ContDiff ℝ 1 (chart f ρ c) := by
  have hrep := h.isReparam c
  have hA : ContDiff ℝ 1 fun u : ℝ × ℝ => ang f ρ c u.1 := hrep.contDiffA.comp contDiff_fst
  have hψ : ContDiff ℝ 1 fun u : ℝ × ℝ => u.2 + shift f ρ c u.1 :=
    contDiff_snd.add (hrep.contDiffg.comp contDiff_fst)
  have hP : ContDiff ℝ 1 fun u : ℝ × ℝ => √(m1 ρ (ang f ρ c u.1)) := h.contDiff_R.comp hA
  have hZ : ContDiff ℝ 1 fun u : ℝ × ℝ => m2 ρ (ang f ρ c u.1) := h.contDiff_m2.comp hA
  have hc : ContDiff ℝ 1 fun u : ℝ × ℝ => cos (u.2 + shift f ρ c u.1) := contDiff_cos.comp hψ
  have hs : ContDiff ℝ 1 fun u : ℝ × ℝ => sin (u.2 + shift f ρ c u.1) := contDiff_sin.comp hψ
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simp only [chart, frame]; simpa using hP.mul hc
  · simp only [chart, frame]; simpa using hP.mul hs
  · simp only [chart, frame]; simpa using hZ

theorem hasDerivAt_chart_fst (c θ φ : ℝ) :
    HasDerivAt (fun θ => chart f ρ c (θ, φ))
      (frame (φ + shift f ρ c θ)
        (dm1 ρ (ang f ρ c θ) / (2 * √(m1 ρ (ang f ρ c θ))) * ang' f ρ c θ)
        (√(m1 ρ (ang f ρ c θ)) * shift' f ρ c θ) (dm2 ρ (ang f ρ c θ) * ang' f ρ c θ)) θ := by
  have hrep := h.isReparam c
  have hR := (h.hasDerivAt_R (ang f ρ c θ)).comp θ (hrep.derivA θ)
  have hZ := (h.hasDerivAt_m2 (ang f ρ c θ)).comp θ (hrep.derivA θ)
  have hψ := (hrep.derivg θ).const_add φ
  exact hasDerivAt_frame hψ hR hZ

omit h in
theorem hasDerivAt_chart_snd (c θ φ : ℝ) :
    HasDerivAt (fun φ => chart f ρ c (θ, φ))
      (frame (φ + shift f ρ c θ) 0 (√(m1 ρ (ang f ρ c θ))) 0) φ := by
  have hψ := (hasDerivAt_id φ).add_const (shift f ρ c θ)
  have := hasDerivAt_frame hψ (hasDerivAt_const φ (√(m1 ρ (ang f ρ c θ))))
    (hasDerivAt_const φ (m2 ρ (ang f ρ c θ)))
  simp only [mul_one] at this
  exact this

theorem fderiv_chart_fst (c : ℝ) (u : ℝ × ℝ) :
    fderiv ℝ (chart f ρ c) u (1, 0) =
      frame (u.2 + shift f ρ c u.1)
        (dm1 ρ (ang f ρ c u.1) / (2 * √(m1 ρ (ang f ρ c u.1))) * ang' f ρ c u.1)
        (√(m1 ρ (ang f ρ c u.1)) * shift' f ρ c u.1)
        (dm2 ρ (ang f ρ c u.1) * ang' f ρ c u.1) := by
  rw [fderiv_prod_fst ((h.contDiff_chart c).differentiable one_ne_zero u)]
  exact (h.hasDerivAt_chart_fst c u.1 u.2).deriv

theorem fderiv_chart_snd (c : ℝ) (u : ℝ × ℝ) :
    fderiv ℝ (chart f ρ c) u (0, 1) =
      frame (u.2 + shift f ρ c u.1) 0 (√(m1 ρ (ang f ρ c u.1))) 0 := by
  rw [fderiv_prod_snd ((h.contDiff_chart c).differentiable one_ne_zero u)]
  exact (hasDerivAt_chart_snd c u.1 u.2).deriv

theorem orbit (c : ℝ) :
    HasAngularOrbit (rotatePoint 0 north) (cross north) (chart f ρ c) 1 0 1 := by
  have hk : (1 : ℝ) • (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)) = ((0 : ℝ), (1 : ℝ)) := by simp
  show ∀ u : ℝ × ℝ, cross north (chart f ρ c u) =
      fderiv ℝ (chart f ρ c) u ((1 : ℝ) • (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ))) ∧
      ∀ v : ℝ, rotatePoint 0 north v (chart f ρ c u) =
        chart f ρ c (u + v • ((1 : ℝ) • (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ))))
  intro u
  rw [hk]
  refine ⟨?_, fun v => ?_⟩
  · rw [h.fderiv_chart_snd c u, chart, cross_north_frame, neg_zero]
  · simp only [chart, rot_frame, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_zero,
      add_zero, mul_one]
    congr 1; ring

theorem q_chart (c : ℝ) (u : ℝ × ℝ) : q (chart f ρ c u) = m1 ρ (ang f ρ c u.1) := by
  rw [chart, q_frame, Real.sq_sqrt (h.m1_pos _).le]; ring

omit h in
theorem chart_apply2 (c : ℝ) (u : ℝ × ℝ) : chart f ρ c u 2 = m2 ρ (ang f ρ c u.1) := by
  rw [chart, frame_apply2]

theorem mer_chart (c : ℝ) (u : ℝ × ℝ) :
    mer (chart f ρ c u) = (m1 ρ (ang f ρ c u.1), m2 ρ (ang f ρ c u.1)) := by
  rw [mer, h.q_chart c u, chart_apply2]

theorem chart_level (c : ℝ) (u : ℝ × ℝ) : f (mer (chart f ρ c u)) = t := by
  rw [h.mer_chart c u]; exact h.rad.level _

theorem chart_mem_leaf (hb : t < b) (c : ℝ) (u : ℝ × ℝ) :
    chart f ρ c u ∈ leaf (mSolid f r b \ Γ) (fun x => f (mer x)) t := by
  have hm := h.m1_pos (ang f ρ c u.1)
  have hq := h.q_chart c u
  have hz := chart_apply2 (f := f) (ρ := ρ) c u
  have hpsi := h.chart_level c u
  have hρ0 := h.rad.pos (ang f ρ c u.1)
  have hρr := h.rad.lt (ang f ρ c u.1)
  have hdisk : (q (chart f ρ c u) - 1) ^ 2 + chart f ρ c u 2 ^ 2 = ρ (ang f ρ c u.1) ^ 2 := by
    rw [hq, hz]; simp only [m1, m2]
    linear_combination ρ (ang f ρ c u.1) ^ 2 * sin_sq_add_cos_sq (ang f ρ c u.1)
  refine ⟨⟨⟨by rw [hq]; exact hm, by rw [hdisk]; exact pow_lt_pow_left₀ hρr hρ0.le two_ne_zero,
    by rw [hpsi]; exact hb⟩, fun hΓ => ?_⟩, hpsi⟩
  have e1 : q (chart f ρ c u) = 1 := hΓ.1
  have e2 : chart f ρ c u 2 = 0 := hΓ.2
  have : ρ (ang f ρ c u.1) ^ 2 = 0 := by rw [← hdisk, e1, e2]; ring
  exact absurd (pow_eq_zero_iff two_ne_zero |>.1 this) hρ0.ne'

theorem range_chart (hb : t < b) (c : ℝ) :
    Set.range (chart f ρ c) = leaf (mSolid f r b \ Γ) (fun x => f (mer x)) t := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    exact h.chart_mem_leaf hb c u
  · rintro x ⟨⟨⟨hq, hd, -⟩, hΓ⟩, hxt⟩
    have hpos := CoreExample.Axi.sq_ne_zero_of_not_Γ hΓ
    obtain ⟨β, hβ0, hβ1⟩ := exists_polar hpos.ne'
    have hd0 : 0 < √((q x - 1) ^ 2 + x 2 ^ 2) := Real.sqrt_pos.2 hpos
    have hdr : √((q x - 1) ^ 2 + x 2 ^ 2) < r := (Real.sqrt_lt' h.r_pos).2 hd
    have hg : f (1 + √((q x - 1) ^ 2 + x 2 ^ 2) * cos β,
        √((q x - 1) ^ 2 + x 2 ^ 2) * sin β) = t := by
      rw [← hβ0, ← hβ1, add_sub_cancel]; exact hxt
    have hρβ := h.rad.unique β _ hd0 hdr hg
    have hxx : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := hq.ne'
    obtain ⟨ψ, hψ0, hψ1⟩ := exists_polar hxx
    have hsq : √(x 0 ^ 2 + x 1 ^ 2) = √(q x) := rfl
    rw [hsq] at hψ0 hψ1
    have hw := h.continuous_wt c
    have hp := h.wt_periodic c
    have hwp := h.wt_pos c
    set θ := thetaOf (wt f ρ c) β with hθdef
    have hθ : ang f ρ c θ = β := reparam_thetaOf hw hp hwp β
    have hm1 : m1 ρ β = q x := by simp only [m1]; rw [← hρβ, ← hβ0]; ring
    have hm2 : m2 ρ β = x 2 := by simp only [m2]; rw [← hρβ, ← hβ1]
    refine ⟨(θ, ψ - shift f ρ c θ), ?_⟩
    simp only [chart, hθ, hm1, hm2, sub_add_cancel]
    apply ext3
    · rw [frame_apply0, hψ0]; ring_nf
    · rw [frame_apply1, hψ1]; ring_nf
    · rw [frame_apply2]

theorem chart_eq_iff (c : ℝ) (u v : ℝ × ℝ) :
    chart f ρ c u = chart f ρ c v ↔ SameAngle u.1 v.1 ∧ SameAngle u.2 v.2 := by
  have hrep := h.isReparam c
  constructor
  · intro huv
    have hq := congrArg q huv
    rw [h.q_chart, h.q_chart] at hq
    have h2 := congrArg (fun x : E3 => x 2) huv
    simp only [chart_apply2] at h2
    have h0 := congrArg (fun x : E3 => x 0) huv
    have h1 := congrArg (fun x : E3 => x 1) huv
    simp only [chart, frame_apply0, frame_apply1, zero_mul, sub_zero, add_zero] at h0 h1
    have hc : ρ (ang f ρ c u.1) * cos (ang f ρ c u.1) =
        ρ (ang f ρ c v.1) * cos (ang f ρ c v.1) := by
      simp only [m1] at hq; linarith
    have hs : ρ (ang f ρ c u.1) * sin (ang f ρ c u.1) =
        ρ (ang f ρ c v.1) * sin (ang f ρ c v.1) := h2
    have hpu := h.rad.pos (ang f ρ c u.1)
    have hpv := h.rad.pos (ang f ρ c v.1)
    have hρ : ρ (ang f ρ c u.1) = ρ (ang f ρ c v.1) := by
      have e : ρ (ang f ρ c u.1) ^ 2 = ρ (ang f ρ c v.1) ^ 2 := by
        rw [← polar_norm_sq (ρ (ang f ρ c u.1)) (ang f ρ c u.1),
          ← polar_norm_sq (ρ (ang f ρ c v.1)) (ang f ρ c v.1), hc, hs]
      exact (pow_left_inj₀ hpu.le hpv.le two_ne_zero).1 e
    have hcos : cos (ang f ρ c u.1) = cos (ang f ρ c v.1) :=
      mul_left_cancel₀ hpu.ne' (by rw [hc, hρ])
    have hsin : sin (ang f ρ c u.1) = sin (ang f ρ c v.1) :=
      mul_left_cancel₀ hpu.ne' (by rw [hs, hρ])
    have hθ : SameAngle u.1 v.1 := hrep.sameAngle_iff.1 (sameAngle_of_cos_sin hcos hsin)
    refine ⟨hθ, ?_⟩
    have hg := hrep.g_eq_of_sameAngle hθ
    have hR : √(m1 ρ (ang f ρ c u.1)) = √(m1 ρ (ang f ρ c v.1)) := by rw [hq]
    rw [hR, hg] at h0 h1
    have hP := (Real.sqrt_pos.2 (h.m1_pos (ang f ρ c v.1))).ne'
    have hc' := mul_left_cancel₀ hP h0
    have hs' := mul_left_cancel₀ hP h1
    obtain ⟨k, hk⟩ := sameAngle_of_cos_sin hc' hs'
    exact ⟨k, by linarith⟩
  · rintro ⟨hθ, hφ⟩
    have hA := hrep.sameAngle_iff.2 hθ
    have hg := hrep.g_eq_of_sameAngle hθ
    have hψ : SameAngle (u.2 + shift f ρ c u.1) (v.2 + shift f ρ c v.1) := by
      obtain ⟨k, hk⟩ := hφ; exact ⟨k, by rw [hg]; linarith⟩
    have hc := cos_eq_of_sameAngle hA
    have hs := sin_eq_of_sameAngle hA
    have hcψ := cos_eq_of_sameAngle hψ
    have hsψ := sin_eq_of_sameAngle hψ
    have hρ' : ρ (ang f ρ c u.1) = ρ (ang f ρ c v.1) := by
      obtain ⟨k, hk⟩ := hA
      rw [show ang f ρ c u.1 = ang f ρ c v.1 + k * (2 * π) by linarith]
      exact (h.rad.periodic.int_mul k) _
    have hm1 : m1 ρ (ang f ρ c u.1) = m1 ρ (ang f ρ c v.1) := by simp only [m1, hρ', hc]
    have hm2 : m2 ρ (ang f ρ c u.1) = m2 ρ (ang f ρ c v.1) := by simp only [m2, hρ', hs]
    simp only [chart, frame, hm1, hm2, hcψ, hsψ]

/-! ### The field and the Boozer rows -/

theorem q_pos_chart (c : ℝ) (u : ℝ × ℝ) : 0 < q (chart f ρ c u) := by
  rw [h.q_chart]; exact h.m1_pos _

theorem gradient_chart (c : ℝ) (u : ℝ × ℝ) :
    gradient (fun x => f (mer x)) (chart f ρ c u) = frame (u.2 + shift f ρ c u.1)
      (2 * √(m1 ρ (ang f ρ c u.1)) * gt f ρ (ang f ρ c u.1)) 0 (gz f ρ (ang f ρ c u.1)) := by
  have hm := h.m1_pos (ang f ρ c u.1)
  have hd : DifferentiableAt ℝ f (√(m1 ρ (ang f ρ c u.1)) ^ 2, m2 ρ (ang f ρ c u.1)) := by
    rw [Real.sq_sqrt hm.le]; exact h.differentiableAt _
  have e := gradient_mer_frame (ψ := u.2 + shift f ρ c u.1) hd
  rw [Real.sq_sqrt hm.le] at e
  exact e

theorem field_chart (ε c : ℝ) (u : ℝ × ℝ) :
    rankOneField (ZeroMomentExample.prim ε fun x => f (mer x)) (chart f ρ c u) =
      frame (u.2 + shift f ρ c u.1)
        (2 * ε * t * gz f ρ (ang f ρ c u.1) / √(m1 ρ (ang f ρ c u.1)))
        (1 / √(m1 ρ (ang f ρ c u.1))) (-2 * (2 * ε * t * gt f ρ (ang f ρ c u.1))) := by
  have hm := h.m1_pos (ang f ρ c u.1)
  have hdf := h.differentiableAt (ang f ρ c u.1)
  obtain ⟨h1, h2⟩ := pt_sq ε hdf
  have hlev : f (m1 ρ (ang f ρ c u.1), m2 ρ (ang f ρ c u.1)) = t := h.rad.level _
  have hd : DifferentiableAt ℝ (fun p => ε * f p ^ 2)
      (√(m1 ρ (ang f ρ c u.1)) ^ 2, m2 ρ (ang f ρ c u.1)) := by
    rw [Real.sq_sqrt hm.le]; exact (hdf.pow 2).const_mul ε
  have e := rankOneField_mer_frame (ψ := u.2 + shift f ρ c u.1) (Real.sqrt_pos.2 hm) hd
  rw [Real.sq_sqrt hm.le, h1, h2, hlev] at e
  exact e

theorem gradient_chart_ne (c : ℝ) (u : ℝ × ℝ) : gradient (fun x => f (mer x)) (chart f ρ c u) ≠ 0 := by
  rw [h.gradient_chart]
  apply frame_ne_zero
  have hm := h.m1_pos (ang f ρ c u.1)
  have hN := h.nrm_pos (ang f ρ c u.1)
  have e : (2 * √(m1 ρ (ang f ρ c u.1)) * gt f ρ (ang f ρ c u.1)) ^ 2 + 0 ^ 2 +
      gz f ρ (ang f ρ c u.1) ^ 2 = nrm f ρ (ang f ρ c u.1) := by
    rw [nrm, mul_pow, mul_pow, Real.sq_sqrt hm.le]; ring
  rw [e]; exact hN.ne'

/-- **The poloidal Boozer row** `(c β, c² β + κ)` with label `v`, for `c = 2εt`. -/
theorem boozer_fst (ε : ℝ) :
    HasBoozerCoefficients (rankOneField (ZeroMomentExample.prim ε fun x => f (mer x)))
      (fun x => f (mer x)) (chart f ρ (2 * ε * t)) (1, 0) (2 * ε * t * beta f ρ)
      ((2 * ε * t) ^ 2 * beta f ρ + kappa f ρ (2 * ε * t)) := by
  intro u
  dsimp only
  rw [h.fderiv_chart_fst (2 * ε * t) u, h.field_chart ε (2 * ε * t) u,
    h.gradient_chart (2 * ε * t) u]
  set c := 2 * ε * t with hcdef
  have hm := h.m1_pos (ang f ρ c u.1)
  have hR : 0 < √(m1 ρ (ang f ρ c u.1)) := Real.sqrt_pos.2 hm
  have hR2 : √(m1 ρ (ang f ρ c u.1)) ^ 2 = m1 ρ (ang f ρ c u.1) := Real.sq_sqrt hm.le
  have hN := h.nrm_pos (ang f ρ c u.1)
  have hκ := h.ang_kappa c u.1
  set α := ang f ρ c u.1 with hα
  set R := √(m1 ρ α) with hRdef
  have hR' := hR.ne'
  refine ⟨?_, ?_⟩
  · rw [inner_frame]
    simp only [shift', num, ← hα]
    rw [← hR2]
    field_simp
    ring
  · rw [cross_frame, inner_frame, norm_sq_frame]
    have e : (2 * R * gt f ρ α) ^ 2 + 0 ^ 2 + gz f ρ α ^ 2 = nrm f ρ α := by
      rw [nrm, mul_pow, mul_pow, hR2]; ring
    have hN2 := hN.ne'
    have hkN : kappa f ρ c * nrm f ρ α =
        -(ang' f ρ c u.1 * num f ρ α * (c ^ 2 * nrm f ρ α + 1)) := by
      rw [← hκ]; unfold wt; field_simp
    rw [e, div_eq_iff hN2, add_mul, hkN]
    simp only [shift', num, nrm, ← hα]
    rw [← hR2]
    field_simp
    ring

end Hyp

end LeafChart

/-- **Equivariant leaf charts.** Every level `0 < t < b` of the star solid has an equivariant
chart whose poloidal Boozer row `(bθ, cθ)` for `B = rankOneField (ε v²)` and the label `v` is
constant, with `bθ · 2εt - cθ ≠ 0` against the toroidal row `(1, 2εt)`. -/
theorem exists_levelChart (h : IsMeridianLabel D f) (hs : IsStarData D f r b) (ε : ℝ)
    (ht : t ∈ Set.Ioo 0 b) :
    ∃ X : ℝ × ℝ → E3, ContDiff ℝ 1 X ∧
      Set.range X = leaf (mSolid f r b \ Γ) (fun x => f (mer x)) t ∧
      (∀ u v : ℝ × ℝ, X u = X v ↔ SameAngle u.1 v.1 ∧ SameAngle u.2 v.2) ∧
      HasAngularOrbit (rotatePoint 0 north) (cross north) X 1 0 1 ∧
      (∀ u, X u ∈ mSolid f r b \ Γ) ∧ (∀ u, f (mer (X u)) = t) ∧
      (∀ u, gradient (fun x => f (mer x)) (X u) ≠ 0) ∧
      ∃ bθ cθ : ℝ, HasBoozerCoefficients
        (rankOneField (ZeroMomentExample.prim ε fun x => f (mer x))) (fun x => f (mer x)) X
        (1, 0) bθ cθ ∧ bθ * (2 * ε * t) - 1 * cθ ≠ 0 := by
  have H : LeafChart.Hyp D f r b t (polarRadius f r t) := ⟨h, hs, hs.isPolarLevel h ht⟩
  refine ⟨LeafChart.chart f (polarRadius f r t) (2 * ε * t), H.contDiff_chart _,
    H.range_chart ht.2 _, H.chart_eq_iff _, H.orbit _, fun u => (H.chart_mem_leaf ht.2 _ u).1,
    H.chart_level _, H.gradient_chart_ne _, _, _, H.boozer_fst ε, ?_⟩
  have hk := H.kappa_pos (2 * ε * t)
  intro h0
  nlinarith

end

end QS.ZeroMomentExample
