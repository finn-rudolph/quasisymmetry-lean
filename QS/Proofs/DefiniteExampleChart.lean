module

public import QS.Proofs.DefiniteExampleField
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Regular levels in the same disk coordinates as the solid. Restrict its
chart to a disk circle of radius 2r and allow the usual angle and longitude
changes. The key differential identity expresses a meridian tangent as a
linear combination of B and the generator K. -/

@[expose] public section

namespace QS.DefiniteExample

open Real FillingExample RotationExample CoreExample

noncomputable section

def rad (r α : ℝ) : ℝ := √(4 + r * cos α)
def sigma (r α : ℝ) : ℝ := √(2 - r * cos α)
def height (r α : ℝ) : ℝ := -(r * sin α) / (2 * sigma r α)
def point (r ψ α : ℝ) : E3 := frame ψ (rad r α) 0 (height r α)
def polar (r α : ℝ) : ℝ × ℝ := (2 * r * cos α, 2 * r * sin α)
def surface (r : ℝ) (a g : ℝ → ℝ) (u : ℝ × ℝ) : E3 := point r (u.2 + g u.1) (a u.1)

variable {r ε : ℝ} {a g a' g' : ℝ → ℝ}

theorem polar_sq (r α : ℝ) :
    (polar r α).1 ^ 2 + (polar r α).2 ^ 2 = 4 * r ^ 2 := by
  simp only [polar]
  linear_combination 4 * r ^ 2 * sin_sq_add_cos_sq α

theorem point_eq (r ψ α : ℝ) : point r ψ α = revolveChart mer (ψ, polar r α) := by
  simp only [point, revolveChart, mer, polar, rad, height, sigma]
  ring_nf

theorem point_periodic (r ψ : ℝ) : Function.Periodic (point r ψ) (2 * π) := fun α => by
  simp [point, rad, height, sigma]

theorem point_rot (r ψ α v : ℝ) :
    rotatePoint 0 north v (point r ψ α) = point r (ψ + v) α :=
  rot_frame _ _ _ _ _

section

variable (hr : 0 < r) (hr' : r < 1 / 2)
include hr hr'

theorem polar_mem (α : ℝ) : polar r α ∈ unitDisk := by
  unfold unitDisk
  rw [Set.mem_ofPred_eq, polar_sq]
  nlinarith

theorem point_mem (ψ α : ℝ) : point r ψ α ∈ U := by
  rw [point_eq]
  change revolveChart mer _ ∈ revolve sectionSet
  rw [← meridian.image_chart section_pos]
  exact ⟨_, polar_mem hr hr' α, rfl⟩

theorem point_level (ψ α : ℝ) : s (point r ψ α) = r ^ 2 := by
  rw [point_eq, solid_level (show (ψ, polar r α) ∈ solidCover from polar_mem hr hr' α)]
  dsimp only
  rw [polar_sq]
  ring

theorem point_leaf (ψ α : ℝ) : point r ψ α ∈ leaf (U \ Γ) s (r ^ 2) := by
  have he := point_level hr hr' ψ α
  exact ⟨⟨point_mem hr hr' ψ α, fun hx =>
    (pow_ne_zero 2 hr.ne') (he.symm.trans (s_axis hx))⟩, he⟩

theorem radicands (α : ℝ) : 0 < 4 + r * cos α ∧ 0 < 2 - r * cos α := by
  constructor <;> nlinarith [neg_one_le_cos α, cos_le_one α]

theorem rad_pos (α : ℝ) : 0 < rad r α := Real.sqrt_pos.mpr (radicands hr hr' α).1

theorem sigma_pos (α : ℝ) : 0 < sigma r α := Real.sqrt_pos.mpr (radicands hr hr' α).2

theorem rad_sq (α : ℝ) : rad r α ^ 2 = 4 + r * cos α :=
  Real.sq_sqrt (radicands hr hr' α).1.le

theorem sigma_sq (α : ℝ) : sigma r α ^ 2 = 2 - r * cos α :=
  Real.sq_sqrt (radicands hr hr' α).2.le

theorem smooth_surface (h : IsReparam a g a' g') : ContDiff ℝ 1 (surface r a g) := by
  have hc : ContDiff ℝ 1 (fun u : ℝ × ℝ => (u.2 + g u.1, polar r (a u.1))) := by
    have ha := h.contDiffA
    have hg := h.contDiffg
    unfold polar
    fun_prop
  have hm : Set.MapsTo (fun u : ℝ × ℝ => (u.2 + g u.1, polar r (a u.1))) Set.univ solidCover :=
    fun u _ => polar_mem hr hr' (a u.1)
  have he : surface r a g =
      revolveChart mer ∘ (fun u : ℝ × ℝ => (u.2 + g u.1, polar r (a u.1))) :=
    funext fun _ => point_eq _ _ _
  rw [he, ← contDiffOn_univ]
  exact ((meridian.contDiffOn_chart section_pos).of_le (m := 1) (by simp)).comp hc.contDiffOn hm

theorem range_surface (h : IsReparam a g a' g') :
    Set.range (surface r a g) = leaf (U \ Γ) s (r ^ 2) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    exact point_leaf hr hr' _ _
  rintro x ⟨⟨hx, -⟩, he⟩
  change x ∈ revolve sectionSet at hx
  rw [← meridian.image_chart section_pos] at hx
  obtain ⟨⟨ψ, y⟩, hy, rfl⟩ := hx
  rw [solid_level hy] at he
  have hsq : y.1 ^ 2 + y.2 ^ 2 = (2 * r) ^ 2 := by dsimp only at he; linarith
  obtain ⟨α, hc, hs⟩ := exists_polar (show y.1 ^ 2 + y.2 ^ 2 ≠ 0 by rw [hsq]; positivity)
  rw [hsq, Real.sqrt_sq (by positivity)] at hc hs
  obtain ⟨θ, hθ⟩ := h.surjA α
  refine ⟨(θ, ψ - g θ), ?_⟩
  have hp : polar r α = y := Prod.ext hc.symm hs.symm
  simp only [surface, point_eq, hθ, sub_add_cancel, hp]

theorem fibers_surface (h : IsReparam a g a' g') (u v : ℝ × ℝ) :
    surface r a g u = surface r a g v ↔ SameAngle u.1 v.1 ∧ SameAngle u.2 v.2 := by
  simp only [surface, point_eq]
  rw [meridian.chart_eq_iff section_pos
    (show (u.2 + g u.1, polar r (a u.1)) ∈ solidCover from polar_mem hr hr' _)
    (show (v.2 + g v.1, polar r (a v.1)) ∈ solidCover from polar_mem hr hr' _)]
  dsimp only
  have hn : 2 * r ≠ 0 := by positivity
  constructor
  · rintro ⟨hpol, k, hk⟩
    have hc := mul_left_cancel₀ hn (congrArg Prod.fst hpol : 2 * r * cos (a u.1) =
      2 * r * cos (a v.1))
    have hs := mul_left_cancel₀ hn (congrArg Prod.snd hpol : 2 * r * sin (a u.1) =
      2 * r * sin (a v.1))
    have ht := h.sameAngle_iff.mp (sameAngle_of_cos_sin hc hs)
    rw [h.g_eq_of_sameAngle ht, add_sub_add_right_eq_sub] at hk
    exact ⟨ht, k, hk⟩
  · rintro ⟨ht, k, hk⟩
    have ha := h.sameAngle_iff.mpr ht
    refine ⟨?_, k, ?_⟩
    · simp only [polar, cos_eq_of_sameAngle ha, sin_eq_of_sameAngle ha]
    · rw [h.g_eq_of_sameAngle ht, add_sub_add_right_eq_sub, hk]

theorem orbit_surface (h : IsReparam a g a' g') :
    HasAngularOrbit (rotatePoint 0 north) (cross north) (surface r a g) 1 0 1 := by
  intro u
  simp only [Int.cast_zero, Int.cast_one, one_smul]
  constructor
  · rw [fderiv_prod_snd ((smooth_surface hr hr' h).differentiable one_ne_zero u)]
    have hd := hasDerivAt_frame ((hasDerivAt_id' u.2).add_const (g u.1))
      (hasDerivAt_const u.2 (rad r (a u.1))) (hasDerivAt_const u.2 (height r (a u.1)))
    rw [surface, point, cross_north_frame, neg_zero]
    simpa only [surface, point, mul_one] using hd.deriv.symm
  · intro v
    simp only [surface, point_rot, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul,
      mul_zero, add_zero, mul_one]
    congr 1
    ring

end

/-! ### The meridian derivative -/

def drad (r α : ℝ) : ℝ := r * -sin α / (2 * rad r α)
def dheight (r α : ℝ) : ℝ :=
  (-(r * cos α) * (2 * sigma r α) - -(r * sin α) * (2 * (-(r * -sin α) /
    (2 * sigma r α)))) / (2 * sigma r α) ^ 2

/-- Positive time factor and signed azimuthal drift per meridian angle. -/
def rate (r α : ℝ) : ℝ := 1 / (8 * sigma r α)
def drift (ε r α : ℝ) : ℝ := ε * rate r α * pairing (r ^ 2) / rad r α ^ 2

section

variable (hr : 0 < r) (hr' : r < 1 / 2)
include hr hr'

theorem deriv_rad (α : ℝ) : HasDerivAt (rad r) (drad r α) α :=
  (((hasDerivAt_cos α).const_mul r).const_add 4).sqrt (radicands hr hr' α).1.ne'

theorem deriv_height (α : ℝ) : HasDerivAt (height r) (dheight r α) α := by
  have hd := (((hasDerivAt_cos α).const_mul r).const_sub 2).sqrt (radicands hr hr' α).2.ne'
  exact ((hasDerivAt_sin α).const_mul r).neg.div (hd.const_mul 2)
    (mul_ne_zero (by norm_num) (sigma_pos hr hr' α).ne')

theorem field_point (ε ψ α : ℝ) :
    field ε (point r ψ α) =
      frame ψ (ε * Z (point r ψ α) / rad r α) (pairing (r ^ 2) / rad r α)
        (-ε * R (point r ψ α)) := by
  have hq : q (point r ψ α) = rad r α ^ 2 := by simp [point, q_frame]
  have hp := rad_pos hr hr' α
  rw [field_eq ε (q_pos (point_mem hr hr' ψ α)).ne']
  simp only [components, A, point_level hr hr', hq]
  apply ext3 <;> simp only [point, frame_apply0, frame_apply1, frame_apply2, fin3_apply0,
    fin3_apply1, fin3_apply2] <;> field_simp <;> ring

theorem drad_eq (ψ α : ℝ) :
    drad r α = rate r α * Z (point r ψ α) / rad r α := by
  have hs := sigma_pos hr hr' α
  have hp := rad_pos hr hr' α
  have h : 6 - q (point r ψ α) = sigma r α ^ 2 := by
    simp only [point, q_frame, rad_sq hr hr', sigma_sq hr hr']
    ring
  rw [drad, rate, Z, h, point, frame_apply2, height]
  field_simp

theorem dheight_eq (ψ α : ℝ) :
    dheight r α = -(rate r α * R (point r ψ α)) := by
  have hs := sigma_pos hr hr' α
  simp only [dheight, rate, R, point, q_frame, frame_apply2, rad_sq hr hr', height]
  field_simp
  ring

/-- No expansion of either Boozer row is needed once the tangent is in the
basis B, K. The sign of the physical poloidal field enters both coefficients. -/
theorem meridian_tangent (hε : ε = 1 ∨ ε = -1) (ψ α u v : ℝ) :
    frame ψ (drad r α * u) (rad r α * v) (dheight r α * u) =
      (ε * rate r α * u) • field ε (point r ψ α) +
        (v - drift ε r α * u) • cross north (point r ψ α) := by
  have hp := rad_pos hr hr' α
  have hK : cross north (point r ψ α) = frame ψ 0 (rad r α) 0 := by
    rw [point, cross_north_frame, neg_zero]
  rw [field_point hr hr', hK, frame_smul, frame_smul, frame_add, drad_eq hr hr' ψ,
    dheight_eq hr hr' ψ, drift]
  rcases hε with rfl | rfl <;> congr 1 <;> field_simp <;> ring

theorem derivative_surface (hε : ε = 1 ∨ ε = -1) (h : IsReparam a g a' g') (u : ℝ × ℝ) :
    fderiv ℝ (surface r a g) u (1, 0) =
      (ε * rate r (a u.1) * a' u.1) • field ε (surface r a g u) +
        (g' u.1 - drift ε r (a u.1) * a' u.1) • cross north (surface r a g u) := by
  rw [fderiv_prod_fst ((smooth_surface hr hr' h).differentiable one_ne_zero u)]
  have hd := hasDerivAt_frame ((h.derivg u.1).const_add u.2)
    ((deriv_rad hr hr' (a u.1)).comp u.1 (h.derivA u.1))
    ((deriv_height hr hr' (a u.1)).comp u.1 (h.derivA u.1))
  exact hd.deriv.trans (meridian_tangent hr hr' hε _ _ _ _)

end

end

end QS.DefiniteExample
