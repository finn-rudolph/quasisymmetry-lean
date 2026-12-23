module

public import QS.Proofs.CoreExampleControls
public import QS.Proofs.CoreExampleStar
public import QS.Proofs.CoreExampleBoozer
public import QS.Proofs.CoreExampleMeridian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import QS.Proofs.CoreControlMeridian
import QS.Proofs.CoreControlLeaf

/-! Star-shaped meridian levels of the two rank-one examples (`QS.CoreExample.Axi.IsStar`,
`Axi.IsBoundary`):

* vertical: `r = 1/20`, `b = 10⁻⁶`, by polynomial bounds;
* radial: `r = 1/10`, `b = 1/20000`, from `log t ≤ t - 1`, `1 - 1/t ≤ log t` and the sign of
  `h'(t) = (t + 1) log t + 2 - 2t` (monotone, zero at `t = 1`), which also gives `h ≥ 0` for
  `h(t) = (t²/2 + t) log t - 5t²/4 + t + 1/4`. -/

@[expose] public section

namespace QS.CoreExample

open Real FillingExample RotationExample
open scoped ContDiff

/-! ### The vertical control -/

theorem vert_star : vertAxi.IsStar (1 / 20) := by
  intro u z h0 h1
  have key : u * vertAxi.Pv (1 + u) z + z * vertAxi.Zv (1 + u) z =
      4 * u ^ 4 + (1 + 3 * u / 2 - 96 * u ^ 2 - 120 * u ^ 3) * z ^ 2 +
        (64 + 320 * u + 288 * u ^ 2) * z ^ 4 - (384 / 5 + 448 * u / 5) * z ^ 6 := by
    simp only [vertAxi, Axi.Pv, Axi.Zv]; ring
  rw [key]
  have hu2 : u ^ 2 ≤ 1 / 400 := by nlinarith [sq_nonneg z]
  have hz2 : z ^ 2 ≤ 1 / 400 := by nlinarith [sq_nonneg u]
  have hulo : -(1 / 20) ≤ u := by nlinarith [sq_nonneg (u + 1 / 20)]
  have huhi : u ≤ 1 / 20 := by nlinarith [sq_nonneg (u - 1 / 20)]
  have hu3 : u ^ 3 ≤ u ^ 2 / 20 := by nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.2 huhi)]
  have hc1 : 1 / 2 ≤ 1 + 3 * u / 2 - 96 * u ^ 2 - 120 * u ^ 3 := by nlinarith
  have hc2 : 0 ≤ 64 + 320 * u + 288 * u ^ 2 := by nlinarith [sq_nonneg u]
  have hc3 : 384 / 5 + 448 * u / 5 ≤ 100 := by linarith
  have hw : 0 ≤ z ^ 2 := sq_nonneg z
  have hz6 : z ^ 6 ≤ z ^ 2 / 160000 := by
    have : z ^ 6 = z ^ 2 * (z ^ 2) ^ 2 := by ring
    rw [this]
    have h4 : (z ^ 2) ^ 2 ≤ 1 / 160000 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 hw]
  have hz6' : 0 ≤ z ^ 6 := by positivity
  have e1 : z ^ 2 / 2 ≤ (1 + 3 * u / 2 - 96 * u ^ 2 - 120 * u ^ 3) * z ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hc1 hw]
  have e2 : 0 ≤ (64 + 320 * u + 288 * u ^ 2) * z ^ 4 := mul_nonneg hc2 (by positivity)
  have e3 : (384 / 5 + 448 * u / 5) * z ^ 6 ≤ 100 * (z ^ 2 / 160000) := by
    have hc3' : 0 ≤ 384 / 5 + 448 * u / 5 := by linarith
    calc (384 / 5 + 448 * u / 5) * z ^ 6 ≤ 100 * z ^ 6 := mul_le_mul_of_nonneg_right hc3 hz6'
      _ ≤ 100 * (z ^ 2 / 160000) := by linarith
  have hpos : 0 < 4 * u ^ 4 + z ^ 2 / 4 := by
    by_cases hz : z = 0
    · subst hz
      have : 0 < u ^ 2 := by simpa using h0
      have : 0 < u ^ 4 := by nlinarith [mul_pos this this]
      linarith
    · have : 0 < z ^ 2 := by positivity
      nlinarith [pow_two_nonneg (u ^ 2)]
  nlinarith

theorem vert_boundary : vertAxi.IsBoundary (1 / 20) (1 / 1000000) := by
  intro u z h
  have key : vertAxi.g (1 + u) z = u ^ 4 + (1 + u) * (1 / 2 - 24 * u ^ 2) * z ^ 2 +
      (16 + 64 * u + 48 * u ^ 2) * z ^ 4 - 64 / 5 * (1 + u) * z ^ 6 := by
    simp only [vertAxi, Axi.g]; ring
  rw [key]
  have hu2 : u ^ 2 ≤ 1 / 400 := by nlinarith [sq_nonneg z]
  have hz2 : z ^ 2 = 1 / 400 - u ^ 2 := by linarith
  have hulo : -(1 / 20) ≤ u := by nlinarith [sq_nonneg (u + 1 / 20)]
  have huhi : u ≤ 1 / 20 := by nlinarith [sq_nonneg (u - 1 / 20)]
  have hw : 0 ≤ z ^ 2 := sq_nonneg z
  have hc1 : 2 / 5 ≤ (1 + u) * (1 / 2 - 24 * u ^ 2) := by nlinarith
  have hc2 : 0 ≤ 16 + 64 * u + 48 * u ^ 2 := by nlinarith [sq_nonneg u]
  have hz6 : z ^ 6 ≤ z ^ 2 / 160000 := by
    have : z ^ 6 = z ^ 2 * (z ^ 2) ^ 2 := by ring
    rw [this]
    have h4 : (z ^ 2) ^ 2 ≤ 1 / 160000 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 hw]
  have e1 : 2 / 5 * z ^ 2 ≤ (1 + u) * (1 / 2 - 24 * u ^ 2) * z ^ 2 :=
    mul_le_mul_of_nonneg_right hc1 hw
  have e2 : 0 ≤ (16 + 64 * u + 48 * u ^ 2) * z ^ 4 := mul_nonneg hc2 (by positivity)
  have e3 : 64 / 5 * (1 + u) * z ^ 6 ≤ 14 * (z ^ 2 / 160000) := by
    have hz6' : 0 ≤ z ^ 6 := by positivity
    calc 64 / 5 * (1 + u) * z ^ 6 ≤ 14 * z ^ 6 :=
          mul_le_mul_of_nonneg_right (by linarith) hz6'
      _ ≤ 14 * (z ^ 2 / 160000) := by linarith
  have hmin : 1 / 1000000 ≤ u ^ 4 + z ^ 2 / 3 := by
    rw [hz2]
    nlinarith [mul_nonneg (sub_nonneg.2 hu2) (show 0 ≤ 1 / 3 - 1 / 400 - u ^ 2 by nlinarith)]
  nlinarith

/-! ### The radial control -/

/-- `h(t)`, the logarithmic part of the radial quadratic. -/
noncomputable def hfun (t : ℝ) : ℝ := (t ^ 2 / 2 + t) * log t - 5 * t ^ 2 / 4 + t + 1 / 4

/-- `h'(t)`. -/
noncomputable def hp (t : ℝ) : ℝ := (t + 1) * log t + 2 - 2 * t

theorem hasDerivAt_hfun {t : ℝ} (ht : 0 < t) : HasDerivAt hfun (hp t) t := by
  have hi := hasDerivAt_id' t
  have hl := Real.hasDerivAt_log ht.ne'
  refine (((((hi.pow 2).div_const 2).add hi).mul hl).sub ((hi.pow 2).const_mul 5 |>.div_const 4)
    |>.add hi |>.add_const (1 / 4)).congr_deriv ?_
  simp only [hp]
  norm_num
  field_simp
  ring

theorem hasDerivAt_hp {t : ℝ} (ht : 0 < t) : HasDerivAt hp (log t + t⁻¹ - 1) t := by
  have hi := hasDerivAt_id' t
  have hl := Real.hasDerivAt_log ht.ne'
  refine ((((hi.add_const 1).mul hl).add_const 2).sub (hi.const_mul 2)).congr_deriv ?_
  field_simp
  ring

theorem hp_one : hp 1 = 0 := by simp [hp]

theorem hfun_one : hfun 1 = 0 := by norm_num [hfun]

theorem hp_monotoneOn : MonotoneOn hp (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun t ht => (hasDerivAt_hp ht).continuousAt.continuousWithinAt)
    (fun t ht => (hasDerivAt_hp (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht => ?_
  have ht' : 0 < t := interior_subset ht
  rw [(hasDerivAt_hp ht').deriv]
  linarith [Real.one_sub_inv_le_log_of_pos ht']

theorem u_hp_nonneg {u : ℝ} (hu : 0 < 1 + u) : 0 ≤ u * hp (1 + u) := by
  rcases le_or_gt 0 u with h | h
  · have := hp_monotoneOn (show (1 : ℝ) ∈ Set.Ioi 0 from one_pos) (show 1 + u ∈ Set.Ioi 0 from hu)
      (by linarith)
    rw [hp_one] at this
    exact mul_nonneg h this
  · have := hp_monotoneOn (show 1 + u ∈ Set.Ioi 0 from hu) (show (1 : ℝ) ∈ Set.Ioi 0 from one_pos)
      (by linarith)
    rw [hp_one] at this
    nlinarith

theorem hfun_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ hfun t := by
  rcases le_or_gt 1 t with h | h
  · have hmono : MonotoneOn hfun (Set.Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (fun s hs => (hasDerivAt_hfun (by linarith [hs.out] : (0 : ℝ) < s)).continuousAt.continuousWithinAt)
        (fun s hs => ?_) fun s hs => ?_
      · rw [interior_Ici] at hs
        exact (hasDerivAt_hfun (by linarith [hs.out] : (0 : ℝ) < s)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hs
        have hs0 : (0 : ℝ) < s := by linarith [hs.out]
        rw [(hasDerivAt_hfun hs0).deriv]
        have := hp_monotoneOn (show (1 : ℝ) ∈ Set.Ioi 0 from one_pos) (show s ∈ Set.Ioi 0 from hs0)
          (le_of_lt hs.out)
        rwa [hp_one] at this
    have := hmono (show (1 : ℝ) ∈ Set.Ici 1 from le_rfl) (show t ∈ Set.Ici 1 from h) h
    rwa [hfun_one] at this
  · have hanti : AntitoneOn hfun (Set.Ioc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        (fun s hs => (hasDerivAt_hfun hs.1).continuousAt.continuousWithinAt)
        (fun s hs => ?_) fun s hs => ?_
      · rw [interior_Ioc] at hs
        exact (hasDerivAt_hfun hs.1).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc] at hs
        rw [(hasDerivAt_hfun hs.1).deriv]
        have := hp_monotoneOn (show s ∈ Set.Ioi 0 from hs.1) (show (1 : ℝ) ∈ Set.Ioi 0 from one_pos)
          (le_of_lt hs.2)
        rwa [hp_one] at this
    have := hanti ⟨ht, h.le⟩ ⟨one_pos, le_rfl⟩ h.le
    rwa [hfun_one] at this

theorem u_log_le {u : ℝ} (hu : 1 / 2 ≤ 1 + u) : u * log (1 + u) ≤ 2 * u ^ 2 := by
  have ht : 0 < 1 + u := by linarith
  rcases le_or_gt 0 u with h | h
  · have := Real.log_le_sub_one_of_pos ht
    nlinarith
  · have h1 := Real.one_sub_inv_le_log_of_pos ht
    have h2 : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
    rw [h2] at h1
    have h3 : u * log (1 + u) ≤ u * (u / (1 + u)) := mul_le_mul_of_nonpos_left h1 h.le
    have h4 : u * (u / (1 + u)) ≤ 2 * u ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ ht]
      nlinarith [sq_nonneg u]
    linarith

theorem k_le {u : ℝ} (hu : 0 < 1 + u) : (1 + u) * log (1 + u) - (1 + u) + 1 ≤ u ^ 2 := by
  have := Real.log_le_sub_one_of_pos hu
  nlinarith [mul_le_mul_of_nonneg_left this hu.le]

theorem rad_star : radAxi.IsStar (1 / 10) := by
  intro u z h0 h1
  have hu2 : u ^ 2 ≤ 1 / 100 := by nlinarith [sq_nonneg z]
  have hz2 : z ^ 2 ≤ 1 / 100 := by nlinarith [sq_nonneg u]
  have hulo : -(1 / 10) ≤ u := by nlinarith [sq_nonneg (u + 1 / 10)]
  have ht : 0 < 1 + u := by linarith
  set L := log (1 + u) with hL
  have key : u * radAxi.Pv (1 + u) z + z * radAxi.Zv (1 + u) z =
      u ^ 2 / 4 + 3 / 2 * (u * hp (1 + u)) - 3 * (u * L) * z ^ 2 -
        6 * ((1 + u) * L - (1 + u) + 1) * z ^ 2 + 4 * z ^ 4 := by
    simp only [radAxi, Axi.Pv, Axi.Zv, hp]; ring
  rw [key]
  have a1 := u_hp_nonneg ht
  have a2 := u_log_le (u := u) (by linarith)
  have a3 := k_le ht
  have hw : 0 ≤ z ^ 2 := sq_nonneg z
  have b2 : (u * L) * z ^ 2 ≤ 2 * u ^ 2 * z ^ 2 := mul_le_mul_of_nonneg_right a2 hw
  have b3 : ((1 + u) * L - (1 + u) + 1) * z ^ 2 ≤ u ^ 2 * z ^ 2 := mul_le_mul_of_nonneg_right a3 hw
  have b4 : u ^ 2 * z ^ 2 ≤ u ^ 2 / 100 := by nlinarith [sq_nonneg u]
  have hpos : 0 < u ^ 2 / 8 + 4 * z ^ 4 := by
    by_cases hz : z = 0
    · subst hz
      have : 0 < u ^ 2 := by simpa using h0
      linarith
    · have : 0 < z ^ 2 := by positivity
      nlinarith [sq_nonneg u]
  nlinarith

theorem rad_boundary : radAxi.IsBoundary (1 / 10) (1 / 20000) := by
  intro u z h
  have hu2 : u ^ 2 ≤ 1 / 100 := by nlinarith [sq_nonneg z]
  have hz2 : z ^ 2 = 1 / 100 - u ^ 2 := by linarith
  have hulo : -(1 / 10) ≤ u := by nlinarith [sq_nonneg (u + 1 / 10)]
  have ht : 0 < 1 + u := by linarith
  have key : radAxi.g (1 + u) z = u ^ 2 / 8 + 3 / 2 * hfun (1 + u) -
      3 * ((1 + u) * log (1 + u) - (1 + u) + 1) * z ^ 2 + z ^ 4 := by
    simp only [radAxi, Axi.g, hfun]; ring
  rw [key]
  have a1 := hfun_nonneg ht
  have a3 := k_le ht
  have hw : 0 ≤ z ^ 2 := sq_nonneg z
  have b3 : ((1 + u) * log (1 + u) - (1 + u) + 1) * z ^ 2 ≤ u ^ 2 * z ^ 2 :=
    mul_le_mul_of_nonneg_right a3 hw
  have b4 : u ^ 2 * z ^ 2 ≤ u ^ 2 / 100 := by nlinarith [sq_nonneg u]
  have hz4 : z ^ 4 = (1 / 100 - u ^ 2) ^ 2 := by rw [← hz2]; ring
  nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]

/-! ### The midplane bound of `varying_star` -/

theorem vert_d0 (s : ℝ) (h0 : 0 < s) (h1 : s < 1 / 20) :
    4 * vertAxi.d0 (1 + s) ^ 2 ≤ s / (1 + s) := by
  have hd : vertAxi.d0 (1 + s) = 4 * s ^ 3 := by simp only [vertAxi]; ring
  rw [hd, le_div_iff₀ (by linarith)]
  have h5 : s ^ 5 ≤ (1 / 20) ^ 5 := pow_le_pow_left₀ h0.le h1.le 5
  have h6 : 64 * s ^ 5 * (1 + s) ≤ 1 := by
    have := mul_le_mul h5 (show 1 + s ≤ 2 by linarith) (by linarith) (by norm_num)
    norm_num at this ⊢
    linarith
  have e : 4 * (4 * s ^ 3) ^ 2 * (1 + s) = s * (64 * s ^ 5 * (1 + s)) := by ring
  rw [e]
  calc s * (64 * s ^ 5 * (1 + s)) ≤ s * 1 := mul_le_mul_of_nonneg_left h6 h0.le
    _ = s := mul_one s

theorem rad_d0 (s : ℝ) (h0 : 0 < s) (h1 : s < 1 / 10) :
    4 * radAxi.d0 (1 + s) ^ 2 ≤ s / (1 + s) := by
  have hd : radAxi.d0 (1 + s) = s / 4 + 3 / 2 * hp (1 + s) := by simp only [radAxi, hp]; ring
  have hp0 : 0 ≤ hp (1 + s) :=
    le_of_mul_le_mul_left (by rw [mul_zero]; exact u_hp_nonneg (by linarith)) h0
  have hp1 : hp (1 + s) ≤ s ^ 2 := by
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + s by linarith)
    simp only [hp]
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1 + s + 1 by linarith)]
  have hd0 : 0 ≤ radAxi.d0 (1 + s) := by rw [hd]; linarith
  have hd1 : radAxi.d0 (1 + s) ≤ 2 / 5 * s := by rw [hd]; nlinarith
  rw [le_div_iff₀ (by linarith)]
  have hsq : radAxi.d0 (1 + s) ^ 2 ≤ (2 / 5 * s) ^ 2 := pow_le_pow_left₀ hd0 hd1 2
  nlinarith [mul_le_mul_of_nonneg_right hsq (show 0 ≤ 1 + s by linarith),
    mul_le_mul_of_nonneg_left h1.le h0.le, mul_le_mul_of_nonneg_right h1.le (sq_nonneg s)]

/-! ### The fillings from their geometry

For each control, a smooth disk chart of its star-shaped meridian section (`meridian_*`, from
`Axi.exists_meridianChart`; the revolution is `isOpenSolidTorus_revolve`) and an equivariant
chart with constant poloidal Boozer row on each of its leaves (`rotChart_*`, from
`Axi.exists_rotChart`) come from the `CoreControl*` modules. Everything else in
`RankOneGeometry` comes from `Axi.rankOneGeometry_of_star`, `Axi.chart_of_rotChart` and the
inequalities above. -/

/-- The solid of the vertical control: `Ψ_v < 10⁻⁶` inside the meridian disk of radius `1/20`. -/
noncomputable abbrev vertSolid : Set E3 := vertAxi.starSolid (1 / 20) (1 / 1000000)

/-- The solid of the radial control: `Ψ_r < 1/20000` inside the meridian disk of radius `1/10`. -/
noncomputable abbrev radSolid : Set E3 := radAxi.starSolid (1 / 10) (1 / 20000)

/-- The meridian section of the vertical solid,
`{(t, z) : t > 0, (t - 1)² + z² < 1/400, g(t, z) < 10⁻⁶}` in `(t, z) = (R², z)`, is a smooth
disk: the image of the open unit disk under an injective smooth map with bijective derivative.
The section is strictly star-shaped about `(1, 0)` (`vert_star`) and its boundary is the level
`g = 10⁻⁶` within the disk of radius `1/20` (`vert_boundary`); the chart is the inverse of
`v ↦ v / √(|v|² + b - g)` (`Axi.exists_meridianChart`). -/
theorem meridian_vertical :
    ∃ D : ℝ × ℝ → ℝ × ℝ, IsMeridianChart D (vertAxi.meridianSection (1 / 20) (1 / 1000000)) :=
  Axi.exists_meridianChart vertAxi_good (by simp [vertAxi]) (by norm_num) (by norm_num)
    (by norm_num) vert_star vert_boundary

theorem solid_vertical : IsOpenSolidTorus vertSolid := by
  obtain ⟨D, hD⟩ := meridian_vertical
  exact Axi.isOpenSolidTorus_starSolid hD

/-- On each leaf of the vertical solid, an equivariant chart
(`X (θ, φ + v) = rotatePoint 0 north v (X (θ, φ))`) with constant poloidal Boozer row
(`Axi.IsRotChart`). The toroidal row and the strength phase are then automatic
(`Axi.IsRotChart.rep`, `Axi.varying_star`). Writing `X (θ, φ) = rot (φ + ν θ) (R θ, 0, Z θ)`,
the two Boozer rows fix the meridian part `λ (K × ∇Ψ) / √q` of `∂_θ X`, with
`λ = (b_θ - c_θ) √q / (|∇Ψ|² + 1)`, and the drift `ν' = (b_θ - c_θ) / (|∇Ψ|² + 1) + c_θ`; the
constants come from closing the meridian level curve after `2π` with zero net drift. The curve
is the star-shaped meridian level of `vert_star`, in polar form with a smooth radius
(`Axi.exists_rotChart`). -/
theorem rotChart_vertical : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 1000000), ∃ X : ℝ × ℝ → E3,
    vertAxi.IsRotChart (leaf (vertSolid \ Γ) vertAxi.psi t) X :=
  fun _ ht => Axi.exists_rotChart vertAxi_good (by simp [vertAxi]) (by norm_num) (by norm_num)
    vert_star vert_boundary ht

theorem chart_vertical : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 1000000), ∃ (X : ℝ × ℝ → E3) (c : ℝ → ℝ),
    IsPrimitiveRepresentation (leaf (vertSolid \ Γ) vertAxi.psi t) (rankOneField vertAxi.psi)
      vertAxi.psi X 1 0 c ∧ HasAngularOrbit (rotatePoint 0 north) (cross north) X 1 0 1 :=
  fun t ht => by
    obtain ⟨X, hX⟩ := rotChart_vertical t ht
    exact Axi.chart_of_rotChart vertAxi_good (by simp [vertAxi]) (by norm_num) (by norm_num)
      vert_star vert_boundary vert_d0 ht hX

/-- As `meridian_vertical`, for the radial section (`rad_star`, `rad_boundary`). -/
theorem meridian_radial :
    ∃ D : ℝ × ℝ → ℝ × ℝ, IsMeridianChart D (radAxi.meridianSection (1 / 10) (1 / 20000)) :=
  Axi.exists_meridianChart radAxi_good (by norm_num [radAxi]) (by norm_num) (by norm_num)
    (by norm_num) rad_star rad_boundary

theorem solid_radial : IsOpenSolidTorus radSolid := by
  obtain ⟨D, hD⟩ := meridian_radial
  exact Axi.isOpenSolidTorus_starSolid hD

/-- As `rotChart_vertical`, for the radial control. -/
theorem rotChart_radial : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 20000), ∃ X : ℝ × ℝ → E3,
    radAxi.IsRotChart (leaf (radSolid \ Γ) radAxi.psi t) X :=
  fun _ ht => Axi.exists_rotChart radAxi_good (by norm_num [radAxi]) (by norm_num) (by norm_num)
    rad_star rad_boundary ht

theorem chart_radial : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 20000), ∃ (X : ℝ × ℝ → E3) (c : ℝ → ℝ),
    IsPrimitiveRepresentation (leaf (radSolid \ Γ) radAxi.psi t) (rankOneField radAxi.psi)
      radAxi.psi X 1 0 c ∧ HasAngularOrbit (rotatePoint 0 north) (cross north) X 1 0 1 :=
  fun t ht => by
    obtain ⟨X, hX⟩ := rotChart_radial t ht
    exact Axi.chart_of_rotChart radAxi_good (by norm_num [radAxi]) (by norm_num) (by norm_num)
      rad_star rad_boundary rad_d0 ht hX

theorem rankOneGeometry_vertical : RankOneGeometry vertAxi.psi vertSolid (1 / 1000000) :=
  Axi.rankOneGeometry_of_star vertAxi_good (by simp [vertAxi]) (by norm_num) (by norm_num)
    (by norm_num) vert_star vert_boundary solid_vertical chart_vertical

theorem rankOneGeometry_radial : RankOneGeometry radAxi.psi radSolid (1 / 20000) :=
  Axi.rankOneGeometry_of_star radAxi_good (by norm_num [radAxi]) (by norm_num) (by norm_num)
    (by norm_num) rad_star rad_boundary solid_radial chart_radial

theorem hasRankOneFilling_vertical (p₀ : ℝ) :
    HasRankOneFilling verticalPrimitive (fun _ => north) p₀ := by
  rw [← vertAxi_psi]
  exact Axi.hasRankOneFilling_of vertAxi_good vertAxi_gs (by simp [vertAxi]) (by simp [vertAxi])
    rankOneGeometry_vertical _ (fun x hx => by rw [vertAxi_psi]; exact vertical_hessian hx) p₀

theorem hasRankOneFilling_radial (p₀ : ℝ) : HasRankOneFilling radialPrimitive id p₀ := by
  rw [← radAxi_psi]
  exact Axi.hasRankOneFilling_of radAxi_good radAxi_gs (by norm_num [radAxi]) (by norm_num [radAxi])
    rankOneGeometry_radial _ (fun x hx => by rw [radAxi_psi]; exact radial_hessian hx) p₀

end QS.CoreExample
