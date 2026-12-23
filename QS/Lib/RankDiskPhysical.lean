module

public import QS.Statements.RankOneDisk
import QS.Lib.RankGaugeAssembly
import QS.Lib.RankDiskFrenet
import QS.Lib.RankDiskAxis
import QS.Lib.RankDiskTilt
import QS.Lib.RankDiskSelect
import QS.Lib.RankDiskFrameJet
import QS.Lib.RankDiskFrameCurl
import QS.Lib.RankDiskReconstructLinks
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The geometric part of `RankOneDisk`, split into the construction of the gauged disk and the
finite equations that hold on every gauged strength disk.

* At rank one, `exists_gauged_disk` applied to an angular filling with its core data gives one
  pair of units and one actual strength and area chart (`RankOne.Covers`), in the diagonal
  gauge and in one of the two kernel orientations.
* `hasRows_of_isStrengthDisk`: every strength disk in this gauge carries the rows of
  `RankOneDisk`. The axial slope relation `central`, the periodicity and the regularity of the
  axial data including the free coefficients (RankDiskAxis) are proved, and the tilt law is
  reduced to the degree-one curl row (RankDiskTilt). That row (`row_one`) is proved from the
  physical tilt equation `RankDisk.tilt_center` (RankDiskFrameCurl), built on the first-order
  frame of the chart at the axis (RankDiskFrameAxis, RankDiskFrame). In
  RankDiskReconstructLinks, `RankDisk.actualShape_linear` identifies the constant and linear
  terms of the displacement. The cumulative reconstruction through degree four
  (`reconstructed`) is reduced by an induction on the degree (RankDiskReconstructInduction,
  RankDiskReconstructStep) to six physical links on the actual jets (RankDiskReconstructLinks:
  `jet_normalized`, `jet_force`, `jet_tangent`, `jet_norm`, `jet_area`, `jet_curl`). These are
  proved from the physical equations using the frame identity `RankDisk.jet_velocity`
  (RankDiskReconstructVelocity). The rows `2 ≤ m ≤ 4` follow from the same links by
  `RankDisk.rows_of_links`. -/

@[expose] public section

namespace QS.RankDisk

open QS.RankOne
open scoped ContDiff

/-- The normalized rank-one disk (statements/RankOneDisk.md, "Physical conclusion" and the
two gauges of "Coefficients and the two orientations"). In the signed-label product use
strength and the signed area form, center on the graph in V or shear in L, and choose the
length unit. The final longitude shift gauges the mean while retaining the actual transported
potential and its relative estimates. -/
theorem exists_gauged_disk :
    ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
      IsAngularFilling U Γ B p s I →
        ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) (F₀ A₀ Ψ₀ ε : ℝ),
          HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀ →
          HasPrimitiveSignature Γ K Ψ 1 ε →
            ∃ (c : DiskScale) (d : RankOne.Disk),
              RankOne.Covers U Γ B p Φ K Ψ F₀ A₀ Ψ₀ ε c d ∧
              BoozerDisk.jet d.H 1 1 = 0 ∧ (d.data.c.InV ∨ d.data.c.InL) := by
  intro U Γ B p s I hF Φ K Ψ A a F₀ A₀ Ψ₀ ε hC hs
  exact Gauge.construct ⟨U,Γ,B,p,s,I,Φ,K,Ψ,A,a,F₀,A₀,Ψ₀,ε,hF,hC,hs⟩

variable {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : RankOne.Disk}

theorem zero_mem_base (hd : IsStrengthDisk V B p d) : (0 : ℝ × ℝ) ∈ d.base := by
  show (0 : ℝ × ℝ).1 ^ 2 + (0 : ℝ × ℝ).2 ^ 2 < d.radius ^ 2
  simpa using pow_pos hd.radius_pos 2

/-- At the center the normalized pairing gives `q = 1`. -/
theorem speed_zero (hd : IsStrengthDisk V B p d) : d.q 0 = 1 := by
  have h := hd.normalized 0 (zero_mem_base hd)
  rw [hd.H_zero, hd.pairing_unit, map_zero, mul_zero, sub_zero, one_mul] at h
  exact h

/-- The axial slope of the pairing profile, `a'(0) = -2I - P`. -/
theorem central (hd : IsStrengthDisk V B p d) :
    BoozerDisk.slope d.a 0 = -2 * d.data.c.I - d.data.c.P := by
  have h := hd.force 0 (zero_mem_base hd)
  rw [hd.H_zero, speed_zero hd, map_zero, add_zero] at h
  show BoozerDisk.slope d.a 0 = -2 * d.Λ 0 - BoozerDisk.slope d.p 0
  have h1 : ((1 : ℝ) + (0 : ℝ × ℝ).1) ^ 2 = 1 := by simp
  rw [h1, div_one, one_mul] at h
  linarith

/-- The actual binormal coefficients `f m l = ∂ₓᵐ binormal(l, x, 0) / m!` are smooth in `l`
(`RankDisk.free_contDiff`, via `contDiff_iteratedDeriv_param`). -/
theorem free_smooth (hd : IsStrengthDisk V B p d) :
    ∀ m : ℕ, 2 ≤ m → m ≤ 4 → ContDiff ℝ ∞ (d.data.f m) :=
  fun m _ _ => free_contDiff hd m

/-- Smoothness of the Frenet data, the tilt and the free coefficients of an actual disk. -/
theorem regular (hd : IsStrengthDisk V B p d) : d.data.RegularOn Set.univ where
  isOpen := isOpen_univ
  positive := fun l _ => hd.curvature_pos l
  curvature := (curvature_contDiff hd.smooth_axis hd.curvature_pos).contDiffOn
  torsion := (torsion_contDiff hd.smooth_axis hd.curvature_pos).contDiffOn
  tilt := (tilt_contDiff hd).contDiffOn
  free := fun _ m h2 h4 => (free_smooth hd m h2 h4).contDiffOn

/-- One turn of the axis is a common period of the Frenet data, the tilt and the free
coefficients. -/
theorem periodic (hd : IsStrengthDisk V B p d) : d.data.HasPeriod d.period where
  positive := by
    have := hd.g_pos
    unfold Disk.period
    positivity
  curvature := curvature_periodic (axis_periodic hd)
  torsion := torsion_periodic (axis_periodic hd)
  tilt := tilt_periodic hd
  free := fun _ m _ _ => free_periodic hd m

/-- The actual binormal coefficients are smooth and periodic. -/
theorem free (hd : IsStrengthDisk V B p d) : ∀ m : ℕ, 2 ≤ m → m ≤ 4 →
    ContDiff ℝ ∞ (d.data.f m) ∧ Function.Periodic (d.data.f m) d.period :=
  fun m h2 h4 => ⟨free_smooth hd m h2 h4, free_periodic hd m⟩

/-- The curl row at degree one vanishes on an actual disk in the diagonal gauge: the `m = 1` case
of the rows of `reconstruction`, for either kernel orientation (no branch hypothesis). By
`row_one_eq`, `row 1 0 = K (h + b s² + s' + τ/K) - I - (-(b/K) - τ + I)`, and this vanishes by
the physical tilt equation `tilt_center` (`QS/Lib/RankDiskFrameCurl.lean`): the first-order
frame `X_x = N/k + s k L`, `X_y = k L` at the axis (QS/Lib/RankDiskFrameAxis.lean) and the
curl of the covariant pairing at the center. -/
theorem row_one (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0) :
    ∀ l : ℝ, d.data.row 1 0 l = 0 := by
  intro l
  have hk := (hd.curvature_pos l).ne'
  have ht := tilt_center hd hdiag l
  have hh : 2 * BoozerDisk.jet d.H 2 0 = fderiv ℝ (fderiv ℝ d.H) 0 (1, 0) (1, 0) := by
    rw [Frame.jet_two_zero (base_isOpen d) hd.H_smooth (zero_mem_base hd)]
    ring
  have hb : 2 * BoozerDisk.jet d.H 0 2 = fderiv ℝ (fderiv ℝ d.H) 0 (0, 1) (0, 1) := by
    rw [Frame.jet_zero_two (base_isOpen d) hd.H_smooth (zero_mem_base hd)]
    ring
  have hKK : Frenet.curvature d.axis l ^ 2 * (Frenet.curvature d.axis l ^ 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero 2 hk)
  rw [row_one_eq, cfg_E₂U₁_10, cfg_E₁U₁_01]
  simp only [Data.K, Disk.data, Disk.profile, hh, hb]
  linear_combination (-1 : ℝ) * ht + 2 * Frenet.torsion d.axis l * hKK

/-- The tilt law (statements/RankOneDisk.md, the displayed `Ds`): `row 1 0 = K (s' - Ds)` for every
`b` (`RankDisk.row_one_eq`), so it is the vanishing of the curl row at degree one. -/
theorem riccati (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0) :
    d.data.RiccatiOn Set.univ :=
  riccatiOn_of_row_one (fun l _ => pow_ne_zero 2 (hd.curvature_pos l).ne')
    (fun l _ => row_one hd hdiag l)

/-- The cumulative reconstruction: the Taylor coefficients of `q ∘ unshear`, `Λ ∘ unshear` and of
the three Frenet components of the actual displacement are those of the recurrence
(`RankDisk.reconstructed_of_links`). The induction on the degree is proved
(`longitudinal_close`, `shape_close`): at each degree the actual coefficients solve the
tangent, normal and binormal pivots of `triangular`, and the actual binormal coefficient `f m`
is the one added at degree `m` (kept in L, selected by the curl column `i = 1` on the trial
shape otherwise). It rests on the six jet identities in `RankDiskReconstructLinks`. The branch
hypothesis is not used. -/
theorem reconstructed (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0)
    (_hbranch : d.data.c.InV ∨ d.data.c.InL) : d.Reconstructed :=
  reconstructed_of_links hd hdiag

/-- At fixed longitude the physical residual is `E₁ dx + E₂ dz = (ρ/F) dH̃` in moving
coordinates. The power-one bounds and criticality give flatness of `ρ` at the center.
Thus `jet_curl` gives zero curl in degrees `m - 1` for `2 ≤ m ≤ 4` on the actual jets.
`rows_of_links` transfers this to `shape m` after the free addition by `curl_step`,
since the degree-`m + 1` tangent term contributes only a gradient. This works in both
orientations without using the branch hypothesis. -/
theorem rows (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0)
    (_hbranch : d.data.c.InV ∨ d.data.c.InL) :
    ∀ m : ℕ, 2 ≤ m → m ≤ 4 → ∀ i : ℕ, i < m → ∀ l : ℝ, d.data.row m i l = 0 :=
  rows_of_links hd hdiag

/-- The cumulative reconstruction and the vanishing rows. The selection in `V` follows from
`Reconstructed.binormal` (`RankDisk.coeff_shape_four_L`), and the time law in `L` from the row
`i = 0` and the free change (`RankDisk.row_zero_of_b`). -/
theorem reconstruction (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0)
    (hbranch : d.data.c.InV ∨ d.data.c.InL) :
    d.Reconstructed ∧
    (d.data.c.InV → ∀ m : ℕ, 2 ≤ m → m ≤ 4 →
      d.data.f m = d.data.selectFree m (d.data.before m)) ∧
    (d.data.c.InL → ∀ m : ℕ, 2 ≤ m → m ≤ 4 → ∀ l : ℝ,
      deriv (d.data.f m) l = -d.data.initial m 0 l / ((m : ℝ) * d.data.K l)) ∧
    (∀ m : ℕ, 2 ≤ m → m ≤ 4 → ∀ i : ℕ, i < m → ∀ l : ℝ, d.data.row m i l = 0) := by
  have hrec := reconstructed hd hdiag hbranch
  have hrows := rows hd hdiag hbranch
  refine ⟨hrec, fun _ m h2 h4 => ?_, fun hL m h2 h4 l => ?_, hrows⟩
  · funext l
    have h := hrec.binormal m 0 (by omega) l
    rw [coeff_shape_four_L d.data h2 h4] at h
    exact h.symm
  · have hr := hrows m h2 h4 0 (by omega) l
    rw [row_zero_of_b d.data hL.2.1 h2 l] at hr
    have hK : d.data.K l ≠ 0 := pow_ne_zero 2 (hd.curvature_pos l).ne'
    have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [eq_div_iff (mul_ne_zero hm hK)]
    linear_combination hr

theorem hasRows_of_isStrengthDisk (hd : IsStrengthDisk V B p d)
    (hdiag : BoozerDisk.jet d.H 1 1 = 0) (hbranch : d.data.c.InV ∨ d.data.c.InL) :
    d.HasRows := by
  obtain ⟨hrec, htr, hbin, hrows⟩ := reconstruction hd hdiag hbranch
  exact
    { diagonal := hdiag
      branch := hbranch
      central := central hd
      regular := regular hd
      periodic := periodic hd
      free := free hd
      riccati := riccati hd hdiag
      reconstructed := hrec
      transverse := htr
      binormal := hbin
      rows := hrows }

end QS.RankDisk
