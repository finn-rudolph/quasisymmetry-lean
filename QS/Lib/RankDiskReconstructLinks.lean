module

public import QS.Statements.RankOneDisk
public import QS.Lib.RankDiskReconstructInduction
public import QS.Lib.RankDiskReconstructJet
public import QS.Lib.RankDiskReconstructPairing
import QS.Lib.RankDiskFrameLinear
import QS.Lib.RankDiskSources
import QS.Lib.RankDiskJet

/-! The physical links of the reconstruction of `RankOneDisk` and the assembly of
`RankDisk.reconstructed`.

The actual objects are the jet polynomials of the speed `q ∘ unshear` (through degree four), of
`Λ ∘ unshear` (through degree three) and of the three Frenet components `(n, v, w)` of the actual
displacement (through degree five) (`actualSpeed`, `actualLambda`, `actualShape`,
`RankDiskReconstructVelocity`). The physical equations of a strength disk give, on these jets,

* `jet_normalized`, `jet_force`: the two source equations (`normalized`, `force`) through
  degrees four and three (`RankDiskReconstructSource`, `RankDiskReconstructForce`, with the
  composition rule `jet_comp` of `RankDiskReconstructComp`);
* `jet_norm`: `|B/F|² = 1/F` (`strength`; `RankDiskReconstructVelocity`);
* `jet_area`: `det(Xₓ, X_z, B/F) = q/F` (`area`, `velocity`; `RankDiskReconstructArea`);
* `jet_tangent`, `jet_curl`: `E₁`, `E₂` vanish through degree four, since
  `E₁ dx + E₂ dz = (ρ/F) dH̃` (`covariant_x`, `covariant_y`; `RankDiskReconstructPairing`).

The frame link `jet_velocity` in `RankDiskReconstructVelocity` identifies the jets of the
components of `B/F` in `(N/k, kL, T)` with `velocity` of the actual shape through degree four.
For `jet_tangent` and `jet_curl` we also use the flatness `jet_multiplier_flat` of the
multiplier `ρ` at the axis (proved from `bounds` in `RankDiskReconstructFlat`). The
reconstruction uses the degree-zero and degree-one data (`actualSpeed_zero`,
`actualLambda_zero`, `actualShape_linear`, from `RankDiskFrameLinear`), the identification of
the free coefficient (`actualShape_free`, by the definition of `data.f`), and the induction
(`RankDiskReconstructInduction`). So `reconstructed_of_links` proves `d.Reconstructed` in both
kernel orientations and without the branch hypothesis; `rows_of_links` proves the rows of
degree `2..4` from the same inputs (`jet_curl` and `curl_step`). -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure QS.RankOne MvPolynomial

noncomputable section

variable {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : RankOne.Disk}

/-! ### The source links and the normal pivot -/

/-- The normalized equation `a(H) q = 1 - Λ E H` on the jets through degree four
(`RankDiskReconstructSource.normalized_of_pairing`), with `jet_pairing` (the one-sided expansion
of `a` through `H`, by `jet_comp`). -/
theorem jet_normalized (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0) :
    HighOrder 5 (actualSpeed d - 1 + aTail d.data * actualSpeed d +
      actualLambda d * euler d.data.potential) :=
  normalized_of_pairing hd hdiag (jet_pairing hd hdiag)

/-- The force equation `(2 + E) Λ = -p'(H)/F - q a'(H)` on the jets through degree three
(`RankDiskReconstructForce.force_of_comp`), with `jet_comp` applied to the slopes `p'` and `a'`,
and the jets of `1/(1+x)²` (`jetPoly_invStrength`). -/
theorem jet_force (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0) :
    HighOrder 4 (2 * actualLambda d + euler (actualLambda d) + Data.invF * pSlope d.data +
      actualSpeed d * aSlope d.data) :=
  force_of_comp hd hdiag

/-- The normal pivot on the actual jets: `|B/F|² - 1/F` vanishes in degrees `2..4`
(`RankDiskReconstructVelocity.norm_of_velocity`, from the frame link `jet_velocity`). -/
theorem jet_norm (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0) :
    ∀ m : ℕ, 2 ≤ m → m ≤ 4 → degreePart (d.data.normResidual (actualShape d)) m = 0 :=
  norm_of_velocity hd (jet_velocity hd hdiag)

/-! ### The proved inputs -/

theorem actualSpeed_zero (hd : IsStrengthDisk V B p d) : HighOrder 1 (actualSpeed d - 1) :=
  highOrder_of_cf fun i j hij => by
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    rw [cf_sub, actualSpeed, cf_jetPoly_of_le _ (by norm_num), cf_one, if_pos ⟨rfl, rfl⟩]
    funext l
    simp only [Pi.sub_apply, Pi.zero_apply, Pi.one_apply]
    rw [jet_speed_zero_zero hd l]
    simp

theorem actualLambda_zero : HighOrder 1 (actualLambda d - scalar d.data.c.I) :=
  highOrder_of_cf fun i j hij => by
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    rw [cf_sub, actualLambda, cf_jetPoly_of_le _ (by norm_num), cf_scalar, if_pos ⟨rfl, rfl⟩]
    funext l
    simp only [Pi.sub_apply, Pi.zero_apply]
    rw [jet_lambda_zero_zero l]
    simp [Disk.data, Disk.profile]

private theorem low_cases' {i j : ℕ} (hij : i + j < 2) :
    (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by
  omega

theorem actualShape_linear (hd : IsStrengthDisk V B p d) :
    Close 2 (d.data.shape 1) (actualShape d) := by
  refine ⟨highOrder_of_cf fun i j hij => ?_, highOrder_of_cf fun i j hij => ?_,
    highOrder_of_cf fun i j hij => ?_⟩
  · show coeff (jetPoly d.normal 5 - u) i j = 0
    rw [cf_sub, cf_jetPoly_of_le _ (by omega), cf_u]
    rcases low_cases' hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> funext l <;>
      simp [jet_normal_zero_zero, jet_normal_one_zero hd, jet_normal_zero_one hd]
  · show coeff (jetPoly d.binormal 5 - v) i j = 0
    rw [cf_sub, cf_jetPoly_of_le _ (by omega), cf_v]
    rcases low_cases' hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> funext l <;>
      simp [jet_binormal_zero_zero, jet_binormal_one_zero hd, jet_binormal_zero_one hd]
  · show coeff (jetPoly d.tangent 5 - 0) i j = 0
    rw [cf_sub, cf_jetPoly_of_le _ (by omega), cf_zero]
    rcases low_cases' hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> funext l <;>
      simp [jet_tangent_zero_zero, jet_tangent_one_zero hd, jet_tangent_zero_one hd]

/-- The pure `xᵐ` binormal coefficient of the actual jets is the actual free coefficient. -/
theorem actualShape_free {m : ℕ} (hm : m ≤ 5) : coeff (actualShape d).L m 0 = d.data.f m := by
  show coeff (jetPoly d.binormal 5) m 0 = _
  rw [cf_jetPoly_of_le _ (by omega)]
  rfl

/-! ### Assembly -/

theorem sourcePivots_of_links (hd : IsStrengthDisk V B p d)
    (hdiag : BoozerDisk.jet d.H 1 1 = 0) :
    SourcePivots d.data (actualSpeed d) (actualLambda d) :=
  ⟨actualSpeed_zero hd, actualLambda_zero, jet_normalized hd hdiag, jet_force hd hdiag⟩

/-- The binormal pivot on the actual jets: `det(∂ₓX, ∂_z X, B/F) - q/F` vanishes in degrees
`1..3` (`RankDiskReconstructArea.area_of_velocity`, from the frame link `jet_velocity` and the
source induction for `q`). -/
theorem jet_area (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0) :
    ∀ m : ℕ, 2 ≤ m → m ≤ 4 →
      degreePart (d.data.areaResidual (actualShape d)) (m - 1) = 0 :=
  area_of_velocity hd (jet_velocity hd hdiag)
    (longitudinal_close d.data (sourcePivots_of_links hd hdiag)).1

/-- `E₁`, `E₂` of the actual shape vanish through degree four
(`RankDiskReconstructPairing.pairing_of_velocity`, from the frame link `jet_velocity`, the
flatness of the multiplier `jet_multiplier_flat` and the source induction for `Λ`). -/
theorem jet_pairing_E (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0) :
    HighOrder 5 (d.data.E₁ (actualShape d)) ∧ HighOrder 5 (d.data.E₂ (actualShape d)) :=
  pairing_of_velocity hd (jet_velocity hd hdiag)
    (longitudinal_close d.data (sourcePivots_of_links hd hdiag)).2

/-- The tangent pivot on the actual jets: `x E₁ + z E₂` vanishes in degrees `2..4`. -/
theorem jet_tangent (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0) :
    ∀ m : ℕ, 2 ≤ m → m ≤ 4 →
      degreePart (u * d.data.E₁ (actualShape d) + v * d.data.E₂ (actualShape d)) m = 0 :=
  tangent_of_pairing (jet_pairing_E hd hdiag).1 (jet_pairing_E hd hdiag).2

/-- The curl of the actual covariant pairing vanishes in degrees `1..3`. Used for the selection in
V (column `i = 1`) and for `rows`. -/
theorem jet_curl (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0) :
    ∀ m : ℕ, 2 ≤ m → m ≤ 4 → d.data.residual (actualShape d) m = 0 :=
  curl_of_pairing (jet_pairing_E hd hdiag).1 (jet_pairing_E hd hdiag).2

theorem shapePivots_of_links (hd : IsStrengthDisk V B p d)
    (hdiag : BoozerDisk.jet d.H 1 1 = 0) :
    ShapePivots d.data (actualShape d) where
  linear := actualShape_linear hd
  tangent := jet_tangent hd hdiag
  norm := jet_norm hd hdiag
  area := jet_area hd hdiag
  free := fun m _ h4 => actualShape_free (by omega)
  curl := fun _ m h2 h4 => by rw [jet_curl hd hdiag m h2 h4, cf_zero]

theorem curvature_sq_ne (hd : IsStrengthDisk V B p d) (l : ℝ) : d.data.K l ≠ 0 :=
  pow_ne_zero 2 (hd.curvature_pos l).ne'

/-- The cumulative shape agrees with the actual displacement: `shape m` through degree `m`. -/
theorem shape_close_actual (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0)
    {m : ℕ} (h1 : 1 ≤ m) (h4 : m ≤ 4) : Close (m + 1) (d.data.shape m) (actualShape d) :=
  shape_close d.data (curvature_sq_ne hd) (shapePivots_of_links hd hdiag) m h1 h4

/-- `reconstructed` from the six physical links: no branch hypothesis is needed. -/
theorem reconstructed_of_links (hd : IsStrengthDisk V B p d)
    (hdiag : BoozerDisk.jet d.H 1 1 = 0) : d.Reconstructed := by
  obtain ⟨hq, hl⟩ := longitudinal_close d.data (sourcePivots_of_links hd hdiag)
  have hs := shape_close_actual hd hdiag (m := 4) (by norm_num) le_rfl
  exact
    { longitudinal := matches_of_highOrder (N := 4) le_rfl hq
      lambda := matches_of_highOrder (N := 3) le_rfl hl
      normal := matches_of_highOrder (N := 5) (by norm_num) hs.N
      binormal := matches_of_highOrder (N := 5) (by norm_num) hs.L
      tangent := matches_of_highOrder (N := 5) (by norm_num) hs.T }

/-- The curl rows of degree `2..4` from the same links: `row m i` is a coefficient of the curl of the
actual jets (`curl_step`), which vanishes by `jet_curl`. -/
theorem rows_of_links (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0) :
    ∀ m : ℕ, 2 ≤ m → m ≤ 4 → ∀ i : ℕ, i < m → ∀ l : ℝ, d.data.row m i l = 0 := by
  intro m h2 h4 i _ l
  have hc := shape_close_actual hd hdiag (m := m) (by omega) h4
  have hlin : Linear (d.data.shape m) := (shaped_shape' d.data (by omega)).linear
  have h := curl_step d.data (by omega) hlin hc
  rw [jet_curl hd hdiag m h2 h4] at h
  simp only [Data.row]
  rw [← h, cf_zero]
  rfl

end

end QS.RankDisk
