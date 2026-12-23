module

public import QS.Defs.CoreAction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import QS.Proofs.SingularDefectLift
import QS.Proofs.SingularDefectCircle
import QS.Proofs.SingularDefectProjection
import QS.Proofs.SingularDefectTransfer
import QS.Proofs.CoreActionSlice
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Data.Nat.Choose.Sum

/-! The jet induction for the class `TransportData` of `SingularDefectLift`: every derivative of a
member is bounded by every power of `|V(z)|` near the axis, uniformly in the longitude.

Outer induction on the power `n`; inner induction on the order `k`, through `h ↦ Dh`. The base
of the inner induction is the circle estimate of `SingularDefectCircle` applied at fixed `z` to
`k' + 𝒜(z) k = ρ - Dh·(0, V z)`, with `(2π)^N ‖𝒜(z)^N‖ ≤ 1/2` near `z = 0` since `𝒜(0)` is
nilpotent. -/

@[expose] public section

namespace QS.SingularDefect

open Set Filter Topology
open scoped ContDiff

variable (V : ℝ × ℝ → ℝ × ℝ)

/-- Flatness of order `m` at level `n`: the `m`-th derivative is `O(|V(z)|^n)` near the axis,
uniformly in the longitude. -/
def FlatAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (n m : ℕ)
    (f : ℝ × ℝ × ℝ → F) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ v : ℝ, ∀ z : ℝ × ℝ, ‖z‖ < r →
    ‖iteratedFDeriv ℝ m f (v, z)‖ ≤ C * ‖V z‖ ^ n

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem flat_fderiv_iff {n m : ℕ} {f : ℝ × ℝ × ℝ → F} :
    FlatAt V n m (fderiv ℝ f) ↔ FlatAt V n (m + 1) f := by
  simp only [FlatAt, norm_iteratedFDeriv_fderiv]

theorem flat_level_zero {f : ℝ × ℝ × ℝ → F} (hs : ContDiffOn ℝ ∞ f solidCover)
    (hf : ∀ v : ℝ, ∀ z ∈ orbitDisk, f (v + 2 * Real.pi, z) = f (v, z)) (m : ℕ) :
    FlatAt V 0 m f := by
  obtain ⟨C, hC⟩ := periodic_jet_bound hs hf m
  exact ⟨1 / 2, by norm_num, C, fun v z hz => by simpa using hC v z hz.le⟩

theorem small_speed (hV : ContDiffOn ℝ ∞ V orbitDisk) (hV0 : V (0, 0) = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℝ × ℝ, ‖z‖ < r → ‖V z‖ ≤ 1 := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ orbitDisk := by show (0 : ℝ) ^ 2 + 0 ^ 2 < 1; norm_num
  have hc : ContinuousAt V ((0 : ℝ), (0 : ℝ)) :=
    hV.continuousOn.continuousAt (isOpen_orbitDisk.mem_nhds h0)
  obtain ⟨δ, hδ, hδV⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  refine ⟨δ, hδ, fun z hz => ?_⟩
  have hz' : dist z ((0 : ℝ), (0 : ℝ)) < δ := by
    rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, dist_zero_right]; exact hz
  have := hδV hz'
  rw [hV0, dist_zero_right] at this
  exact this.le

theorem flat_level_down (hV : ContDiffOn ℝ ∞ V orbitDisk) (hV0 : V (0, 0) = 0) {n m : ℕ}
    {f : ℝ × ℝ × ℝ → F} (hf : FlatAt V (n + 1) m f) : FlatAt V n m f := by
  obtain ⟨r, hr, C, hC⟩ := hf
  obtain ⟨r₀, hr₀, hV1⟩ := small_speed V hV hV0
  refine ⟨min r r₀, lt_min hr hr₀, |C|, fun v z hz => ?_⟩
  have h1 := hC v z (hz.trans_le (min_le_left _ _))
  have h2 := hV1 z (hz.trans_le (min_le_right _ _))
  have hp : 0 ≤ ‖V z‖ ^ n := pow_nonneg (norm_nonneg _) _
  calc _ ≤ C * ‖V z‖ ^ (n + 1) := h1
    _ ≤ |C| * ‖V z‖ ^ (n + 1) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ = |C| * (‖V z‖ ^ n * ‖V z‖) := by rw [pow_succ]
    _ ≤ |C| * (‖V z‖ ^ n * 1) := by gcongr
    _ = |C| * ‖V z‖ ^ n := by ring

/-- Finitely many orders at once, with a common radius and constant. -/
theorem flat_upto_uniform {n : ℕ} {f : ℝ × ℝ × ℝ → F} :
    ∀ k : ℕ, (∀ j ≤ k, FlatAt V n j f) → ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ j ≤ k, ∀ v : ℝ, ∀ z : ℝ × ℝ, ‖z‖ < r → ‖iteratedFDeriv ℝ j f (v, z)‖ ≤ C * ‖V z‖ ^ n := by
  intro k
  induction k with
  | zero =>
    intro h
    obtain ⟨r, hr, C, hC⟩ := h 0 le_rfl
    refine ⟨r, hr, |C|, abs_nonneg _, fun j hj v z hz => ?_⟩
    obtain rfl : j = 0 := by omega
    exact (hC v z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  | succ k ih =>
    intro h
    obtain ⟨r₁, hr₁, C₁, hC₁0, hC₁⟩ := ih fun j hj => h j (by omega)
    obtain ⟨r₂, hr₂, C₂, hC₂⟩ := h (k + 1) le_rfl
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, max C₁ |C₂|, le_max_of_le_left hC₁0,
      fun j hj v z hz => ?_⟩
    have hp : 0 ≤ ‖V z‖ ^ n := by positivity
    rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
    · exact (hC₁ j (by omega) v z (hz.trans_le (min_le_left _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
    · obtain rfl : j = k + 1 := by omega
      exact (hC₂ v z (hz.trans_le (min_le_right _ _))).trans
        (mul_le_mul_of_nonneg_right ((le_abs_self C₂).trans (le_max_right _ _)) hp)

/-- Bounds for finitely many derivatives of a periodic smooth function. -/
theorem periodic_jet_bound_upto {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ × ℝ × ℝ → G} (hs : ContDiffOn ℝ ∞ f solidCover)
    (hf : ∀ v : ℝ, ∀ z ∈ orbitDisk, f (v + 2 * Real.pi, z) = f (v, z)) :
    ∀ k : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ i ≤ k, ∀ v : ℝ, ∀ z : ℝ × ℝ, ‖z‖ ≤ 1 / 2 →
      ‖iteratedFDeriv ℝ i f (v, z)‖ ≤ K := by
  intro k
  induction k with
  | zero =>
    obtain ⟨C, hC⟩ := periodic_jet_bound hs hf 0
    refine ⟨|C|, abs_nonneg _, fun i hi v z hz => ?_⟩
    obtain rfl : i = 0 := by omega
    exact (hC v z hz).trans (le_abs_self C)
  | succ k ih =>
    obtain ⟨K, hK0, hK⟩ := ih
    obtain ⟨C, hC⟩ := periodic_jet_bound hs hf (k + 1)
    refine ⟨max K |C|, le_max_of_le_left hK0, fun i hi v z hz => ?_⟩
    rcases Nat.lt_or_ge i (k + 1) with hik | hik
    · exact (hK i (by omega) v z hz).trans (le_max_left _ _)
    · obtain rfl : i = k + 1 := by omega
      exact (hC v z hz).trans ((le_abs_self C).trans (le_max_right _ _))

variable [CompleteSpace F]

/-- The lifted source is flat to order `k` when `ρ` is flat to order `k + 1` and `h` to
order `k`. -/
theorem flat_source {h ρ : ℝ × ℝ × ℝ → F} {A : ℝ × ℝ → F →L[ℝ] F}
    (hd : TransportData V h A ρ) {n k : ℕ}
    (hρ : ∀ j ≤ k + 1, FlatAt V n j ρ) (hh : ∀ j ≤ k, FlatAt V n j h) :
    ∀ j ≤ k, FlatAt V n j (liftSource A h ρ) := by
  obtain ⟨r₁, hr₁, C₁, -, hC₁⟩ := flat_upto_uniform V (k + 1) hρ
  obtain ⟨r₂, hr₂, C₂, hC₂0, hC₂⟩ := flat_upto_uniform V k hh
  have hM := sndFlip_contDiffOn hd.coeff
  obtain ⟨K, hK0, hK⟩ := periodic_jet_bound_upto hM (fun _ _ _ => rfl) k
  have hU := CoreAction.isOpen_solidCover
  intro j hj
  refine ⟨min (min r₁ r₂) (1 / 2), lt_min (lt_min hr₁ hr₂) (by norm_num),
    C₁ + 2 ^ j * K * C₂, fun v z hz => ?_⟩
  have hz1 : ‖z‖ < r₁ := hz.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hz2 : ‖z‖ < r₂ := hz.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hz3 : ‖z‖ ≤ 1 / 2 := (hz.trans_le (min_le_right _ _)).le
  have hu : ((v, z) : ℝ × ℝ × ℝ) ∈ solidCover := mem_orbitDisk_of_norm_le hz3
  have hρs : ContDiffOn ℝ ∞ (fderiv ℝ ρ) solidCover := hd.source.fderiv_of_isOpen hU (by simp)
  have hMh : ContDiffOn ℝ ∞ (fun u => sndFlip (fderiv ℝ A u.2) (h u)) solidCover :=
    hM.clm_apply hd.smooth
  have hsub : iteratedFDeriv ℝ j (liftSource A h ρ) (v, z) =
      iteratedFDeriv ℝ j (fderiv ℝ ρ) (v, z) -
        iteratedFDeriv ℝ j (fun u => sndFlip (fderiv ℝ A u.2) (h u)) (v, z) := by
    rw [show liftSource A h ρ = fderiv ℝ ρ - fun u => sndFlip (fderiv ℝ A u.2) (h u) from rfl]
    exact iteratedFDeriv_sub_apply ((hρs.contDiffAt (hU.mem_nhds hu)).of_le (by simp))
      ((hMh.contDiffAt (hU.mem_nhds hu)).of_le (by simp))
  have hB := norm_iteratedFDerivWithin_clm_apply hM hd.smooth hU.uniqueDiffOn hu (n := j)
    (by simp)
  rw [iteratedFDerivWithin_of_isOpen j hU hu] at hB
  have hterm : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
      ‖iteratedFDerivWithin ℝ i (fun u : ℝ × ℝ × ℝ => sndFlip (fderiv ℝ A u.2)) solidCover
        (v, z)‖ * ‖iteratedFDerivWithin ℝ (j - i) h solidCover (v, z)‖ ≤
      (j.choose i : ℝ) * (K * (C₂ * ‖V z‖ ^ n)) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [iteratedFDerivWithin_of_isOpen i hU hu, iteratedFDerivWithin_of_isOpen (j - i) hU hu,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hK i (by omega) v z hz3)
      (hC₂ (j - i) (by omega) v z hz2) (norm_nonneg _) hK0) (Nat.cast_nonneg _)
  have hB' : ‖iteratedFDeriv ℝ j (fun u => sndFlip (fderiv ℝ A u.2) (h u)) (v, z)‖ ≤
      2 ^ j * K * C₂ * ‖V z‖ ^ n := by
    refine hB.trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    push_cast
    ring
  have hA' : ‖iteratedFDeriv ℝ j (fderiv ℝ ρ) (v, z)‖ ≤ C₁ * ‖V z‖ ^ n := by
    rw [norm_iteratedFDeriv_fderiv]
    exact hC₁ (j + 1) (by omega) v z hz1
  rw [hsub]
  calc _ ≤ ‖iteratedFDeriv ℝ j (fderiv ℝ ρ) (v, z)‖ +
        ‖iteratedFDeriv ℝ j (fun u => sndFlip (fderiv ℝ A u.2) (h u)) (v, z)‖ := norm_sub_le _ _
    _ ≤ C₁ * ‖V z‖ ^ n + 2 ^ j * K * C₂ * ‖V z‖ ^ n := add_le_add hA' hB'
    _ = (C₁ + 2 ^ j * K * C₂) * ‖V z‖ ^ n := by ring

/-- **The base step**: order `0` at level `n + 1` from order `1` at level `n`, through the circle
estimate at fixed `z`. -/
theorem base_flat {h ρ : ℝ × ℝ × ℝ → F} {A : ℝ × ℝ → F →L[ℝ] F}
    (hd : TransportData V h A ρ) {n : ℕ} (h1 : FlatAt V n 1 h) (h0 : FlatAt V (n + 1) 0 ρ) :
    FlatAt V (n + 1) 0 h := by
  obtain ⟨r₁, hr₁, C₁, hC₁⟩ := h1
  obtain ⟨r₂, hr₂, C₂, hC₂⟩ := h0
  obtain ⟨N, hN⟩ := hd.nil
  have hU := CoreAction.isOpen_solidCover
  have h0D : ((0 : ℝ), (0 : ℝ)) ∈ orbitDisk := by show (0 : ℝ) ^ 2 + 0 ^ 2 < 1; norm_num
  have hAc : ContinuousAt A ((0 : ℝ), (0 : ℝ)) :=
    hd.coeff.continuousOn.continuousAt (isOpen_orbitDisk.mem_nhds h0D)
  have hπ : 0 < 2 * Real.pi := by positivity
  set ε : ℝ := 1 / (2 * (2 * Real.pi) ^ N) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁A⟩ := Metric.continuousAt_iff.1 (hAc.pow N) ε hε0
  obtain ⟨δ₂, hδ₂, hδ₂A⟩ := Metric.continuousAt_iff.1 hAc 1 one_pos
  set a : ℝ := ‖A (0, 0)‖ + 1 with ha_def
  set c : ℝ := |C₁| + |C₂| with hc_def
  refine ⟨min (min r₁ r₂) (min (min δ₁ δ₂) (1 / 2)), lt_min (lt_min hr₁ hr₂)
    (lt_min (lt_min hδ₁ hδ₂) (by norm_num)),
    2 * ∑ i ∈ Finset.range N, (2 * Real.pi) ^ (i + 1) * a ^ i * c, fun v z hz => ?_⟩
  have hz1 : ‖z‖ < r₁ := hz.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hz2 : ‖z‖ < r₂ := hz.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hzδ₁ : ‖z‖ < δ₁ :=
    hz.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hzδ₂ : ‖z‖ < δ₂ :=
    hz.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hz3 : ‖z‖ ≤ 1 / 2 := (hz.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hdist : ∀ δ : ℝ, ‖z‖ < δ → dist z ((0 : ℝ), (0 : ℝ)) < δ := fun δ h => by
    rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, dist_zero_right]; exact h
  have hzD : z ∈ orbitDisk := mem_orbitDisk_of_norm_le hz3
  -- the coefficient near the axis
  have hAN : (2 * Real.pi) ^ N * ‖A z ^ N‖ ≤ 1 / 2 := by
    have h1 := hδ₁A (hdist δ₁ hzδ₁)
    simp only [Pi.pow_apply] at h1
    rw [hN, dist_zero_right] at h1
    have hp : 0 < (2 * Real.pi) ^ N := by positivity
    calc (2 * Real.pi) ^ N * ‖A z ^ N‖ ≤ (2 * Real.pi) ^ N * ε :=
          mul_le_mul_of_nonneg_left h1.le hp.le
      _ = 1 / 2 := by rw [hε]; field_simp
  have ha : ‖A z‖ ≤ a := by
    have h2 := hδ₂A (hdist δ₂ hzδ₂)
    rw [dist_eq_norm] at h2
    have := norm_le_norm_add_norm_sub' (A z) (A (0, 0))
    rw [ha_def]; linarith
  -- the equation at fixed `z`
  have hhd : ∀ t : ℝ, HasFDerivAt h (fderiv ℝ h (t, z)) (t, z) := fun t =>
    ((hd.smooth.contDiffAt (hU.mem_nhds (show ((t, z) : ℝ × ℝ × ℝ) ∈ solidCover from hzD))).differentiableAt
      (by simp)).hasFDerivAt
  have hk : ∀ t : ℝ, HasDerivAt (fun t => h (t, z)) (fderiv ℝ h (t, z) ((1 : ℝ), (0 : ℝ × ℝ))) t := by
    intro t
    have hin : HasDerivAt (fun t : ℝ => ((t, z) : ℝ × ℝ × ℝ)) ((1 : ℝ), (0 : ℝ × ℝ)) t := by
      simpa using (hasFDerivAt_prodMk_left (𝕜 := ℝ) t z).hasDerivAt
    exact (hhd t).comp_hasDerivAt t hin
  have heq : ∀ t : ℝ, fderiv ℝ h (t, z) ((1 : ℝ), (0 : ℝ × ℝ)) + A z (h (t, z)) =
      ρ (t, z) - fderiv ℝ h (t, z) ((0 : ℝ), V z) := by
    intro t
    have he := hd.eq (t, z) hzD
    have hsplit : ((1 : ℝ), V z) = ((1 : ℝ), (0 : ℝ × ℝ)) + ((0 : ℝ), V z) := by
      ext <;> simp
    simp only at he
    rw [hsplit, map_add] at he
    rw [← he]
    abel
  have hS : ∀ t : ℝ, ‖ρ (t, z) - fderiv ℝ h (t, z) ((0 : ℝ), V z)‖ ≤ c * ‖V z‖ ^ (n + 1) := by
    intro t
    have hρt : ‖ρ (t, z)‖ ≤ |C₂| * ‖V z‖ ^ (n + 1) := by
      have := hC₂ t z hz2
      rw [norm_iteratedFDeriv_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have hDt : ‖fderiv ℝ h (t, z)‖ ≤ |C₁| * ‖V z‖ ^ n := by
      have := hC₁ t z hz1
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have hvec : ‖((0 : ℝ), V z)‖ ≤ ‖V z‖ := norm_prod_le_iff.2 ⟨by simp, le_rfl⟩
    have h2 : ‖fderiv ℝ h (t, z) ((0 : ℝ), V z)‖ ≤ |C₁| * ‖V z‖ ^ (n + 1) := by
      calc _ ≤ ‖fderiv ℝ h (t, z)‖ * ‖((0 : ℝ), V z)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (|C₁| * ‖V z‖ ^ n) * ‖V z‖ :=
          mul_le_mul hDt hvec (norm_nonneg _) (by positivity)
        _ = |C₁| * ‖V z‖ ^ (n + 1) := by ring
    calc _ ≤ ‖ρ (t, z)‖ + ‖fderiv ℝ h (t, z) ((0 : ℝ), V z)‖ := norm_sub_le _ _
      _ ≤ |C₂| * ‖V z‖ ^ (n + 1) + |C₁| * ‖V z‖ ^ (n + 1) := add_le_add hρt h2
      _ = c * ‖V z‖ ^ (n + 1) := by rw [hc_def]; ring
  have hbound := nilpotent_circle_bound hk heq (fun t => hd.per t z hzD) (hd.mean z hzD) hS ha
    hAN v
  rw [norm_iteratedFDeriv_zero]
  refine hbound.trans (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] in
/-- **Inner induction**, on the order, at level `n + 1`, for members flat at level `n`. -/
theorem inner_flat (hV : ContDiffOn ℝ ∞ V orbitDisk)
    (hnil : ∀ w : ℝ × ℝ, fderiv ℝ V (0, 0) (fderiv ℝ V (0, 0) w) = 0) (n : ℕ) :
    ∀ k : ℕ, ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {h ρ : ℝ × ℝ × ℝ → F} {A : ℝ × ℝ → F →L[ℝ] F}, TransportData V h A ρ →
      (∀ m, FlatAt V n m h) → (∀ j ≤ k, FlatAt V (n + 1) j ρ) →
      ∀ j ≤ k, FlatAt V (n + 1) j h := by
  intro k
  induction k with
  | zero =>
    intro F _ _ _ h ρ A hd hn hρ j hj
    obtain rfl : j = 0 := by omega
    exact base_flat V hd (hn 1) (hρ 0 le_rfl)
  | succ k ih =>
    intro F _ _ _ h ρ A hd hn hρ j hj
    have hlow : ∀ j ≤ k, FlatAt V (n + 1) j h := ih hd hn fun j hj => hρ j (by omega)
    rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
    · exact hlow j (by omega)
    · obtain rfl : j = k + 1 := by omega
      have hd' := hd.deriv V hV hnil
      have hn' : ∀ m, FlatAt V n m (fderiv ℝ h) := fun m => (flat_fderiv_iff V).2 (hn (m + 1))
      have hρ' : ∀ j ≤ k, FlatAt V (n + 1) j (liftSource A h ρ) := flat_source V hd hρ hlow
      exact (flat_fderiv_iff V).1 (ih hd' hn' hρ' k le_rfl)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] in
/-- **Outer induction**, on the level. -/
theorem outer_flat (hV : ContDiffOn ℝ ∞ V orbitDisk) (hV0 : V (0, 0) = 0)
    (hnil : ∀ w : ℝ × ℝ, fderiv ℝ V (0, 0) (fderiv ℝ V (0, 0) w) = 0) :
    ∀ n : ℕ, ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {h ρ : ℝ × ℝ × ℝ → F} {A : ℝ × ℝ → F →L[ℝ] F}, TransportData V h A ρ →
      (∀ m, FlatAt V n m ρ) → ∀ m, FlatAt V n m h := by
  intro n
  induction n with
  | zero =>
    intro F _ _ _ h ρ A hd _ m
    exact flat_level_zero V hd.smooth hd.per m
  | succ n ih =>
    intro F _ _ _ h ρ A hd hρ m
    have hn : ∀ m, FlatAt V n m h := ih hd fun m => flat_level_down V hV hV0 (hρ m)
    exact inner_flat V hV hnil n m hd hn (fun j _ => hρ j) m le_rfl

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] in
/-- **Jet flatness for the transport equation on a solid cylinder**. -/
theorem jet_flat_core {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g solidCover) (hV : ContDiffOn ℝ ∞ V orbitDisk)
    (hV0 : V (0, 0) = 0) (hnil : ∀ w : ℝ × ℝ, fderiv ℝ V (0, 0) (fderiv ℝ V (0, 0) w) = 0)
    (hper : ∀ v : ℝ, ∀ z ∈ orbitDisk, g (v + 2 * Real.pi, z) = g (v, z))
    (hmean : ∀ z ∈ orbitDisk, ∫ v in (0 : ℝ)..2 * Real.pi, g (v, z) = 0)
    (htr : ∀ u ∈ solidCover, fderiv ℝ g u ((1 : ℝ), V u.2) = 0) :
    ∀ m n : ℕ, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ v : ℝ, ∀ z : ℝ × ℝ, ‖z‖ < r →
      ‖iteratedFDeriv ℝ m g (v, z)‖ ≤ C * ‖V z‖ ^ n := by
  intro m n
  have hd := transportData_initial V hg hper hmean htr
  have hzero : ∀ j, FlatAt V n j (fun _ : ℝ × ℝ × ℝ => (0 : ℝ)) := by
    intro j
    refine ⟨1, one_pos, 0, fun v z _ => ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne (by omega)]
      simp
  exact outer_flat V hV hV0 hnil n hd hzero m

end QS.SingularDefect
