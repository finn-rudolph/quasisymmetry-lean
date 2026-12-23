module

public import QS.Defs.CoreAction
import QS.Proofs.SingularDefectProjection
import QS.Proofs.CoreActionSlice
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Nat.Choose.Sum

/-! Derivatives of a function on `U` at the points of an orbit product
are bounded by the derivatives of its pullback, uniformly in the longitude and on a half disk.

Induction on the order, over all target spaces: `Dh ∘ X = D(h ∘ X) · (DX)⁻¹` on the solid cover,
the bilinear Leibniz bound for the composition, and bounds for the derivatives of `(DX)⁻¹` on the
compact block `[0, 2π] × closed half disk`; then periodicity in the longitude. -/

public section

namespace QS.SingularDefect

open Set Filter Topology
open scoped ContDiff

theorem mem_orbitDisk_of_norm_le {z : ℝ × ℝ} (hz : ‖z‖ ≤ 1 / 2) : z ∈ orbitDisk := by
  have h1 : |z.1| ≤ 1 / 2 := le_trans (by simpa using norm_fst_le z) hz
  have h2 : |z.2| ≤ 1 / 2 := le_trans (by simpa using norm_snd_le z) hz
  show z.1 ^ 2 + z.2 ^ 2 < 1
  have e1 : z.1 ^ 2 = |z.1| ^ 2 := (sq_abs _).symm
  have e2 : z.2 ^ 2 = |z.2| ^ 2 := (sq_abs _).symm
  rw [e1, e2]
  nlinarith [abs_nonneg z.1, abs_nonneg z.2]

/-- One period of longitude over the closed half disk. -/
noncomputable def periodBlock : Set (ℝ × ℝ × ℝ) := Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℝ × ℝ) (1 / 2)

theorem isCompact_periodBlock : IsCompact periodBlock :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

theorem mem_periodBlock {v : ℝ} {z : ℝ × ℝ} (hv : v ∈ Icc 0 (2 * Real.pi)) (hz : ‖z‖ ≤ 1 / 2) :
    ((v, z) : ℝ × ℝ × ℝ) ∈ periodBlock :=
  ⟨hv, by simpa [mem_closedBall_zero_iff] using hz⟩

theorem periodBlock_subset : periodBlock ⊆ solidCover := fun u hu =>
  mem_orbitDisk_of_norm_le (by simpa [mem_closedBall_zero_iff] using hu.2)

variable {U : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3} {x : E3} {X : ℝ × ℝ × ℝ → E3}

theorem inverse_contDiffOn (hX : IsOrbitProduct U Φ x X) :
    ContDiffOn ℝ ∞ (fun u => (fderiv ℝ X u).inverse) solidCover := by
  intro u hu
  have hinv := isInvertible_of_bijective (hX.bijective_deriv u hu)
  have hLs : ContDiffOn ℝ ∞ (fderiv ℝ X) solidCover :=
    hX.smooth.fderiv_of_isOpen CoreAction.isOpen_solidCover (by simp)
  exact (hinv.contDiffAt_map_inverse.comp u
    (hLs.contDiffAt (CoreAction.isOpen_solidCover.mem_nhds hu))).contDiffWithinAt

/-- The derivatives of `(DX)⁻¹` up to a given order are bounded on the period block. -/
theorem inverse_bound (hX : IsOrbitProduct U Φ x X) (m : ℕ) :
    ∃ M : ℝ, ∀ j ≤ m, ∀ u ∈ periodBlock,
      ‖iteratedFDeriv ℝ j (fun u => (fderiv ℝ X u).inverse) u‖ ≤ M := by
  have hs := inverse_contDiffOn hX
  have hc : ∀ j : ℕ, ContinuousOn
      (fun u => ‖iteratedFDeriv ℝ j (fun u => (fderiv ℝ X u).inverse) u‖) periodBlock := by
    intro j
    have h1 := hs.continuousOn_iteratedFDerivWithin (m := j) (by simp)
      CoreAction.isOpen_solidCover.uniqueDiffOn
    have h2 := h1.congr (iteratedFDerivWithin_of_isOpen j CoreAction.isOpen_solidCover).symm
    exact (h2.mono periodBlock_subset).norm
  obtain ⟨M, hM⟩ := isCompact_periodBlock.exists_bound_of_continuousOn
    (continuousOn_finsetSum (Finset.range (m + 1)) fun j _ => hc j)
  refine ⟨M, fun j hj u hu => ?_⟩
  have h1 := hM u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h1
  refine le_trans ?_ h1
  exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j
    (fun u => (fderiv ℝ X u).inverse) u‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

/-- `Dh ∘ X = D(h ∘ X) · (DX)⁻¹` near each point of the solid cover. -/
theorem fderiv_comp_inverse_eventually (hU : IsOpen U) (hX : IsOrbitProduct U Φ x X)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E3 → F}
    (hh : ContDiffOn ℝ ∞ h U) {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) :
    (fun w => fderiv ℝ h (X w)) =ᶠ[𝓝 u]
      fun w => ContinuousLinearMap.compL ℝ E3 (ℝ × ℝ × ℝ) F (fderiv ℝ (h ∘ X) w)
        (fderiv ℝ X w).inverse := by
  filter_upwards [CoreAction.isOpen_solidCover.mem_nhds hu] with w hw
  have hy : X w ∈ U := product_mem hX hw
  have hhd : DifferentiableAt ℝ h (X w) :=
    (hh.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hinv := isInvertible_of_bijective (hX.bijective_deriv w hw)
  rw [ContinuousLinearMap.compL_apply, fderiv_comp w hhd (product_differentiableAt hX hw),
    ContinuousLinearMap.comp_assoc, hinv.self_comp_inverse, ContinuousLinearMap.comp_id]

/-- **Transfer on the period block**, by induction on the order over all target spaces. -/
theorem transfer_block (hU : IsOpen U) (hX : IsOrbitProduct U Φ x X) (m : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : E3 → F),
      ContDiffOn ℝ ∞ h U → ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ periodBlock,
        ‖iteratedFDeriv ℝ m h (X u)‖ ≤
          C * ∑ k ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ k (h ∘ X) u‖ := by
  induction m with
  | zero =>
    intro F _ _ h _
    refine ⟨1, zero_le_one, fun u _ => ?_⟩
    simp [norm_iteratedFDeriv_zero]
  | succ m ih =>
    intro F _ _ h hh
    have hh' : ContDiffOn ℝ ∞ (fderiv ℝ h) U := hh.fderiv_of_isOpen hU (by simp)
    obtain ⟨C₀, hC₀, hb₀⟩ := ih (fderiv ℝ h) hh'
    obtain ⟨M, hM⟩ := inverse_bound hX m
    set M' := max M 0 with hM'
    have hpull : ContDiffOn ℝ ∞ (h ∘ X) solidCover :=
      hh.comp hX.smooth fun _ hu => product_mem hX hu
    have hpull' : ContDiffOn ℝ ∞ (fderiv ℝ (h ∘ X)) solidCover :=
      hpull.fderiv_of_isOpen CoreAction.isOpen_solidCover (by simp)
    have hinvs := inverse_contDiffOn hX
    refine ⟨C₀ * ((m + 1) * (2 ^ m * M')), by positivity, fun u hu => ?_⟩
    have huS := periodBlock_subset hu
    set S := ∑ k ∈ Finset.range (m + 1 + 1), ‖iteratedFDeriv ℝ k (h ∘ X) u‖ with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
    -- each derivative of `Dh ∘ X` up to order `m`
    have hk : ∀ k ≤ m, ‖iteratedFDeriv ℝ k ((fderiv ℝ h) ∘ X) u‖ ≤ 2 ^ m * M' * S := by
      intro k hkm
      have heq := ((fderiv_comp_inverse_eventually hU hX hh huS).iteratedFDeriv ℝ k).eq_of_nhds
      have hB := ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear
        (ContinuousLinearMap.compL ℝ E3 (ℝ × ℝ × ℝ) F) hpull' hinvs
        CoreAction.isOpen_solidCover.uniqueDiffOn huS (n := k) (by simp)
      rw [iteratedFDerivWithin_of_isOpen k CoreAction.isOpen_solidCover huS] at hB
      have hcomp : ((fderiv ℝ h) ∘ X) = fun w => fderiv ℝ h (X w) := rfl
      rw [hcomp, heq]
      refine hB.trans ?_
      have hterm : ∀ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fderiv ℝ (h ∘ X)) solidCover u‖ *
            ‖iteratedFDerivWithin ℝ (k - i) (fun u => (fderiv ℝ X u).inverse) solidCover u‖ ≤
          (k.choose i : ℝ) * (M' * S) := by
        intro i hi
        rw [iteratedFDerivWithin_of_isOpen i CoreAction.isOpen_solidCover huS,
          iteratedFDerivWithin_of_isOpen (k - i) CoreAction.isOpen_solidCover huS,
          norm_iteratedFDeriv_fderiv, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hi' : i + 1 ∈ Finset.range (m + 1 + 1) := by
          have := Finset.mem_range.1 hi
          exact Finset.mem_range.2 (by omega)
        have h1 : ‖iteratedFDeriv ℝ (i + 1) (h ∘ X) u‖ ≤ S :=
          Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k (h ∘ X) u‖)
            (fun _ _ => norm_nonneg _) hi'
        have h2 : ‖iteratedFDeriv ℝ (k - i) (fun u => (fderiv ℝ X u).inverse) u‖ ≤ M' :=
          (hM (k - i) (by omega) u hu).trans (le_max_left _ _)
        rw [mul_comm M' S]
        exact mul_le_mul h1 h2 (norm_nonneg _) hS0
      calc _ ≤ 1 * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (M' * S) := by
            refine mul_le_mul (ContinuousLinearMap.norm_compL_le ℝ E3 (ℝ × ℝ × ℝ) F) (Finset.sum_le_sum hterm)
              (Finset.sum_nonneg fun i _ => ?_) zero_le_one
            positivity
        _ = 2 ^ k * (M' * S) := by
            rw [one_mul, ← Finset.sum_mul]
            congr 1
            exact_mod_cast Nat.sum_range_choose k
        _ ≤ 2 ^ m * M' * S := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (le_max_right _ _))
              hS0
            exact pow_le_pow_right₀ (by norm_num) hkm
    rw [← norm_iteratedFDeriv_fderiv]
    refine (hb₀ u hu).trans ?_
    calc C₀ * ∑ k ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ k ((fderiv ℝ h) ∘ X) u‖
        ≤ C₀ * ∑ _k ∈ Finset.range (m + 1), 2 ^ m * M' * S :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hkr =>
            hk k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hkr))) hC₀
      _ = C₀ * ((m + 1) * (2 ^ m * M')) * S := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- **Derivatives through an orbit product.** -/
theorem iteratedFDeriv_le_of_product' (hU : IsOpen U) (hX : IsOrbitProduct U Φ x X)
    {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) (m : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ v : ℝ, ∀ z : ℝ × ℝ, ‖z‖ < r →
      ‖iteratedFDeriv ℝ m f (X (v, z))‖ ≤
        C * ∑ k ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ k (f ∘ X) (v, z)‖ := by
  obtain ⟨C, -, hC⟩ := transfer_block hU hX m f hf
  refine ⟨1 / 2, by norm_num, C, fun v z hz => ?_⟩
  obtain ⟨k, τ, hτ, hτk⟩ := CoreAction.exists_reduce 0 v
  have hzD : z ∈ orbitDisk := mem_orbitDisk_of_norm_le hz.le
  have hblock : ((τ, z) : ℝ × ℝ × ℝ) ∈ periodBlock :=
    ⟨⟨hτ.1, by linarith [hτ.2]⟩, by simpa [mem_closedBall_zero_iff] using hz.le⟩
  set c : ℝ × ℝ × ℝ := ((k : ℝ) * (2 * Real.pi), ((0 : ℝ), (0 : ℝ))) with hc
  -- the pullback is periodic near `(τ, z)`
  have hper : (fun w => (f ∘ X) (w + c)) =ᶠ[𝓝 ((τ, z) : ℝ × ℝ × ℝ)] (f ∘ X) := by
    filter_upwards [CoreAction.isOpen_solidCover.mem_nhds (show ((τ, z) : ℝ × ℝ × ℝ) ∈
      solidCover from hzD)] with w hw
    have hwc : w + c = (w.1 + (k : ℝ) * (2 * Real.pi), w.2) := by
      ext <;> simp [hc]
    have hmem : ((w.1 + (k : ℝ) * (2 * Real.pi), w.2) : ℝ × ℝ × ℝ) ∈ solidCover := hw
    simp only [Function.comp_apply]
    rw [hwc, (hX.fibers _ hmem w hw).2 ⟨rfl, k, by ring⟩]
  have hvz : ((τ, z) : ℝ × ℝ × ℝ) + c = (v, z) := by
    ext <;> simp [hc, hτk]
  have hderiv : ∀ j, iteratedFDeriv ℝ j (f ∘ X) (τ, z) = iteratedFDeriv ℝ j (f ∘ X) (v, z) := by
    intro j
    rw [← (hper.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_comp_add_right, hvz]
  have hXv : X (v, z) = X (τ, z) := by
    rw [product_shift hX hzD v, product_shift hX hzD τ, hτk]
    have hy := product_mem hX (u := (0, z)) hzD
    obtain ⟨y, hy'⟩ : ∃ y, y = X (0, z) := ⟨_, rfl⟩
    rw [← hy']
    have := (hX.fibers (τ + k * (2 * Real.pi), z) hzD (τ, z) hzD).2 ⟨rfl, k, by ring⟩
    rw [product_shift hX hzD, product_shift hX hzD τ] at this
    rw [← hy'] at this
    exact this
  rw [hXv]
  refine (hC _ hblock).trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hderiv j]

end QS.SingularDefect
