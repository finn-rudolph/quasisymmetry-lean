module

public import QS.Proofs.CoreTraceFlux
import QS.Proofs.CoreVariationRows
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Localize a system with a common smooth cutoff, and pass from the
sum-of-absolute-values inequality to a sum-of-squares inequality. -/

public section
noncomputable section
namespace QS.CoreTrace.Radial
open Set Filter Topology CoreVariation
open scoped ContDiff

variable {ι : Type} [Fintype ι]

@[expose] def energy (f : ι → E3 → ℝ) (y : E3) :=
  ∑ i, (gradSq (f i) y + f i y ^ 2)

@[expose] def source (f : ι → E3 → ℝ) (y : E3) :=
  ∑ i, lap (f i) y ^ 2

theorem energy_nonneg (f : ι → E3 → ℝ) (y : E3) : 0 ≤ energy f y :=
  Finset.sum_nonneg fun _ _ => add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem source_nonneg (f : ι → E3 → ℝ) (y : E3) : 0 ≤ source f y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_zero {f : ι → E3 → ℝ} {y : E3} (hz : energy f y = 0) (i : ι) : f i y = 0 := by
  have hg : ∀ i, 0 ≤ gradSq (f i) y := fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht : gradSq (f i) y + f i y ^ 2 ≤ energy f y :=
    Finset.single_le_sum (f := fun i => gradSq (f i) y + f i y ^ 2)
      (fun j _ => add_nonneg (hg j) (sq_nonneg _)) (Finset.mem_univ i)
  nlinarith [hg i]

theorem square_bound (f : ι → E3 → ℝ) (y : E3) (C : ℝ)
    (h : ∑ i, |lap (f i) y| ≤ C * ∑ i, (|f i y| + ∑ j : Fin 3, |pd j (f i) y|)) :
    source f y ≤ (C ^ 2 * (Fintype.card ι : ℝ) * 4) * energy f y := by
  let v := fun i => |f i y| + ∑ j : Fin 3, |pd j (f i) y|
  have hv : ∀ i, v i ^ 2 ≤ 4 * (gradSq (f i) y + f i y ^ 2) := by
    intro i
    have ha := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => |pd j (f i) y|)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, sq_abs] at ha
    have hb := sq_nonneg (3 * |f i y| - ∑ j, |pd j (f i) y|)
    unfold v gradSq
    nlinarith only [ha, hb, sq_abs (f i y)]
  calc source f y ≤ (∑ i, |lap (f i) y|) ^ 2 := by
        simpa only [source, sq_abs] using (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
          (f := fun i => |lap (f i) y|) (fun _ _ => abs_nonneg _))
    _ ≤ (C * ∑ i, v i) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h _
    _ ≤ C ^ 2 * ((Fintype.card ι : ℝ) * (∑ i, v i ^ 2)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by simpa using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := v))) (sq_nonneg _)
    _ = (C ^ 2 * (Fintype.card ι : ℝ)) * (∑ i, v i ^ 2) := by ring
    _ ≤ _ := by
      rw [mul_assoc _ 4, energy, Finset.mul_sum  _ _ (4 : ℝ)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hv i) (by positivity)

/-- Compactly supported, smooth, flat test system. -/
structure Test (x : E3) (f : ι → E3 → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  flat : ∀ i, IsFlatAt (f i) x
  outside : ∀ i, ∀ y, 1 / 2 < dist y x → f i y = 0

omit [Fintype ι] in
/-- Smooth cutoff which preserves the system on a smaller open ball. -/
theorem localize {O : Set E3} (hO : IsOpen O) {x : E3} (hx : x ∈ O)
    (Y : ι → E3 → ℝ) (hY : ∀ i, ContDiffOn ℝ ∞ (Y i) O)
    (hz : ∀ i, IsFlatAt (Y i) x) :
    ∃ (f : ι → E3 → ℝ) (R : ℝ), 0 < R ∧ Metric.ball x R ⊆ O ∧ Test x f ∧
      ∀ i, EqOn (f i) (Y i) (Metric.ball x R) := by
  obtain ⟨δ,hδ,hδO⟩ := Metric.isOpen_iff.mp hO _ hx
  let a := min δ (1/2)
  have ha : 0 < a := lt_min hδ (by norm_num)
  let χ : ContDiffBump x := ⟨a/4, a/2, by linarith, by linarith⟩
  have hO' : Metric.closedBall x χ.rOut ⊆ O := by
    apply Set.Subset.trans _ hδO
    exact Metric.closedBall_subset_ball (show a/2 < δ by linarith [show a ≤ δ from min_le_left _ _])
  have hsub : Metric.ball x χ.rIn ⊆ O :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall χ.rIn_lt_rOut.le)).trans hO'
  let f : ι → E3 → ℝ := fun i y => χ y * Y i y
  have he : ∀ i, EqOn (f i) (Y i) (Metric.ball x χ.rIn) := fun i y hy => by
    simp only [f, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
  refine ⟨f, χ.rIn, χ.rIn_pos, hsub, ⟨?_, ?_, ?_⟩, he⟩
  · intro i
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ O
    · exact χ.contDiff.contDiffAt.mul ((hY i).contDiffAt (hO.mem_nhds hy))
    · have hn : y ∉ tsupport (χ : E3 → ℝ) := by rw [χ.tsupport_eq]; exact mt (@hO' y) hy
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with z hz'
      simp only [f, hz', Pi.zero_apply, zero_mul]
  · exact fun i => (hz i).congr Metric.isOpen_ball (Metric.mem_ball_self χ.rIn_pos) (he i).symm
  · intro i y hy
    have hle : χ.rOut ≤ dist y x := show a/2 ≤ _ by
      linarith [show a ≤ 1/2 from min_le_right _ _]
    simp only [f, χ.zero_of_le_dist hle, zero_mul]

theorem local_bound {x : E3} {R : ℝ} {Y f : ι → E3 → ℝ}
    (he : ∀ i, EqOn (f i) (Y i) (Metric.ball x R)) {C : ℝ}
    (h : ∀ y ∈ Metric.ball x R,
      ∑ i, |lap (Y i) y| ≤ C * ∑ i, (|Y i y| + ∑ j : Fin 3, |pd j (Y i) y|)) :
    ∀ y ∈ Metric.ball x R, source f y ≤ (C ^ 2 * (Fintype.card ι : ℝ) * 4) * energy f y := by
  intro y hy
  apply square_bound f y C
  simp only [lap_congr Metric.isOpen_ball (he _) hy, pd_congr Metric.isOpen_ball (he _) _ hy,
    he _ hy]
  exact h y hy

end QS.CoreTrace.Radial
end
