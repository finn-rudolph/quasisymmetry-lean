module

public import QS.Defs.Filling
public import QS.Defs.FillingExamples
public import QS.Proofs.FillingExampleCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.ProperSpace

/-! The label `s`, the solid `U`, the core `Γ` and the interval `I` shared by both explicit
fillings: derivatives, levels, compactness, enclosure and shrinking. -/

@[expose] public section

namespace QS.FillingExample

noncomputable section

/-- The bracket in the gradient of `s`. -/
def K (x : E3) : ℝ := 4 * (q x - 1) + 2 * x 2 ^ 2

theorem q_vec3 (a b c : ℝ) : q !₂[a, b, c] = a ^ 2 + b ^ 2 := by simp [q]

theorem s_vec3 (a b c : ℝ) : s !₂[a, b, c] = (a ^ 2 + b ^ 2 - 1) ^ 2 + (a ^ 2 + b ^ 2) * c ^ 2 := by
  simp [s, q]

theorem q_nonneg (x : E3) : 0 ≤ q x := by unfold q; positivity

theorem hasFDerivAt_q (x : E3) : HasFDerivAt q (lin3 (2 * x 0) (2 * x 1) 0) x :=
  d3_congr (d3_add (d3_sq (hasFDerivAt_coord0 x)) (d3_sq (hasFDerivAt_coord1 x)))
    (by ring) (by ring) (by ring)

theorem hasFDerivAt_s (x : E3) :
    HasFDerivAt s (lin3 (x 0 * K x) (x 1 * K x) (2 * q x * x 2)) x :=
  d3_congr (d3_add (d3_sq (d3_sub (hasFDerivAt_q x) (hasFDerivAt_lin3_const 1 x)))
      (d3_mul (hasFDerivAt_q x) (d3_sq (hasFDerivAt_coord2 x))))
    (by unfold K; ring) (by unfold K; ring) (by ring)

theorem gradient_s (x : E3) : gradient s x = !₂[x 0 * K x, x 1 * K x, 2 * q x * x 2] :=
  gradient_of_lin3 (hasFDerivAt_s x)

theorem continuous_q : Continuous q :=
  continuous_iff_continuousAt.2 fun x => (hasFDerivAt_q x).continuousAt

theorem continuous_s : Continuous s :=
  continuous_iff_continuousAt.2 fun x => (hasFDerivAt_s x).continuousAt

theorem continuous_coord2 : Continuous fun x : E3 => x 2 :=
  continuous_iff_continuousAt.2 fun x => (hasFDerivAt_coord2 x).continuousAt

theorem s_nonneg (x : E3) : 0 ≤ s x := by
  unfold s; have := q_nonneg x; positivity

theorem s_eq_zero_iff (x : E3) : s x = 0 ↔ x ∈ Γ := by
  unfold s Γ
  have hq := q_nonneg x
  constructor
  · intro h
    have h1 : (q x - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (q x - 1), mul_nonneg hq (sq_nonneg (x 2))]
    have hq1 : q x = 1 := by nlinarith [sq_nonneg (q x - 1)]
    refine ⟨hq1, ?_⟩
    rw [hq1] at h; nlinarith [sq_nonneg (x 2)]
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

theorem q_bounds {x : E3} (h : s x < 1 / 4) : 1 / 2 < q x ∧ q x < 3 / 2 := by
  unfold s at h
  have := mul_nonneg (q_nonneg x) (sq_nonneg (x 2))
  constructor <;> nlinarith [sq_nonneg (q x - 1)]

theorem q_pos {x : E3} (h : s x < 1 / 4) : 0 < q x := by linarith [(q_bounds h).1]

theorem z_sq_le {x : E3} (h : s x < 1 / 4) : x 2 ^ 2 ≤ 2 * s x := by
  have := (q_bounds h).1
  unfold s
  nlinarith [sq_nonneg (q x - 1), sq_nonneg (x 2)]

theorem norm_sq_lt {x : E3} (h : s x < 1 / 4) : ‖x‖ ^ 2 < 2 := by
  rw [norm_sq_eq3]
  have h1 := (q_bounds h).2
  have h2 := z_sq_le h
  unfold q at h1
  linarith

theorem isOpen_U : IsOpen U := isOpen_lt continuous_s continuous_const

theorem isClosed_Γ : IsClosed Γ :=
  (isClosed_eq continuous_q continuous_const).inter (isClosed_eq continuous_coord2 continuous_const)

theorem isOpen_UΓ : IsOpen (U \ Γ) := isOpen_U.sdiff isClosed_Γ

theorem isCompact_sublevel {t : ℝ} (ht : t < 1 / 4) : IsCompact {x : E3 | s x ≤ t} := by
  apply Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_s continuous_const)
  rw [Metric.isBounded_iff_subset_closedBall (0 : E3)]
  refine ⟨2, fun x hx => ?_⟩
  have h := norm_sq_lt (lt_of_le_of_lt hx ht)
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg x]

theorem Γ_eq : Γ = {x : E3 | s x ≤ 0} := by
  ext x
  simp only [Set.mem_ofPred_eq, ← s_eq_zero_iff]
  constructor
  · intro h; rw [h]
  · intro h; linarith [s_nonneg x]

theorem isCompact_Γ : IsCompact Γ := by
  rw [Γ_eq]; exact isCompact_sublevel (by norm_num)

theorem Γ_subset_U : Γ ⊆ U := by
  intro x hx
  show s x < 1 / 4
  rw [(s_eq_zero_iff x).2 hx]; norm_num

theorem leaf_eq {t : ℝ} (ht : t ∈ I) : leaf (U \ Γ) s t = {x | s x = t} := by
  ext x
  simp only [leaf, Set.mem_ofPred_eq, Set.mem_sdiff]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨?_, ?_⟩, h⟩
    · show s x < 1 / 4; rw [h]; exact ht.2
    · rw [← s_eq_zero_iff, h]; exact ht.1.ne'

theorem inside_eq {t : ℝ} (ht : t ∈ I) : inside U Γ s t = {x | s x ≤ t} := by
  ext x
  simp only [inside, Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff]
  constructor
  · rintro (h | h)
    · rw [(s_eq_zero_iff x).2 h]; exact ht.1.le
    · exact h.2
  · intro h
    by_cases hx : x ∈ Γ
    · exact Or.inl hx
    · exact Or.inr ⟨⟨show s x < 1 / 4 from lt_of_le_of_lt h ht.2, hx⟩, h⟩

theorem isCompact_leaf {t : ℝ} (ht : t ∈ I) : IsCompact (leaf (U \ Γ) s t) := by
  rw [leaf_eq ht]
  exact (isCompact_sublevel ht.2).of_isClosed_subset (isClosed_eq continuous_s continuous_const)
    fun x hx => le_of_eq hx

theorem enclosed {t : ℝ} (ht : t ∈ I) :
    IsCompact (inside U Γ s t) ∧ Γ ⊆ interior (inside U Γ s t) := by
  rw [inside_eq ht]
  refine ⟨isCompact_sublevel ht.2, ?_⟩
  intro x hx
  rw [mem_interior]
  refine ⟨{y | s y < t}, fun y (hy : s y < t) => show s y ≤ t from le_of_lt hy, isOpen_lt continuous_s continuous_const, ?_⟩
  show s x < t
  rw [(s_eq_zero_iff x).2 hx]; exact ht.1

theorem shrinking (W : Set E3) (hW : IsOpen W) (hΓ : Γ ⊆ W) :
    ∃ t ∈ I, inside U Γ s t ⊆ W := by
  obtain ⟨δ, hδ, hsub⟩ := isCompact_Γ.exists_thickening_subset_open hW hΓ
  set t := min (δ ^ 2 / 4) (1 / 8) with ht_def
  have ht0 : 0 < t := lt_min (by positivity) (by norm_num)
  have ht1 : t ≤ 1 / 8 := min_le_right _ _
  have ht2 : t ≤ δ ^ 2 / 4 := min_le_left _ _
  have htI : t ∈ I := ⟨ht0, by linarith⟩
  refine ⟨t, htI, ?_⟩
  rw [inside_eq htI]
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  apply hsub
  have hs4 : s x < 1 / 4 := by linarith
  have hq := q_bounds hs4
  set R := √(q x) with hR
  have hRpos : 0 < R := Real.sqrt_pos.2 (by linarith)
  have hR2 : R ^ 2 = q x := Real.sq_sqrt (q_nonneg x)
  set y : E3 := !₂[x 0 / R, x 1 / R, 0]
  have hy0 : y 0 = x 0 / R := by simp [y]
  have hy1 : y 1 = x 1 / R := by simp [y]
  have hy2 : y 2 = 0 := by simp [y]
  have hxx : x 0 ^ 2 + x 1 ^ 2 = R ^ 2 := by rw [hR2]; rfl
  have hy : y ∈ Γ := by
    show q y = 1 ∧ y 2 = 0
    refine ⟨?_, hy2⟩
    simp only [q, hy0, hy1]
    field_simp
    linarith
  rw [Metric.mem_thickening_iff]
  refine ⟨y, hy, ?_⟩
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hδ]
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, hy0, hy1, hy2]
  have hdist : (x 0 - x 0 / R) ^ 2 + (x 1 - x 1 / R) ^ 2 + (x 2 - 0) ^ 2 =
      (R - 1) ^ 2 + x 2 ^ 2 := by
    field_simp
    linear_combination (R - 1) ^ 2 * hxx
  rw [hdist]
  have hRm : (R - 1) ^ 2 ≤ (q x - 1) ^ 2 := by
    rw [← hR2]
    have : 0 ≤ R := hRpos.le
    nlinarith [sq_nonneg (R - 1), sq_nonneg R]
  have hz := z_sq_le hs4
  have hsx : (q x - 1) ^ 2 ≤ s x := by
    unfold s; nlinarith [mul_nonneg (q_nonneg x) (sq_nonneg (x 2))]
  nlinarith

theorem image_s : s '' (U \ Γ) = I := by
  ext t
  constructor
  · rintro ⟨x, ⟨hU, hΓ⟩, rfl⟩
    refine ⟨?_, hU⟩
    rcases (s_nonneg x).lt_or_eq with h | h
    · exact h
    · exact absurd ((s_eq_zero_iff x).1 h.symm) hΓ
  · intro ht
    have ht0 : 0 ≤ t := ht.1.le
    have hs : s !₂[√(1 + √t), 0, 0] = t := by
      rw [s_vec3, Real.sq_sqrt (by positivity)]
      simp [Real.sq_sqrt ht0]
    refine ⟨!₂[√(1 + √t), 0, 0], ?_, ?_⟩
    · refine ⟨show s _ < 1 / 4 by rw [hs]; exact ht.2, ?_⟩
      rw [← s_eq_zero_iff, hs]; exact ht.1.ne'
    · exact hs

theorem grad_s_ne_zero {x : E3} (hx : x ∈ U \ Γ) : gradient s x ≠ 0 := by
  rw [gradient_s]
  intro h
  rw [vec3_eq_zero_iff] at h
  obtain ⟨h0, h1, h2⟩ := h
  have hq := q_pos (show s x < 1 / 4 from hx.1)
  have hz : x 2 = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · norm_num at h
      · linarith
    · exact h
  apply hx.2
  refine ⟨?_, hz⟩
  by_contra hq1
  have hK : K x ≠ 0 := by
    unfold K; rw [hz]; intro h; apply hq1; linarith
  have hx0 : x 0 = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact h
    · exact absurd h hK
  have hx1 : x 1 = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h hK
  have : q x = 0 := by unfold q; rw [hx0, hx1]; ring
  linarith

end

end QS.FillingExample
