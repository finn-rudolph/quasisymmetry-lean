module

public import QS.Defs.Filling
public import QS.Proofs.FillingExampleFillings
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.ProperSpace

/-! The force-free example of `statements/QuasisymmetricMarking.md`, Witnesses: the label
`lab = (q - 1)² + 4 (2 - q) z²`, the solid `dom = {q < 2, lab < 1/4}`, its levels, compactness,
enclosure and shrinking. The core `Γ` and the interval `I` are those of `QS.FillingExample`. -/

@[expose] public section

namespace QS.ForceFreeExample

open QS.FillingExample Real

noncomputable section

/-- The label: the squared norm of the disk coordinates `(q - 1, 2 √(2 - q) z)`. -/
def lab (x : E3) : ℝ := (q x - 1) ^ 2 + 4 * (2 - q x) * x 2 ^ 2

/-- The solid torus `{q < 2, lab < 1/4}`. -/
def dom : Set E3 := {x | q x < 2 ∧ lab x < 1 / 4}

/-- The vertical component `q - 1 - 2 z²` of the field, a quarter of `∂_R lab / R`. -/
def Kz (x : E3) : ℝ := q x - 1 - 2 * x 2 ^ 2

theorem hasFDerivAt_lab (x : E3) :
    HasFDerivAt lab (lin3 (4 * x 0 * Kz x) (4 * x 1 * Kz x) (8 * (2 - q x) * x 2)) x :=
  d3_congr (d3_add (d3_sq (d3_sub (hasFDerivAt_q x) (hasFDerivAt_lin3_const 1 x)))
      (d3_mul (d3_mul (hasFDerivAt_lin3_const 4 x)
        (d3_sub (hasFDerivAt_lin3_const 2 x) (hasFDerivAt_q x))) (d3_sq (hasFDerivAt_coord2 x))))
    (by unfold Kz; ring) (by unfold Kz; ring) (by ring)

theorem gradient_lab (x : E3) :
    gradient lab x = !₂[4 * x 0 * Kz x, 4 * x 1 * Kz x, 8 * (2 - q x) * x 2] :=
  gradient_of_lin3 (hasFDerivAt_lab x)

theorem continuous_lab : Continuous lab :=
  continuous_iff_continuousAt.2 fun x => (hasFDerivAt_lab x).continuousAt

theorem contDiff_lab (n : WithTop ℕ∞) : ContDiff ℝ n lab := by
  unfold lab
  exact (((contDiff_q n).sub contDiff_const).pow 2).add
    ((contDiff_const.mul (contDiff_const.sub (contDiff_q n))).mul ((contDiff_coord n 2).pow 2))

theorem lab_vec3 (a b c : ℝ) :
    lab !₂[a, b, c] = (a ^ 2 + b ^ 2 - 1) ^ 2 + 4 * (2 - (a ^ 2 + b ^ 2)) * c ^ 2 := by
  simp [lab, q]

theorem lab_nonneg {x : E3} (hq : q x < 2) : 0 ≤ lab x := by
  unfold lab
  have h1 : 0 ≤ (2 - q x) * x 2 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith [sq_nonneg (q x - 1)]

theorem sq_le_lab {x : E3} (hq : q x < 2) : (q x - 1) ^ 2 ≤ lab x := by
  unfold lab
  have h1 : 0 ≤ (2 - q x) * x 2 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith

theorem dom_q_bounds {x : E3} (hq : q x < 2) (h : lab x < 1 / 4) : 1 / 2 < q x ∧ q x < 3 / 2 := by
  have := sq_le_lab hq
  constructor <;> nlinarith [sq_nonneg (q x - 1)]

theorem dom_z_sq_le {x : E3} (hq : q x < 2) (h : lab x < 1 / 4) : 2 * x 2 ^ 2 ≤ lab x := by
  have hb := (dom_q_bounds hq h).2
  unfold lab
  have h1 : 0 ≤ (1 / 2 - (2 - q x)) * x 2 ^ 2 + (2 - q x) * x 2 ^ 2 := by
    nlinarith [sq_nonneg (x 2)]
  nlinarith [sq_nonneg (q x - 1), sq_nonneg (x 2), mul_nonneg (show (0 : ℝ) ≤ 3 / 2 - q x by linarith) (sq_nonneg (x 2))]

theorem lab_eq_zero_iff {x : E3} (hq : q x < 2) : lab x = 0 ↔ x ∈ Γ := by
  constructor
  · intro h
    have h1 := sq_le_lab hq
    have hq1 : q x = 1 := by nlinarith [sq_nonneg (q x - 1)]
    refine ⟨hq1, ?_⟩
    unfold lab at h
    rw [hq1] at h
    nlinarith [sq_nonneg (x 2)]
  · rintro ⟨h1, h2⟩
    simp [lab, h1, h2]

theorem q_lt_two_of_mem_Γ {x : E3} (hx : x ∈ Γ) : q x < 2 := by
  rw [hx.1]; norm_num

theorem lab_of_mem_Γ {x : E3} (hx : x ∈ Γ) : lab x = 0 :=
  (lab_eq_zero_iff (q_lt_two_of_mem_Γ hx)).2 hx

theorem isOpen_dom : IsOpen dom :=
  (isOpen_lt continuous_q continuous_const).inter (isOpen_lt continuous_lab continuous_const)

theorem isOpen_domΓ : IsOpen (dom \ Γ) := isOpen_dom.sdiff isClosed_Γ

theorem Γ_subset_dom : Γ ⊆ dom := fun x hx =>
  ⟨q_lt_two_of_mem_Γ hx, by rw [lab_of_mem_Γ hx]; norm_num⟩

theorem q_pos_of_mem_dom {x : E3} (hx : x ∈ dom) : 0 < q x := by
  linarith [(dom_q_bounds hx.1 hx.2).1]

theorem leaf_dom_eq {t : ℝ} (ht : t ∈ I) : leaf (dom \ Γ) lab t = {x | q x < 2 ∧ lab x = t} := by
  ext x
  simp only [leaf, Set.mem_ofPred_eq, Set.mem_sdiff]
  constructor
  · rintro ⟨⟨hU, -⟩, h⟩; exact ⟨hU.1, h⟩
  · rintro ⟨hq, h⟩
    refine ⟨⟨⟨hq, ?_⟩, ?_⟩, h⟩
    · rw [h]; exact ht.2
    · rw [← lab_eq_zero_iff hq, h]; exact ht.1.ne'

theorem inside_dom_eq {t : ℝ} (ht : t ∈ I) : inside dom Γ lab t = {x | q x < 2 ∧ lab x ≤ t} := by
  ext x
  simp only [inside, Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff]
  constructor
  · rintro (h | h)
    · exact ⟨q_lt_two_of_mem_Γ h, by rw [lab_of_mem_Γ h]; exact ht.1.le⟩
    · exact ⟨h.1.1.1, h.2⟩
  · rintro ⟨hq, h⟩
    by_cases hx : x ∈ Γ
    · exact Or.inl hx
    · exact Or.inr ⟨⟨⟨hq, lt_of_le_of_lt h ht.2⟩, hx⟩, h⟩

theorem sublevel_eq {t : ℝ} (ht : t < 1 / 4) :
    {x : E3 | q x < 2 ∧ lab x ≤ t} = {x : E3 | q x ≤ 3 / 2 ∧ lab x ≤ t} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hq, h⟩
    exact ⟨(dom_q_bounds hq (lt_of_le_of_lt h ht)).2.le, h⟩
  · rintro ⟨hq, h⟩
    exact ⟨by linarith, h⟩

theorem isCompact_sublevel_dom {t : ℝ} (ht : t < 1 / 4) :
    IsCompact {x : E3 | q x < 2 ∧ lab x ≤ t} := by
  rw [sublevel_eq ht]
  apply Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_q continuous_const).inter (isClosed_le continuous_lab continuous_const))
  rw [Metric.isBounded_iff_subset_closedBall (0 : E3)]
  refine ⟨2, fun x hx => ?_⟩
  obtain ⟨hq, h⟩ := hx
  have hq' : q x ≤ 3 / 2 := hq
  have h' : lab x ≤ t := h
  have hz := dom_z_sq_le (by linarith : q x < 2) (lt_of_le_of_lt h' ht)
  have hn : ‖x‖ ^ 2 < 2 := by
    rw [norm_sq_eq3]
    have : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
    nlinarith
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg x]

theorem isCompact_leaf_dom {t : ℝ} (ht : t ∈ I) : IsCompact (leaf (dom \ Γ) lab t) := by
  have h := (isCompact_sublevel_dom ht.2).inter_right
    (isClosed_eq continuous_lab (continuous_const (y := t)))
  convert h using 1
  rw [leaf_dom_eq ht]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨hq, h⟩; exact ⟨⟨hq, h.le⟩, h⟩
  · rintro ⟨⟨hq, -⟩, h⟩; exact ⟨hq, h⟩

theorem enclosed_dom {t : ℝ} (ht : t ∈ I) :
    IsCompact (inside dom Γ lab t) ∧ Γ ⊆ interior (inside dom Γ lab t) := by
  rw [inside_dom_eq ht]
  refine ⟨isCompact_sublevel_dom ht.2, ?_⟩
  intro x hx
  rw [mem_interior]
  refine ⟨{y | q y < 2 ∧ lab y < t}, fun y hy => ⟨hy.1, hy.2.le⟩,
    (isOpen_lt continuous_q continuous_const).inter (isOpen_lt continuous_lab continuous_const), ?_⟩
  exact ⟨q_lt_two_of_mem_Γ hx, by rw [lab_of_mem_Γ hx]; exact ht.1⟩

theorem shrinking_dom (W : Set E3) (hW : IsOpen W) (hΓ : Γ ⊆ W) :
    ∃ t ∈ I, inside dom Γ lab t ⊆ W := by
  obtain ⟨δ, hδ, hsub⟩ := isCompact_Γ.exists_thickening_subset_open hW hΓ
  set t := min (δ ^ 2 / 4) (1 / 8) with ht_def
  have ht0 : 0 < t := lt_min (by positivity) (by norm_num)
  have ht1 : t ≤ 1 / 8 := min_le_right _ _
  have ht2 : t ≤ δ ^ 2 / 4 := min_le_left _ _
  have htI : t ∈ I := ⟨ht0, by linarith⟩
  refine ⟨t, htI, ?_⟩
  rw [inside_dom_eq htI]
  rintro x ⟨hq2, hx⟩
  apply hsub
  have hs4 : lab x < 1 / 4 := by linarith
  have hq := dom_q_bounds hq2 hs4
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
  have hz := dom_z_sq_le hq2 hs4
  have hsx := sq_le_lab hq2
  nlinarith

theorem image_lab : lab '' (dom \ Γ) = I := by
  ext t
  constructor
  · rintro ⟨x, ⟨hU, hΓ⟩, rfl⟩
    refine ⟨?_, hU.2⟩
    rcases (lab_nonneg hU.1).lt_or_eq with h | h
    · exact h
    · exact absurd ((lab_eq_zero_iff hU.1).1 h.symm) hΓ
  · intro ht
    have ht0 : 0 ≤ t := ht.1.le
    have hst : √t < 1 / 2 := by
      rw [show (1 / 2 : ℝ) = √(1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt ht0 ht.2
    have hs0 := Real.sqrt_nonneg t
    have hq : q !₂[√(1 + √t), 0, 0] = 1 + √t := by
      rw [q_vec3, Real.sq_sqrt (by positivity)]; ring
    have hs : lab !₂[√(1 + √t), 0, 0] = t := by
      rw [lab_vec3, Real.sq_sqrt (by positivity)]
      simp [Real.sq_sqrt ht0]
    refine ⟨!₂[√(1 + √t), 0, 0], ⟨⟨by rw [hq]; linarith, by rw [hs]; exact ht.2⟩, ?_⟩, hs⟩
    rw [← lab_eq_zero_iff (by rw [hq]; linarith), hs]; exact ht.1.ne'

theorem grad_lab_ne_zero {x : E3} (hx : x ∈ dom \ Γ) : gradient lab x ≠ 0 := by
  rw [gradient_lab]
  intro h
  rw [vec3_eq_zero_iff] at h
  obtain ⟨h0, h1, h2⟩ := h
  have hb := dom_q_bounds hx.1.1 hx.1.2
  have hz : x 2 = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · norm_num at h
      · linarith
    · exact h
  apply hx.2
  refine ⟨?_, hz⟩
  by_contra hq1
  have hK : Kz x ≠ 0 := by
    unfold Kz; rw [hz]; intro h; apply hq1; linarith
  have hx0 : x 0 = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · norm_num at h
      · exact h
    · exact absurd h hK
  have hx1 : x 1 = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · norm_num at h
      · exact h
    · exact absurd h hK
  have : q x = 0 := by unfold q; rw [hx0, hx1]; ring
  linarith

end

end QS.ForceFreeExample
