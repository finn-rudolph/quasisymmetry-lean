module

public import QS.Defs.DefiniteExample
public import QS.Proofs.CoreExampleMeridian
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace

/-! The exact solid of `DefiniteCircle`. The meridian variables are
`(q − 4, −2√(6 − q) z)`. Twice this pair parametrizes the unit disk.
The cutoff q < 5 keeps the inverse smooth even near the outer level. -/

@[expose] public section

namespace QS.DefiniteExample

open Real FillingExample RotationExample CoreExample Filter
open scoped ContDiff Topology

noncomputable section

theorem contDiff_s : ContDiff ℝ ∞ s :=
  (((contDiff_q ∞).sub contDiff_const).pow 2).add
    ((contDiff_const.sub (contDiff_const.mul (contDiff_q ∞))).mul ((contDiff_coord ∞ 2).pow 2))

theorem isOpen_U : IsOpen U :=
  (isOpen_lt continuous_q continuous_const).inter (isOpen_lt contDiff_s.continuous continuous_const)

theorem isOpen_regular : IsOpen (U \ Γ) :=
  isOpen_U.sdiff ((isClosed_eq continuous_q continuous_const).inter
    (isClosed_eq (contDiff_coord ∞ 2).continuous continuous_const))

theorem s_axis {x : E3} (hx : x ∈ Γ) : s x = 0 := by
  simp [s, hx.1, hx.2]

theorem axis_subset : Γ ⊆ U := fun _ hx =>
  ⟨by rw [hx.1]; norm_num, by rw [s_axis hx]; norm_num⟩

theorem s_lower {x : E3} (hq : q x ≤ 5) : (q x - 4) ^ 2 + 4 * x 2 ^ 2 ≤ s x := by
  unfold s
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) _

theorem s_pos {x : E3} (hx : x ∈ U \ Γ) : 0 < s x := by
  by_contra! h
  have hb := s_lower hx.1.1.le
  apply hx.2
  constructor <;> nlinarith [sq_nonneg (q x - 4), sq_nonneg (x 2)]

theorem q_pos {x : E3} (hx : x ∈ U) : 0 < q x := by
  nlinarith [s_lower hx.1.le, hx.2, sq_nonneg (x 2)]

theorem s_rot (v : ℝ) (x : E3) : s (rotatePoint 0 north v x) = s x := by
  unfold s
  rw [q_rot, rotatePoint_apply2]

theorem rot_mem {x : E3} (hx : x ∈ U) (v : ℝ) : rotatePoint 0 north v x ∈ U :=
  ⟨by rw [q_rot]; exact hx.1, by rw [s_rot]; exact hx.2⟩

theorem rot_mem_regular {x : E3} (hx : x ∈ U \ Γ) (v : ℝ) : rotatePoint 0 north v x ∈ U \ Γ :=
  ⟨rot_mem hx.1 v, fun h => (s_pos hx).ne' ((s_rot v x).symm.trans (s_axis h))⟩

/-! ### Compact sublevels and shrinking -/

theorem inside_eq {t : ℝ} (ht : t ∈ I) :
    inside U Γ s t = {x | q x ≤ 5 ∧ s x ≤ t} := by
  ext x
  constructor
  · rintro (h | ⟨hx, h⟩)
    · exact ⟨(axis_subset h).1.le, by rw [s_axis h]; exact ht.1.le⟩
    · exact ⟨hx.1.1.le, h⟩
  · rintro ⟨hq, hs⟩
    by_cases h : x ∈ Γ
    · exact Or.inl h
    have hu : s x < 1 / 4 := hs.trans_lt ht.2
    have hq' : q x < 5 := by nlinarith [s_lower hq, sq_nonneg (x 2)]
    exact Or.inr ⟨⟨⟨hq', hu⟩, h⟩, hs⟩

theorem enclosed {t : ℝ} (ht : t ∈ I) :
    IsCompact (inside U Γ s t) ∧ Γ ⊆ interior (inside U Γ s t) := by
  rw [inside_eq ht]
  constructor
  · apply Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_q continuous_const).inter
        (isClosed_le contDiff_s.continuous continuous_const))
    rw [Metric.isBounded_iff_subset_closedBall (0 : E3)]
    refine ⟨3, fun x hx => ?_⟩
    change q x ≤ 5 ∧ s x ≤ t at hx
    have hn : ‖x‖ ^ 2 = q x + x 2 ^ 2 := norm_sq_eq3 x
    rw [mem_closedBall_zero_iff]
    nlinarith [hx.1, hx.2, ht.2, s_lower hx.1, sq_nonneg (q x - 4)]
  · intro x hx
    rw [mem_interior]
    exact ⟨{y | q y < 5 ∧ s y < t}, fun _ hy => ⟨hy.1.le, hy.2.le⟩,
      (isOpen_lt continuous_q continuous_const).inter
        (isOpen_lt contDiff_s.continuous continuous_const),
      (axis_subset hx).1, by rw [s_axis hx]; exact ht.1⟩

theorem compact_leaf {t : ℝ} (ht : t ∈ I) : IsCompact (leaf (U \ Γ) s t) := by
  have h : leaf (U \ Γ) s t = inside U Γ s t ∩ {x | s x = t} := by
    ext x
    constructor
    · rintro ⟨hx, he⟩
      exact ⟨Or.inr ⟨hx, he.le⟩, he⟩
    · rintro ⟨hx | ⟨hx, -⟩, he⟩
      · exact absurd ((s_axis hx).symm.trans he) ht.1.ne
      · exact ⟨hx, he⟩
  rw [h]
  exact (enclosed ht).1.inter_right (isClosed_eq contDiff_s.continuous continuous_const)

/-- Outside any neighborhood of the axis the label on a fixed closed sublevel
has strictly positive minimum, unless there are no points to exclude. -/
theorem shrinking (W : Set E3) (hW : IsOpen W) (hΓ : Γ ⊆ W) :
    ∃ t ∈ I, inside U Γ s t ⊆ W := by
  have ht : (1 / 8 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  by_cases h : inside U Γ s (1 / 8) ⊆ W
  · exact ⟨_, ht, h⟩
  obtain ⟨x, ⟨hx, hxW⟩, hmin⟩ := ((enclosed ht).1.diff hW).exists_isMinOn
    (Set.sdiff_nonempty.mpr h) contDiff_s.continuous.continuousOn
  rcases hx with hx | ⟨hx, hs⟩
  · exact absurd (hΓ hx) hxW
  have hpos := s_pos hx
  refine ⟨s x / 2, ⟨by linarith, by linarith⟩, ?_⟩
  rintro y (hy | ⟨hy, hsy⟩)
  · exact hΓ hy
  by_contra hyW
  have : s x ≤ s y := hmin (show y ∈ inside U Γ s (1 / 8) \ W from
    ⟨Or.inr ⟨hy, by linarith⟩, hyW⟩)
  linarith

/-! ### The meridian disk and its inverse -/

def sectionSet : Set (ℝ × ℝ) :=
  {p | p.1 < 5 ∧ (p.1 - 4) ^ 2 + (24 - 4 * p.1) * p.2 ^ 2 < 1 / 4}

def mer (y : ℝ × ℝ) : ℝ × ℝ :=
  (4 + y.1 / 2, -y.2 / (4 * √(2 - y.1 / 2)))

def back (p : ℝ × ℝ) : ℝ × ℝ := (2 * (p.1 - 4), -4 * √(6 - p.1) * p.2)

theorem section_pos (p : ℝ × ℝ) (hp : p ∈ sectionSet) : 0 < p.1 := by
  obtain ⟨h, hs⟩ := hp
  nlinarith [mul_nonneg (show 0 ≤ 24 - 4 * p.1 by linarith) (sq_nonneg p.2)]

theorem disk_bound {y : ℝ × ℝ} (hy : y ∈ unitDisk) : 0 < 2 - y.1 / 2 := by
  change y.1 ^ 2 + y.2 ^ 2 < 1 at hy
  nlinarith [sq_nonneg y.2]

theorem mer_smooth : ContDiffOn ℝ ∞ mer unitDisk := by
  have h : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ => √(2 - y.1 / 2)) unitDisk :=
    ContDiffOn.sqrt (by fun_prop) fun _ hy => (disk_bound hy).ne'
  exact ContDiffOn.prodMk (by fun_prop)
    (ContDiffOn.div (by fun_prop) (contDiffOn_const.mul h)
      fun _ hy => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (disk_bound hy)).ne')

theorem back_mer {y : ℝ × ℝ} (hy : y ∈ unitDisk) : back (mer y) = y := by
  have h := Real.sqrt_pos.mpr (disk_bound hy)
  simp only [back, mer, show 6 - (4 + y.1 / 2) = 2 - y.1 / 2 by ring]
  generalize √(2 - y.1 / 2) = w at h ⊢
  ext <;> field_simp
  ring

theorem mer_level {y : ℝ × ℝ} (hy : y ∈ unitDisk) :
    ((mer y).1 - 4) ^ 2 + (24 - 4 * (mer y).1) * (mer y).2 ^ 2 =
      (y.1 ^ 2 + y.2 ^ 2) / 4 := by
  have h := Real.sqrt_pos.mpr (disk_bound hy)
  simp only [mer]
  have hw := Real.sq_sqrt (disk_bound hy).le
  generalize √(2 - y.1 / 2) = w at h hw ⊢
  field_simp
  rw [hw]
  ring

theorem mer_mem {y : ℝ × ℝ} (hy : y ∈ unitDisk) : mer y ∈ sectionSet := by
  change y.1 ^ 2 + y.2 ^ 2 < 1 at hy
  constructor
  · change 4 + y.1 / 2 < 5
    nlinarith [sq_nonneg y.2]
  · rw [mer_level hy]
    linarith

theorem mer_onto {p : ℝ × ℝ} (hp : p ∈ sectionSet) : p ∈ mer '' unitDisk := by
  obtain ⟨h, hs⟩ := hp
  have hd : 0 < 6 - p.1 := by linarith
  refine ⟨back p, ?_, ?_⟩
  · simp only [unitDisk, Set.mem_ofPred_eq, back, mul_pow, Real.sq_sqrt hd.le]
    nlinarith
  · have := Real.sqrt_pos.mpr hd
    simp only [mer, back, show 2 - 2 * (p.1 - 4) / 2 = 6 - p.1 by ring]
    ext <;> field_simp
    ring

theorem meridian : IsMeridianChart mer sectionSet where
  smooth := mer_smooth
  image_eq := Set.Subset.antisymm (Set.image_subset_iff.mpr (fun _ hy => mer_mem hy))
    (fun _ hp => mer_onto hp)
  injOn := fun y hy z hz he => by rw [← back_mer hy, he, back_mer hz]
  bijective y hy := by
    have hd := (mer_smooth.contDiffAt (isOpen_unitDisk.mem_nhds hy)).differentiableAt (by simp)
    have h6 : 6 - (mer y).1 ≠ 0 := by linarith [(mer_mem hy).1]
    have hb : DifferentiableAt ℝ back (mer y) := by unfold back; fun_prop
    have he : back ∘ mer =ᶠ[𝓝 y] id :=
      eventually_of_mem (isOpen_unitDisk.mem_nhds hy) fun _ hz => back_mer hz
    have hf := ((hb.hasFDerivAt.comp y hd.hasFDerivAt).congr_of_eventuallyEq he.symm).unique
      (hasFDerivAt_id _)
    have hi : Function.Injective (fderiv ℝ mer y) := by
      intro v w hvw
      rw [← show ContinuousLinearMap.id ℝ (ℝ × ℝ) v = v from rfl,
        ← show ContinuousLinearMap.id ℝ (ℝ × ℝ) w = w from rfl, ← hf]
      simp only [ContinuousLinearMap.comp_apply, hvw]
    exact ⟨hi, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ mer y).toLinearMap)).mp hi⟩

theorem solid : IsOpenSolidTorus U := isOpenSolidTorus_revolve meridian section_pos

theorem solid_level {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) :
    s (revolveChart mer u) = (u.2.1 ^ 2 + u.2.2 ^ 2) / 4 := by
  unfold s
  rw [meridian.q_chart section_pos hu, IsMeridianChart.chart_apply2]
  exact mer_level hu

end

end QS.DefiniteExample
