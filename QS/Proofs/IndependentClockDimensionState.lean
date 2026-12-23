module

public import QS.Proofs.IndependentClockDimensionClock
public import QS.Lib.IndependentClockDimension
public import QS.Lib.ActiveClockFieldRates
import QS.Proofs.ActiveClockFieldProjection

/-! Finiteness of the field of all orders from algebraicity of the ordinary coordinates. The proof
uses the two rate projections of `ActiveClockField` for the three Taylor rows. -/

@[expose] public section

namespace QS.IndependentClock

open Pressure TaylorField ActiveClock IntermediateField LaurentSeries

noncomputable section

def base (d : PressureData) (s : ℝ) :=
  adjoin ℂ {taylorAt d.k s, d.pairClockAt s}

def tilt (d : PressureData) (s : ℝ) :=
  adjoin ℂ {taylorAt d.k s, d.pairClockAt s, taylorAt d.x s}

def points (d : PressureData) (s : ℝ) :=
  insert (d.pairClockAt s) (coordinates d s)

def pointField (d : PressureData) (s : ℝ) := adjoin ℂ (points d s)

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

theorem tilt_eq (d : PressureData) (s : ℝ) :
    tilt d s = adjoin ℂ (insert (taylorAt d.x s) {taylorAt d.k s, d.pairClockAt s}) := by
  unfold tilt
  congr 1
  ext
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

theorem k_mem_base (d : PressureData) (s : ℝ) : taylorAt d.k s ∈ base d s :=
  subset_adjoin ℂ _ (Set.mem_insert _ _)

theorem clock_mem_base (d : PressureData) (s : ℝ) : d.pairClockAt s ∈ base d s :=
  subset_adjoin ℂ _ (by simp)

theorem base_le_tilt (d : PressureData) (s : ℝ) : base d s ≤ tilt d s := by
  rw [tilt_eq]
  exact adjoin.mono _ _ _ (Set.subset_insert _ _)

theorem x_mem_tilt (d : PressureData) (s : ℝ) : taylorAt d.x s ∈ tilt d s := by
  rw [tilt_eq]
  exact subset_adjoin ℂ _ (Set.mem_insert _ _)

theorem tilt_le_point (d : PressureData) (s : ℝ) : tilt d s ≤ pointField d s := by
  apply adjoin.mono
  simp [points, coordinates, Set.insert_subset_iff]

theorem trdeg_base (hn : d.profiles.n ≠ 0)
    (hk : Transcendental (d.pairClockField s) (taylorAt d.k s)) :
    Algebra.trdeg ℂ (base d s) = 2 := by
  unfold PressureData.pairClockField at hk
  rw [base, trdeg_insert hk, trdeg_one (pairClock_transcendental hn s)]
  norm_num

theorem trdeg_tilt (hn : d.profiles.n ≠ 0)
    (hk : Transcendental (d.pairClockField s) (taylorAt d.k s))
    (hx : Transcendental (base d s) (taylorAt d.x s)) :
    Algebra.trdeg ℂ (tilt d s) = 3 := by
  have hb := trdeg_base hn hk
  unfold base at hx hb
  rw [tilt_eq, trdeg_insert hx, hb]
  norm_num

theorem pairState_le {E : IntermediateField ℂ ℂ⸨X⸩} (h : points d s ⊆ E)
    (hd : ∀ y ∈ E, derivative ℂ y ∈ E) : d.pairStateField s ≤ E := by
  apply adjoin_le_iff.mpr
  rintro _ (rfl | ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
  · exact h (Set.mem_insert _ _)
  all_goals exact series_mem hd (h (by simp [points, coordinates])) a

theorem point_le_state (d : PressureData) (s : ℝ) : pointField d s ≤ d.pairStateField s := by
  apply adjoin.mono
  apply Set.insert_subset_insert
  simp only [coordinates, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨.inl (.inl (.inl ⟨0, series_zero _ _⟩)), .inl (.inl (.inr ⟨0, series_zero _ _⟩)),
    .inl (.inr ⟨0, series_zero _ _⟩), .inr ⟨0, series_zero _ _⟩⟩

theorem pairState_D_mem (d : PressureData) (s : ℝ) :
    ∀ y ∈ d.pairStateField s, derivative ℂ y ∈ d.pairStateField s := by
  unfold PressureData.pairStateField
  apply laurentD.adjoin_mem le_rfl (D_C_mem _)
  rintro _ (rfl | ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
  · rw [pairClock_D]
    exact mul_mem (C_mem _ _) (subset_adjoin ℂ _ (Set.mem_insert _ _))
  · exact subset_adjoin ℂ _ (.inr (.inl (.inl (.inl ⟨a+1, series_succ _ _ _⟩))))
  · exact subset_adjoin ℂ _ (.inr (.inl (.inl (.inr ⟨a+1, series_succ _ _ _⟩))))
  · exact subset_adjoin ℂ _ (.inr (.inl (.inr ⟨a+1, series_succ _ _ _⟩)))
  · exact subset_adjoin ℂ _ (.inr (.inr ⟨a+1, series_succ _ _ _⟩))

/-- The rate projection transfers across the finite clock change. -/
theorem point_rates (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (h : TaylorRowsThrough d s 2) (ha : d.ActiveThroughAt s 2) :
    RatesOver d s (pointField d s) := by
  have he := pilot_equations hr hs (pilot_of_active hc hs (by decide) ha) le_rfl h
  have hrates := rate_projection hr hs h he ((Set.subset_insert _ _).trans (subset_adjoin ℂ _))
    (early_clock hr hc hs (Set.mem_insert _ _))
  obtain ⟨p, b, hw, _, hp⟩ := reduced hc hs ha
  have hsub : ∀ y ∈ adjoin ℂ (insert (d.clockAt s) (coordinates d s)),
      IsAlgebraic (pointField d s) y := by
    apply algebraic_adjoin_le
    rintro _ (rfl | hy)
    · apply IsAlgebraic.of_pow (Int.natAbs_pos.mpr hw.1)
      rw [← hp]
      exact algebraic_of_mem (pow_mem (subset_adjoin ℂ _ (Set.mem_insert _ _)) _)
    · exact algebraic_of_mem (subset_adjoin ℂ _ (.inr hy))
  intro hg
  exact ⟨algebraic_descend hsub (hrates hg).1, algebraic_descend hsub (hrates hg).2⟩

theorem point_derivatives (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s 2)
    (hR : RatesOver d s (pointField d s)) :
    ∀ y ∈ points d s, IsAlgebraic (pointField d s) (derivative ℂ y) := by
  rintro _ (rfl | hy)
  · rw [pairClock_D]
    exact algebraic_of_mem (mul_mem (C_mem _ _) (subset_adjoin ℂ _ (Set.mem_insert _ _)))
  · exact mem_algebraicClosure_iff.mp (D_coordinates hr hs h
      ((Set.subset_insert _ _).trans (subset_adjoin ℂ _)) hR _ hy)

theorem point_jet_eq (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s 2)
    (hR : RatesOver d s (pointField d s)) :
    d.pairStateField s = adjoin ℂ (points d s ∪ derivative ℂ '' points d s) := by
  obtain ⟨hd, _⟩ := finite_differential_adjoin laurentD D_const (point_derivatives hr hs h hR)
  have hp : points d s ⊆ d.pairStateField s := (subset_adjoin ℂ _).trans (point_le_state d s)
  refine le_antisymm (pairState_le (Set.subset_union_left.trans (subset_adjoin ℂ _)) hd)
    (adjoin_le_iff.mpr (Set.union_subset hp ?_))
  rintro _ ⟨y, hy, rfl⟩
  exact pairState_D_mem d s y (hp hy)

/-- This is finite dimensional over any indicated subfield over which the
five coordinates are algebraic. The result covers *all* derivative orders. -/
theorem finite_state (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s 2)
    (hR : RatesOver d s (pointField d s)) {A : IntermediateField ℂ ℂ⸨X⸩}
    (hle : A ≤ pointField d s) (halg : ∀ y ∈ points d s, IsAlgebraic A y) :
    ∃ h : A ≤ d.pairStateField s, FiniteDimensional A (extendScalars h) := by
  have hD := point_derivatives hr hs h hR
  have he := point_jet_eq hr hs h hR
  have hle' := hle.trans (point_le_state d s)
  rw [he] at hle' ⊢
  have hfin : (points d s ∪ derivative ℂ '' points d s).Finite := by
    have hp : (points d s).Finite := by simp [points, coordinates]
    exact hp.union (hp.image _)
  let _ := hfin.to_subtype
  refine ⟨hle', finite_adjoin hle' ?_⟩
  rintro y (hy | ⟨z, hz, rfl⟩)
  · exact halg y hy
  · exact algebraic_descend (algebraic_adjoin_le halg) (hD _ hz)

end

end QS.IndependentClock
