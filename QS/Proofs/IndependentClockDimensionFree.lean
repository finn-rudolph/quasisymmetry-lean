module

public import QS.Proofs.IndependentClockDimensionData
public import QS.Lib.IndependentClockDimensionSetup
import QS.Lib.ActiveClockFieldTilt

/-! Two choices of a conic field. Before the offset calculation, leave
the tilt free. Once the norm depends only on k, leave the clock free. -/

@[expose] public section

namespace QS.IndependentClock

open Pressure TaylorField ActiveClock ActiveClock.Polar IntermediateField LaurentSeries

noncomputable section

theorem real_C (c : ℝ) : algebraMap ℝ ℂ⸨X⸩ c = HahnSeries.C (algebraMap ℝ ℂ c) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

theorem real_D (c : ℝ) : laurentD.intDeriv (algebraMap ℝ ℂ⸨X⸩ c) = 0 := by
  change derivative ℂ (algebraMap ℝ ℂ⸨X⸩ c) = 0
  rw [real_C, ← algebraMap_C, D_const]

def reals (A : IntermediateField ℂ ℂ⸨X⸩) : IntermediateField ℝ ℂ⸨X⸩ :=
  A.toSubfield.toIntermediateField fun c => by rw [real_C]; exact C_mem A _

def fiber (A : IntermediateField ℂ ℂ⸨X⸩) (p y : ℂ⸨X⸩) :=
  adjoin ℂ (insert y (insert p (A : Set ℂ⸨X⸩)))

theorem fiber_eq (A : IntermediateField ℂ ℂ⸨X⸩) (p y : ℂ⸨X⸩) :
    reals (fiber A p y) = Conic.field (reals A) p y := by
  let R := Conic.field (reals A) p y
  apply le_antisymm
  · intro t ht
    change t ∈ adjoin ℂ (insert y (insert p (A : Set ℂ⸨X⸩))) at ht
    induction ht using IntermediateField.adjoin_induction with
    | mem => exact subset_adjoin ℝ _ ‹_›
    | algebraMap c => exact subset_adjoin ℝ _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (A.algebraMap_mem c)))
    | add _ _ _ _ h₁ h₂ => exact R.add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact R.mul_mem h₁ h₂
    | inv _ _ h => exact R.inv_mem h
  exact adjoin_le_iff.mpr fun _ ht => subset_adjoin ℂ _ ht

theorem fiber_trans {A L : IntermediateField ℂ ℂ⸨X⸩} {p y z : ℂ⸨X⸩}
    (h : Conic.Free (reals A) (reals (fiber A p y)) p y)
    (ha : ∀ t ∈ A, IsAlgebraic L t) (hp : p ∈ L) (hz : Transcendental L z) :
    Transcendental (fiber A p y) z := by
  have he : ∀ t ∈ fiber A p y, IsAlgebraic L t :=
    h.algebraic (L := reals L) ha (algebraic_of_mem (E := reals L) hp)
  exact fun hh => hz (algebraic_descend he hh)

def plane (d : PressureData) (s : ℝ) := adjoin ℂ {taylorAt d.x s, taylorAt d.k s}

structure FreeTest (d : PressureData) (J : Set ℝ) (s : ℝ) : Prop extends Chart d J s where
  hg : IsAlgebraic (base d s) (taylorAt d.Gc s)
  hx : Transcendental (base d s) (taylorAt d.x s)
  hp : Transcendental (tilt d s) (taylorAt d.pD s)

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

theorem base_le_norm (d : PressureData) (s : ℝ) : base d s ≤ normField d s :=
  adjoin.mono _ _ _ (Set.subset_insert _ _)

theorem norm_mem (d : PressureData) (s : ℝ) : taylorAt d.Gc s ∈ normField d s :=
  subset_adjoin ℂ _ (Set.mem_insert _ _)

theorem plane_le_tilt (d : PressureData) (s : ℝ) : plane d s ≤ tilt d s := by
  rw [tilt_eq]
  apply adjoin.mono
  simp [Set.insert_subset_iff]

theorem k_plane (d : PressureData) (s : ℝ) : taylorAt d.k s ∈ plane d s :=
  subset_adjoin ℂ _ (by simp)

theorem x_plane (d : PressureData) (s : ℝ) : taylorAt d.x s ∈ plane d s :=
  subset_adjoin ℂ _ (Set.mem_insert _ _)

namespace FreeTest

variable (h : FreeTest d J s)
include h

theorem alg : ∀ t ∈ normField d s, IsAlgebraic (base d s) t := by
  apply algebraic_adjoin_le
  rintro _ (rfl | ht)
  · exact h.hg
  exact algebraic_of_mem (subset_adjoin ℂ _ ht)

theorem conic {A : IntermediateField ℂ ℂ⸨X⸩}
    (ha : ∀ t ∈ A, IsAlgebraic (tilt d s) t) (hm : taylorAt d.Gc s ∈ A) :
    Conic.Free (reals A) (reals (fiber A (taylorAt d.pD s) (taylorAt d.Yc s)))
      (taylorAt d.pD s) (taylorAt d.Yc s) := by
  rw [Gc_eq h.regular h.center] at hm
  refine ⟨fiber_eq _ _ _,fun he => h.hp (algebraic_descend ha he),hm,?_⟩
  rw [← Gc_eq h.regular h.center]
  exact h.norm_ne

theorem norm_conic :
    Conic.Free (reals (normField d s))
      (reals (fiber (normField d s) (taylorAt d.pD s) (taylorAt d.Yc s)))
      (taylorAt d.pD s) (taylorAt d.Yc s) :=
  h.conic (fun t ht => algebraic_mono (base_le_tilt d s) (h.alg t ht)) (norm_mem d s)

theorem tilt_trans :
    Transcendental (fiber (normField d s) (taylorAt d.pD s) (taylorAt d.Yc s))
      (taylorAt d.x s) := by
  let L := adjoin ℂ (insert (taylorAt d.pD s) {taylorAt d.k s, d.pairClockAt s})
  have hl : base d s ≤ L := adjoin.mono _ _ _ (Set.subset_insert _ _)
  refine fiber_trans h.norm_conic (L := L) (fun t ht => algebraic_mono hl (h.alg t ht))
    (subset_adjoin ℂ _ (Set.mem_insert _ _)) ?_
  intro he
  apply h.hp
  rw [tilt_eq]
  exact algebraic_exchange h.hx he

omit h in
theorem swap_pair {F K : Type*} [Field F] [Field K] [Algebra F K] {k z : K}
    (hz : Transcendental F z) (hk : Transcendental (adjoin F {z}) k) :
    Transcendental (adjoin F {k}) z := by
  have hz' : Transcendental (adjoin F (∅ : Set K)) z := by
    rw [adjoin_empty]
    intro he
    exact hz (isIntegral_trans _ he.isIntegral).isAlgebraic
  intro he
  have he' : IsAlgebraic (adjoin F (insert k (∅ : Set K))) z := by
    rw [show insert k (∅ : Set K) = {k} by ext; simp]
    exact he
  have ht := algebraic_exchange hz' he'
  rw [show insert z (∅ : Set K) = {z} by ext; simp] at ht
  exact hk ht

theorem clock_plane : Transcendental (plane d s) (d.pairClockAt s) := by
  have hk : Transcendental (adjoin ℂ {taylorAt d.k s}) (d.pairClockAt s) :=
    swap_pair (pairClock_transcendental h.regular.transverse s) h.independent
  intro he
  have hx := algebraic_exchange (x := taylorAt d.x s) hk he
  apply h.hx
  rwa [base, Set.pair_comm]

theorem clock_trans (hm : taylorAt d.Gc s ∈ plane d s) :
    Transcendental (fiber (plane d s) (taylorAt d.pD s) (taylorAt d.Yc s))
      (d.pairClockAt s) := by
  let L := adjoin ℂ (insert (taylorAt d.pD s) {taylorAt d.x s, taylorAt d.k s})
  have hl : plane d s ≤ L := adjoin.mono _ _ _ (Set.subset_insert _ _)
  have hf := h.conic (fun t ht => algebraic_of_mem (plane_le_tilt d s ht)) hm
  refine fiber_trans hf (L := L) (fun _ ht => algebraic_of_mem (hl ht))
    (subset_adjoin ℂ _ (Set.mem_insert _ _)) ?_
  intro he
  have hp := algebraic_exchange h.clock_plane he
  apply h.hp
  exact algebraic_mono (adjoin_le_iff.mpr
    (Set.insert_subset (base_le_tilt d s (clock_mem_base d s))
      ((subset_adjoin ℂ _).trans (plane_le_tilt d s)))) hp

end FreeTest
end
end QS.IndependentClock
