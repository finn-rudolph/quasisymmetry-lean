module

public import QS.Proofs.IndependentClockDimensionZero
public import QS.Proofs.IndependentClockDimensionTilt
import QS.Lib.ActiveClockFieldTilt

/-! Reduction to three comparisons. The two-coordinate field and the one with free tilt are kept
distinct throughout. -/

@[expose] public section

namespace QS.IndependentClock

open Pressure TaylorField ActiveClock IntermediateField LaurentSeries

noncomputable section

def normField (d : PressureData) (s : ℝ) :=
  adjoin ℂ {taylorAt d.Gc s, taylorAt d.k s, d.pairClockAt s}

/-- With the norm transcendental, its pole must bound the number of
independent coordinates. Only x and p need to be controlled. -/
def NormBound (d : PressureData) (s : ℝ) : Prop :=
  Transcendental (base d s) (taylorAt d.Gc s) →
    IsAlgebraic (normField d s) (taylorAt d.x s) ∧
    IsAlgebraic (normField d s) (taylorAt d.pD s)

/-- With the norm algebraic, exclude the free conic and independent tilt. -/
def ConicBound (d : PressureData) (s : ℝ) : Prop :=
  IsAlgebraic (base d s) (taylorAt d.Gc s) →
    Transcendental (base d s) (taylorAt d.x s) →
      IsAlgebraic (tilt d s) (taylorAt d.pD s)

/-- A separate real comparison is needed when the tilt is algebraic.
Algebraicity of the norm here would already follow from a p-pole exclusion. -/
def ThirdBound (d : PressureData) (s : ℝ) : Prop :=
  Transcendental (base d s) (taylorAt d.Gc s) →
    IsAlgebraic (base d s) (taylorAt d.x s) →
      Transcendental (tilt d s) (taylorAt d.pD s) → False

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

theorem torsion_of_p (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s 2)
    (hx : IsAlgebraic (base d s) (taylorAt d.x s))
    (hp : IsAlgebraic (tilt d s) (taylorAt d.pD s)) :
    IsAlgebraic (tilt d s) (taylorAt d.Yc s) := by
  obtain ⟨a, ha, b, hb, he⟩ := torsion_affine hr hs h hx
  rw [he]
  exact ((algebraic_of_mem ha).mul hp).add (algebraic_of_mem hb)

theorem algebraic_tilt_case (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s 2)
    (ht : ThirdBound d s) (hx : IsAlgebraic (base d s) (taylorAt d.x s)) :
    IsAlgebraic (base d s) (taylorAt d.pD s) ∧ IsAlgebraic (base d s) (taylorAt d.Yc s) := by
  have hp : IsAlgebraic (base d s) (taylorAt d.pD s) := by
    by_cases hg : IsAlgebraic (base d s) (taylorAt d.Gc s)
    · exact p_of_algebraic_norm hr hs h hx hg
    · exact algebraic_descend (tilt_algebraic hx) (by_contra (ht hg hx))
  exact ⟨hp, algebraic_descend (tilt_algebraic hx) (torsion_of_p hr hs h hx
    (algebraic_mono (base_le_tilt d s) hp))⟩

theorem free_tilt_case (hr : d.RegularOn J) (hs : s ∈ J)
    (hn : NormBound d s) (hc : ConicBound d s) (hx : Transcendental (base d s) (taylorAt d.x s)) :
    IsAlgebraic (tilt d s) (taylorAt d.pD s) ∧ IsAlgebraic (tilt d s) (taylorAt d.Yc s) := by
  have hb : IsAlgebraic (tilt d s) (taylorAt d.Gc s) ∧
      IsAlgebraic (tilt d s) (taylorAt d.pD s) := by
    by_cases hg : IsAlgebraic (base d s) (taylorAt d.Gc s)
    · exact ⟨algebraic_mono (base_le_tilt d s) hg, hc hg hx⟩
    obtain ⟨hxg, hp⟩ := hn hg
    have he : IsAlgebraic (tilt d s) (taylorAt d.Gc s) := by
      rw [tilt_eq]
      exact algebraic_exchange hx hxg
    refine ⟨he, algebraic_descend ?_ hp⟩
    apply algebraic_adjoin_le
    rintro _ (rfl | hy)
    · exact he
    · exact algebraic_of_mem (base_le_tilt d s (subset_adjoin ℂ _ hy))
  refine ⟨hb.2, IsAlgebraic.of_pow (by decide : 0 < 2) ?_⟩
  have hh := hb.1.sub (hb.2.pow 2)
  rwa [Gc_eq hr hs, add_sub_cancel_left] at hh

theorem finite_base (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s 2)
    (hR : RatesOver d s (pointField d s)) (ht : ThirdBound d s)
    (hx : IsAlgebraic (base d s) (taylorAt d.x s)) :
    ∃ h : base d s ≤ d.pairStateField s, FiniteDimensional (base d s) (extendScalars h) := by
  obtain ⟨hp, hy⟩ := algebraic_tilt_case hr hs h ht hx
  apply finite_state hr hs h hR ((base_le_tilt d s).trans (tilt_le_point d s))
  rintro _ (rfl | rfl | rfl | rfl | hz)
  · exact algebraic_of_mem (clock_mem_base d s)
  · exact algebraic_of_mem (k_mem_base d s)
  · exact hx
  · exact hp
  · rwa [Set.mem_singleton_iff.mp hz]

theorem finite_tilt (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s 2)
    (hR : RatesOver d s (pointField d s)) (hn : NormBound d s) (hc : ConicBound d s)
    (hx : Transcendental (base d s) (taylorAt d.x s)) :
    ∃ h : tilt d s ≤ d.pairStateField s, FiniteDimensional (tilt d s) (extendScalars h) := by
  obtain ⟨hp, hy⟩ := free_tilt_case hr hs hn hc hx
  apply finite_state hr hs h hR (tilt_le_point d s)
  rintro _ (rfl | rfl | rfl | rfl | hz)
  · exact algebraic_of_mem (base_le_tilt d s (clock_mem_base d s))
  · exact algebraic_of_mem (base_le_tilt d s (k_mem_base d s))
  · exact algebraic_of_mem (x_mem_tilt d s)
  · exact hp
  · rwa [Set.mem_singleton_iff.mp hz]

end

end QS.IndependentClock
