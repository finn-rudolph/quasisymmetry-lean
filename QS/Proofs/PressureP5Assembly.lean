module

public import QS.Statements.PressureP5Rigidity
public import QS.Statements.ParticularConics
public import QS.Statements.HalfSpeedTest
public import QS.Statements.CubicFirstConic
public import QS.Proofs.PressureP5Early
import QS.Lib.ConicType
import QS.Lib.PressureRowModelVars
import QS.Lib.PressureSubarc
import QS.Proofs.QuarticRigidityConstant

/-! Assembly of `PressureP5Rigidity`. The early and particular conics are
on J. A first cubic gives only a subarc, so keep Π on J and specialize it
to the subarc with the same data and the same representation as `HalfSpeedTest`. -/

namespace QS.PressureP5Rigidity

open Pressure PressureRowModel

variable {d : PressureData} {J : Set ℝ}

/-- The half-speed test works equally on a first cubic's subarc
or on the whole particular interval with both wave coefficients zero. -/
private theorem exclude_half (slots : ConicFifthSlots) (half : HalfSpeedTest)
    (reg : d.RegularOn J) (compat : d.CompatibleOn J) (h : P5 d J) (tests : Pressure.Pi d J)
    {S : Set ℝ} (sub : S ⊆ J) (ne : S.Nonempty) (op : IsOpen S) (conn : IsPreconnected S)
    {A ω l₀ U V : ℝ} (conic : d.HasConicOn S 2 A ω l₀)
    (wave : d.HasLowerWaveOn S 2 A ω U V) : False := by
  have r := reg.mono sub op
  have c := compat.mono sub
  have rows := h.mono sub
  obtain ⟨t, _⟩ := slots d S ne conn r c rows 2 A ω l₀ U V conic wave
  have hz := (tests S sub ne conn r 2 A ω l₀ U V conic wave t).2 rfl
  exact half d S ne conn r c rows A ω l₀ U V conic wave t hz

/-- `CubicFirstConic` combines `CubicPairConic` and `ThirdSpeedExclusion`.
Only the type 2 subarc is needed from its conclusion. -/
private theorem particularThroughThree (slots : ConicFifthSlots) (half : HalfSpeedTest)
    (cubic : CubicFirstConic) (ne : J.Nonempty) (conn : IsPreconnected J)
    (reg : d.RegularOn J) (compat : d.CompatibleOn J) (h : P5 d J) (tests : Pressure.Pi d J)
    (low : d.ParticularThrough J 2) : d.ParticularThrough J 3 := by
  by_contra active
  obtain ⟨_, S, sub, sne, op, sc, _, A, ω, l₀, U, V, hc, wave, _⟩ :=
    cubic d J ne conn reg compat low h active
  have conic := PressureData.hasConicOn_iff.mpr ⟨Or.inr rfl, hc⟩
  exact exclude_half slots half reg compat h tests sub sne op sc conic wave

/-- Both possible geometries of `ParticularConics` permit the zero wave. -/
private theorem zero_wave (part : d.ParticularThrough J 3) {a A ω : ℝ}
    (ha : a = 1 ∨ a = 2) : d.HasLowerWaveOn J a A ω 0 0 := by
  have h22 := part 2 2 (by decide) slot_two_two
  have h31 := part 3 1 le_rfl slot_three_one
  have h33 := part 3 3 le_rfl slot_three_three
  refine ⟨part 1 1 (by decide) slot_one_one, ?_⟩
  rcases ha with h | h
  · exact Or.inl ⟨h, fun l hl => by simpa using h22 l hl, h31, h33⟩
  · exact Or.inr (Or.inl ⟨h, h22, fun l hl => by simpa using h31 l hl, h33⟩)

/-- Test both moving alternatives on the original smooth interval. -/
private theorem fixed_curvature (slots : ConicFifthSlots) (full : FullSpeedTest)
    (half : HalfSpeedTest) (conics : ParticularConics) (ne : J.Nonempty)
    (conn : IsPreconnected J) (reg : d.RegularOn J) (compat : d.CompatibleOn J)
    (h : P5 d J) (tests : Pressure.Pi d J) (part : d.ParticularThrough J 3) :
    ¬d.MovesOn J := by
  intro moving
  obtain ⟨a, A, ω, l₀, conic⟩ := conics d J conn reg moving part h
  have wave := zero_wave (A := A) (ω := ω) part conic.1
  rcases conic.1 with h1 | h2
  · subst a
    exact exclude_full slots full ne conn reg compat h tests conic wave
  · subst a
    exact exclude_half slots half reg compat h tests Set.Subset.rfl ne reg.isOpen conn conic wave

/-- Deleting degree four changes neither P5 nor the geometry. -/
private theorem constant_of_fixed (ne : J.Nonempty) (conn : IsPreconnected J)
    (reg : d.RegularOn J) (h : P5 d J) (part : d.ParticularThrough J 3)
    (fixed : ¬d.MovesOn J) : d.ConstantOn J := by
  obtain ⟨t, ht⟩ := ne
  have hk : Quartic.FixedK (d.without 4) J (d.k t) :=
    ⟨Quartic.regular_without reg, Quartic.particular_without part, (Quartic.lower_P5 d J).mp h,
      conn, ⟨t, ht⟩, fun s hs => by_contra fun hn => fixed ⟨s, hs, t, ht, hn⟩⟩
  exact hk.rigidity

/-- Local rigidity with E supplied separately. -/
public theorem of_particularThroughTwo (slots : ConicFifthSlots) (conics : ParticularConics)
    (full : FullSpeedTest) (half : HalfSpeedTest) (cubic : CubicFirstConic)
    (ne : J.Nonempty) (conn : IsPreconnected J) (reg : d.RegularOn J)
    (compat : d.CompatibleOn J) (h : P5 d J) (tests : Pressure.Pi d J)
    (low : d.ParticularThrough J 2) : d.ConstantOn J := by
  have part := particularThroughThree slots half cubic ne conn reg compat h tests low
  have fixed := fixed_curvature slots full half conics ne conn reg compat h tests part
  exact constant_of_fixed ne conn reg h part fixed

/-- `PressureP5Rigidity` from the preceding results, without assuming any conic in advance. -/
public theorem of_companions (slots : ConicFifthSlots) (conics : ParticularConics)
    (full : FullSpeedTest) (half : HalfSpeedTest) (clock : ActiveClockField)
    (pair : EarlyPairConic) (freq : ConicCubicFrequency) (cubic : CubicFirstConic)
    (indep : IndependentClockExclusion) : PressureP5Rigidity := by
  rintro d J ne conn reg compat ⟨h, tests⟩
  have low := particularThroughTwo clock indep pair freq slots full ne conn reg compat h tests
  exact of_particularThroughTwo slots conics full half cubic ne conn reg compat h tests low

end QS.PressureP5Rigidity
