module

public import QS.Statements.ActiveClockField
public import QS.Statements.IndependentClockExclusion
public import QS.Statements.EarlyPairConic
public import QS.Statements.ConicCubicFrequency
public import QS.Statements.ConicFifthSlots
public import QS.Statements.FullSpeedTest
import QS.Lib.ActiveClockFieldModes
import QS.Lib.ParticularConicExtend
import QS.Lib.PressureRowModelVars
import QS.Lib.PressureSubarc
import QS.Lib.ConicOrbit
import QS.Lib.ConicType
import QS.Proofs.QuarticRigidityPhases
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.IntervalCases

/-! The early-pair case. Apply `IndependentClockExclusion` and `EarlyPairConic` at each center of the
same smooth interval. Only the values of the two zero Taylor series are
needed to recognize the full-speed conic. -/

namespace QS.PressureP5Rigidity

open Pressure PressureRowModel

variable {d : PressureData} {J : Set ℝ}

/-- The rows through degree four hold to every order at each interior point. -/
private theorem rowsAt (h : P5 d J) (reg : d.RegularOn J) {s : ℝ} (hs : s ∈ J) :
    TaylorRowsThrough d s 3 := by
  refine ⟨ActiveClock.absent_at reg hs (fun l hl => sub_eq_zero.mpr (h.1.1 l hl)), ?_⟩
  intro m lo hi
  change m ≤ 4 at hi
  refine ⟨ActiveClock.absent_at reg hs ?_, fun i hlo hhi => ActiveClock.absent_at reg hs ?_⟩
  · intro l hl
    interval_cases m
    · exact (h.1.2 l hl).1
    · exact (h.1.2 l hl).2.2
    · exact (h.2 l hl).2.2
  · intro l hl
    interval_cases m <;> interval_cases i
    · exact (h.1.2 l hl).2.1
    · exact (h.2 l hl).1
    · exact (h.2 l hl).2.1

/-- The signed oscillator of an arbitrary tested pair. -/
private theorem spin {j m : ℕ} (reg : d.RegularOn J) (hj : j ≤ 4)
    (slot : TransportPairs.slot j m) :
    Quartic.Spin J (m * d.profiles.n) (d.modes.a j m) (d.modes.b j m) := by
  have osc := reg.modes j m hj slot
  intro l hl
  have ha := (osc.1.contDiffAt (reg.isOpen.mem_nhds hl)).differentiableAt (by simp)
  have hb := (osc.2.1.contDiffAt (reg.isOpen.mem_nhds hl)).differentiableAt (by simp)
  rw [← neg_mul, ← neg_mul, ← (osc.2.2 l hl).1, ← (osc.2.2 l hl).2]
  exact ⟨ha.hasDerivAt, hb.hasDerivAt⟩

private theorem active_everywhere (conn : IsPreconnected J) (reg : d.RegularOn J)
    (early : ¬d.ParticularThrough J 2) (s : ℝ) (hs : s ∈ J) : d.ActiveThroughAt s 2 := by
  by_contra inactive
  apply early
  intro j m hj slot
  exact PressureData.absentOn_of_inactive reg conn hs (hj.trans (by decide)) slot
    (fun h => inactive ⟨j, m, hj, slot, h⟩)

/-- The Taylor test of `ActiveClockField` prevents the degenerate oscillator at constant k. -/
private theorem moves (clock : ActiveClockField) (ne : J.Nonempty)
    (reg : d.RegularOn J) (compat : d.CompatibleOn J) (h : P5 d J)
    (act : ∀ s ∈ J, d.ActiveThroughAt s 2) : d.MovesOn J := by
  obtain ⟨s, hs⟩ := ne
  have rows := rowsAt h reg hs
  have p4 : TaylorRowsThrough d s 2 :=
    ⟨rows.1, fun m lo hi => rows.2 m lo (hi.trans (by decide))⟩
  obtain ⟨a, pos, ha⟩ := (clock d J reg compat s hs 2 le_rfl (by decide) p4 (act s hs)).1
  by_contra fixed
  have eq : Filter.EventuallyEq (nhds s) d.k (fun _ => d.k s) :=
    Filter.eventually_of_mem (reg.isOpen.mem_nhds hs) fun t ht =>
      by_contra fun hn => fixed ⟨t, ht, s, hs, hn⟩
  exact ha (by rw [eq.iteratedDeriv_eq a, iteratedDeriv_const, ite_eq_right pos.ne'])

/-- At every center `IndependentClockExclusion` gives dependence on the clock used by
`EarlyPairConic`. Read off just the constant coefficients of pD and Yc. -/
private theorem shifted_zero (indep : IndependentClockExclusion) (pair : EarlyPairConic)
    (reg : d.RegularOn J) (compat : d.CompatibleOn J) (h : P5 d J)
    (act : ∀ s ∈ J, d.ActiveThroughAt s 2) (s : ℝ) (hs : s ∈ J) :
    ¬d.modes.ActiveAt s 1 1 ∧ d.pD s = 0 ∧ d.Yc s = 0 := by
  have rows := rowsAt h reg hs
  have p4 : TaylorRowsThrough d s 2 :=
    ⟨rows.1, fun m lo hi => rows.2 m lo (hi.trans (by decide))⟩
  have c43 := (rows.2 4 (by decide) le_rfl).2 3 (by decide) (by decide)
  have dep := (indep d J reg compat s hs p4 c43 (act s hs)).2
  obtain ⟨inactive, _, hp, hy⟩ := pair d J reg compat s hs rows (act s hs) dep
  exact ⟨inactive, by_contra fun hn => ActiveClock.taylor_ne_zero hn hp,
    by_contra fun hn => ActiveClock.taylor_ne_zero hn hy⟩

open ParticularConic in
/-- Specialize the patch criterion of `ParticularConics` at b = 0. No analyticity
or restriction on the zero set of the curvature derivative is needed. -/
private theorem full_conic (conn : IsPreconnected J) (reg : d.RegularOn J)
    (ric : d.RiccatiOn J) (moving : d.MovesOn J)
    (zero : ∀ t ∈ J, d.pD t = 0 ∧ d.Yc t = 0) :
    ∃ A l₀, d.HasConicOn J 1 A d.profiles.n l₀ := by
  have hn : d.profiles.n = 1 * d.profiles.n := (one_mul _).symm
  have fits (s : ℝ) (hs : s ∈ J) : Fits d 1 d.profiles.n s := by
    apply patchFits (b := 0) reg (ratesOn_of_riccatiOn reg ric) reg.transverse hn
      (by simp) _ hs
    intro t ht
    simp [(zero t ht).1, (zero t ht).2]
  apply ParticularConic.extend reg conn moving (Or.inl rfl) reg.transverse hn
  intro U sub op connected motion
  have moving_point : ∃ t ∈ U, deriv d.k t ≠ 0 := by
    by_contra! fixed
    obtain ⟨s, hs, t, ht, hne⟩ := motion
    exact hne (op.is_const_of_deriv_eq_zero connected
      ((reg.curvature.mono sub).differentiableOn (by simp)) fixed hs ht)
  obtain ⟨t, ht, hd⟩ := moving_point
  exact ⟨t, ht, speed_ne reg reg.transverse (sub ht) hd,
    (reg.isOpen.eventually_mem (sub ht)).mono fits⟩

/-- The quadratic pair rotates with the conic. At type 1, the frequency
test of `ConicCubicFrequency` removes both cubic indices using the actual C₄₃ equation. -/
private theorem full_wave (freq : ConicCubicFrequency) (ne : J.Nonempty)
    (conn : IsPreconnected J) (reg : d.RegularOn J) (h : P5 d J)
    (absent : d.modes.AbsentOn J 1 1) {A l₀ : ℝ}
    (conic : d.HasConicOn J 1 A d.profiles.n l₀) :
    ∃ U V, d.HasLowerWaveOn J 1 A d.profiles.n U V := by
  have hc := (PressureData.hasConicOn_iff.mp conic).2
  have cubics := freq d J ne conn reg 1 A _ l₀ hc absent (fun hn => (hn rfl).elim)
    (fun l hl => (h.2 l hl).2.1)
  have orbit := Conic.orbit reg hc
  have frame : Quartic.Spin J (2 * d.profiles.n) (Conic.ξ d A) (Conic.η d d.profiles.n) :=
    orbit.spin
  have pair := spin reg (by decide) slot_two_two
  norm_num only [Nat.cast_ofNat] at pair
  obtain ⟨U, V, wave⟩ := frame.phases pair ne reg.isOpen conn orbit.nonzero
  exact ⟨U, V, absent, Or.inl ⟨rfl, wave, cubics.1 (by norm_num), cubics.2 rfl⟩⟩

/-- Apply `ConicFifthSlots` for existence at the same parameters as Π and `FullSpeedTest`. -/
public theorem exclude_full (slots : ConicFifthSlots) (full : FullSpeedTest)
    (ne : J.Nonempty) (conn : IsPreconnected J) (reg : d.RegularOn J)
    (compat : d.CompatibleOn J) (h : P5 d J) (tests : Pressure.Pi d J)
    {A ω l₀ U V : ℝ} (conic : d.HasConicOn J 1 A ω l₀)
    (wave : d.HasLowerWaveOn J 1 A ω U V) : False := by
  obtain ⟨t, _⟩ := slots d J ne conn reg compat h 1 A ω l₀ U V conic wave
  have hz := (tests J Set.Subset.rfl ne conn reg 1 A ω l₀ U V conic wave t).1 rfl
  exact (full d J ne conn reg compat h A ω l₀ U V conic wave t).elim
    (fun hn => hn hz.1) (fun hn => hn hz.2)

/-- E. Neither early transport pair can be active anywhere on J. -/
public theorem particularThroughTwo (clock : ActiveClockField) (indep : IndependentClockExclusion)
    (pair : EarlyPairConic) (freq : ConicCubicFrequency) (slots : ConicFifthSlots)
    (full : FullSpeedTest) (ne : J.Nonempty) (conn : IsPreconnected J)
    (reg : d.RegularOn J) (compat : d.CompatibleOn J) (h : P5 d J) (tests : Pressure.Pi d J) :
    d.ParticularThrough J 2 := by
  by_contra early
  have act := active_everywhere conn reg early
  have zero := shifted_zero indep pair reg compat h act
  have hm := moves clock ne reg compat h act
  obtain ⟨A, l₀, conic⟩ := full_conic conn reg h.1.1 hm (fun t ht => (zero t ht).2)
  obtain ⟨s, hs⟩ := ne
  have absent := PressureData.absentOn_of_inactive reg conn hs (by decide) slot_one_one
    (zero s hs).1
  obtain ⟨U, V, wave⟩ := full_wave freq ⟨s, hs⟩ conn reg h absent conic
  exact exclude_full slots full ⟨s, hs⟩ conn reg compat h tests conic wave

end QS.PressureP5Rigidity
