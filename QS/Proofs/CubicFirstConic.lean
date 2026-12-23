module

public import QS.Statements.CubicFirstConic
public import QS.Statements.CubicPairConic
public import QS.Statements.ThirdSpeedExclusion
public import QS.Statements.ActiveClockField
public import QS.Statements.ParticularAlgebraicity
import QS.Lib.ClockConicWave
import QS.Lib.ActiveClockFieldActivity
import QS.Lib.PressureRowModelVars
import QS.Proofs.CubicFirstExclusionArc
import QS.Proofs.CubicFirstExclusionTaylor
import QS.Proofs.ActiveClockField
import QS.Proofs.ParticularAlgebraicity
import QS.Proofs.PressureRows
import QS.Proofs.CubicPairConic
import QS.Proofs.ThirdSpeedExclusion
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.NormNum

/-! A first cubic forces motion. On the subarc from `ParticularAlgebraicity` we can use
`CubicPairConic`. Then `ThirdSpeedExclusion` removes the type 4/3 alternative. Inactivity of
(3,3) propagates to the whole original arc by constancy of its amplitude. -/

namespace QS

open Pressure ClockCurve PressureRowModel

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

private theorem first_cubic_moves (h24 : ActiveClockField) (hr : d.RegularOn J)
    (hc : d.CompatibleOn J) (hs : s ∈ J) (h5 : P5 d J) (ha : d.ActiveThroughAt s 3) :
    d.MovesOn J := by
  obtain ⟨i, hi, hne⟩ := (h24 d J hr hc s hs 3 (by decide) (by decide)
    (h5.taylorRowsThrough hr hs) ha).1
  by_contra hm
  have he : Filter.EventuallyEq (nhds s) d.k (fun _ => d.k s) :=
    Filter.eventually_of_mem (hr.isOpen.mem_nhds hs) fun t ht =>
      by_contra fun h => hm ⟨t, ht, s, hs, h⟩
  apply hne
  rw [he.iteratedDeriv_eq i, iteratedDeriv_const]
  simp [hi.ne']

public theorem CubicFirstConic.of_companions (h20 : ParticularAlgebraicity)
    (h24 : ActiveClockField) (h25 : CubicPairConic) (h26 : ThirdSpeedExclusion)
    (h19 : ∀ (d : PressureData) (J : Set ℝ), d.RegularOn J → HasIncrementsOn d J) :
    CubicFirstConic := by
  intro d J hne hj hr hc hp h5 hn
  have act (s : ℝ) (hs : s ∈ J) : d.ActiveThroughAt s 3 := by
    rcases cubic_active hj hr hp hn hs with h | h
    · exact ⟨3, 1, le_rfl, slot_three_one, h⟩
    · exact ⟨3, 3, le_rfl, slot_three_three, h⟩
  obtain ⟨s, hs⟩ := hne
  have hm := first_cubic_moves h24 hr hc hs h5 (act s hs)
  have ht := h5.cubic_trig (h19 d J hr) hr ⟨s,hs⟩ hj
  obtain ⟨S, hS, ⟨t, ht⟩, ho, hjS, hd, hg, ha, halg⟩ :=
    (h20 d J hj hr hm hp h5.1 ht).2
  obtain ⟨j, m, hj3, hslot, hact⟩ := act t (hS ht)
  have hnS : ¬d.ParticularThrough S 3 := by
    intro he
    obtain ⟨ha', hb'⟩ := he j m hj3 hslot t ht
    simp [TransportPairs.ActiveAt, ha', hb'] at hact
  have hrS := hr.mono hS ho
  obtain ⟨a, A, w, l₀, U, V, ha', hcon, hw, hv⟩ :=
    h25 d S ⟨t,ht⟩ hjS hrS (hc.mono hS) ha hd hg halg (hp.mono hS) (h5.mono hS) hnS
  rcases ha' with rfl | rfl
  · have hz : d.modes.AbsentOn S 3 3 := by
      rcases hw.2 with ⟨h, _⟩ | ⟨_, _, _, h⟩ | ⟨h, _⟩
      · norm_num at h
      · exact h
      · norm_num at h
    refine ⟨PressureData.absentOn_of_inactive hr hj (hS ht) (by decide) slot_three_three
      (fun h => active_not_absent ht h hz), S, hS, ⟨t,ht⟩, ho, hjS, hd, A, w, l₀, U, V, hcon, hw, hv⟩
  · have h₂ := (ActiveClock.active_support hc (hS ht) (hj3.trans (by decide)) hslot hact).1
    exact (h26 d S ⟨t,ht⟩ hjS hrS h₂ A w l₀ U V hcon hw hv (h5.mono hS)).elim

public theorem CubicFirstConic.proof : CubicFirstConic :=
  CubicFirstConic.of_companions ParticularAlgebraicity.proof ActiveClockField.proof
    CubicPairConic.proof ThirdSpeedExclusion.proof PressureRows.proof.2

end QS
