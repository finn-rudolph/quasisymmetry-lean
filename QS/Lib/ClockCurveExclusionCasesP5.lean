module

public import QS.Lib.ClockCurveExclusionCases
import Mathlib.Tactic.NormNum

/-! At order five the bounded spin of ratio 3/4 survives. The profile
difference Δ separates it from each of the other local types. -/

@[expose] public section

namespace QS.ClockCurve.Curve

variable (u : Curve)

def Half5 := u.Signature 0 (1/12) ∧ u.NoEarly

def Matched5 := u.Signature (-1/2) (1/6) ∧ ¬ u.present 1 1 ∧ ¬ u.present 3 3

def Calm5 := u.Signature (-1/4) (1/16) ∧ ¬ u.present 1 1 ∧ ¬ u.present 2 2

def SmallType5 := u.SmallType ∨ u.Signature (-1/4) (1/16)

theorem SmallType5.no_ordinary {u : Curve} (h : u.SmallType5) (ht : u.OrdinaryTable) : False := by
  rcases h with h | ⟨_, _, hδ, hc⟩
  · exact h.no_ordinary ht
  rcases ht.2.2 with ⟨hd, hh⟩ | ⟨hd, hh⟩ | ⟨hd, hh⟩ | ⟨hd, hh⟩ <;>
    norm_num [hd, hδ, hc] at hh

theorem SmallType5.no_full {u : Curve} (h : u.SmallType5) {r L : ℂ} (hf : u.Coeff r L) :
    False := by
  rcases h with h | ⟨hh, h₂, hδ, hc⟩
  · exact h.no_full hf
  have hq := hf.profile
  norm_num [g, hh, h₂, hδ, hc] at hq

def LocalType5 {u : Curve} (v : EndPlace u) :=
  (u.Half5 ∧ BoundedAt v (1/2)) ∨ (u.Matched5 ∧ BoundedAt v 0) ∨
  (u.Calm5 ∧ BoundedAt v (1/4)) ∨ u.Slow ∨ ∃ r L, FullAt v r L

theorem classification5 (h : ∀ v : EndPlace u, LocalType5 v) :
    (u.Half5 ∧ ∀ v : EndPlace u, BoundedAt v (1/2)) ∨
    (u.Matched5 ∧ ∀ v : EndPlace u, BoundedAt v 0) ∨
    (u.Calm5 ∧ ∀ v : EndPlace u, BoundedAt v (1/4)) ∨ u.Slow ∨ u.Full := by
  by_cases ha : u.Half5
  · refine .inl ⟨ha, fun v => ?_⟩
    rcases h v with ⟨_, he⟩ | ⟨hm, _⟩ | ⟨hc, _⟩ | hs | ⟨_, _, hf⟩
    · exact he
    · have hq := ha.1.2.2.1.symm.trans hm.1.2.2.1
      norm_num at hq
    · have hq := ha.1.2.2.1.symm.trans hc.1.2.2.1
      norm_num at hq
    · have hq := ha.1.2.2.1.symm.trans hs.1.2.2.1
      norm_num at hq
    · exact ((show u.SmallType from .inl ha.1).no_full hf.toCoeff).elim
  by_cases hm : u.Matched5
  · refine .inr (.inl ⟨hm, fun v => ?_⟩)
    rcases h v with ⟨ha', _⟩ | ⟨_, he⟩ | ⟨hc, _⟩ | hs | ⟨_, _, hf⟩
    · exact (ha ha').elim
    · exact he
    · have hq := hm.1.2.2.1.symm.trans hc.1.2.2.1
      norm_num at hq
    · have hq := hm.1.2.2.1.symm.trans hs.1.2.2.1
      norm_num at hq
    · exact ((show u.SmallType from .inr (.inr hm.1)).no_full hf.toCoeff).elim
  by_cases hc : u.Calm5
  · refine .inr (.inr (.inl ⟨hc, fun v => ?_⟩))
    rcases h v with ⟨ha', _⟩ | ⟨hm', _⟩ | ⟨_, he⟩ | hs | ⟨_, _, hf⟩
    · exact (ha ha').elim
    · exact (hm hm').elim
    · exact he
    · have hq := hc.1.2.2.1.symm.trans hs.1.2.2.1
      norm_num at hq
    · exact ((show u.SmallType5 from .inr hc.1).no_full hf.toCoeff).elim
  refine .inr (.inr (.inr ?_))
  by_cases hs : u.Slow
  · exact .inl hs
  right
  intro v
  exact ((((h v).resolve_left (fun h' => ha h'.1)).resolve_left
    (fun h' => hm h'.1)).resolve_left (fun h' => hc h'.1)).resolve_left hs

end QS.ClockCurve.Curve
