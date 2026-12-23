module

public import QS.Proofs.PlaceMixtureJRows
import Mathlib.Tactic.LinearCombination

/-! The final spin test on the sinusoid. In the generic case the two
additional denominator guards follow from the speed relation alone. -/

public section

namespace QS.PressurePlace.LiftJet.Spin.Pull

open SpinEnd

theorem final_test : FinalTest := by
  intro F k x p Y t z h e r g a V M l hc
  have hp := parameters l
  have hq := take l l.q
  rcases hc with h|h
  · have hr : r = -1 := h.1
    subst r
    have H := h.2.2.2.2.2.1
    rcases mul_eq_zero.mp H with h₀|h₀
    · have hg : g = -1/2 := by linear_combination h₀/2
      subst g
      obtain ⟨q₂,q₁,q₀⟩ := exceptional_q hp h hq
      have hd := exceptional_det hp h (take l l.c) (take l l.m)
      exact Case1.reject (w := e 35*e 2) ⟨hp.nv,hp.nm,hp.v1,by simp⟩ ⟨q₂,q₁,q₀,hd⟩
    have hg : g*(4*V-1) = 2*V-1 := by linear_combination h₀
    obtain ⟨q₂,q₁,q₀⟩ := generic_q hp h hg hq
    have hd := generic_det hp h hg (take l l.c) (take l l.m)
    exact Case0.reject (w := e 35*e 2)
      ⟨hp.nv,hp.nm,hp.v1,fun _ => guards hg hp.ng⟩ ⟨q₂,q₁,q₀,hd⟩
  have hr := h.1
  have hg := h.2.1
  subst r g
  exact Case2.reject ⟨hp.nv,hp.nm,hp.v1,by simp⟩ (slow_q hp h hq)

end QS.PressurePlace.LiftJet.Spin.Pull
