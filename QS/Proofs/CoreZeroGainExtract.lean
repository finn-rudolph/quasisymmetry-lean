module

public import QS.Proofs.CoreZeroGainLowerTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The three local pressure identities needed for the orbit estimates. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

def Fifth (j : ℕ) : Prop :=
  ∀ m, m+2 ≤ j → Modulo (r.I j) (Δ (r.d' j) m) (4*r.strain (r.u' j) m)

def Sixth (j : ℕ) : Prop :=
  r.Harmonic j → ∃ a b q, r.Symbol j a b q

theorem equations
    (f : ∀ j, 5 ≤ j → j ≤ 17 → r.Fifth j)
    (s : ∀ j, 5 ≤ j → j ≤ 17 → r.Sixth j)
    (t : ∀ j, 4 ≤ j → j ≤ 16 → r.Seventh j) : r.Pressure := by
  have test (j) (l : 5 ≤ j) (u : j ≤ 17) : r.Tested j := by
    cases j with
    | zero => omega
    | succ j => exact (t j (by omega) (by omega)).higher (by omega)
  refine ⟨?_,?_,?_,fun j l u h _ => (t j (by omega) u).lower h⟩
  · intro j l u m e
    refine (f j l u m e).merge (times ((test j l u).su (by omega)) ?_)
    apply IsBigO.of_bound 4
    exact Eventually.of_forall fun _ => by change ‖(4:ℝ)‖ ≤ 4*‖(1:ℝ)‖; norm_num
  · intro j l u h
    obtain ⟨_,_,_,p⟩ := s j l u h
    exact p.response h (test j l u)
  intro j l u h
  obtain ⟨_,_,_,p⟩ := s j l u h.h
  exact readReal p h.h l

end Run


end
end QS.CoreZero.Orbit
