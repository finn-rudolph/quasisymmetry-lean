module

public import QS.Proofs.TransverseAlgCancel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The three pivots of the recurrence above order three. In a nonresonant slot the explicit
candidate is unique. At the last resonance this applies to the logarithmic derivative instead. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast

open QS.RankOne QS.ParticularAlg.Fast HahnSeries LaurentSeries

noncomputable section

variable {F : Type} [Field F]

variable [Algebra ℂ F] {L : Derivation ℂ F F} {f g : F} {i : ℤ}

theorem different (h : Ends L f) (k : Ends L g) : Ends L (f-g) :=
  show f-g ∈ Ends.ring L from sub_mem (show f ∈ Ends.ring L from h)
    (show g ∈ Ends.ring L from k)

theorem solve_x (h : Ends L f) (k : Ends L g) (hi : 3 < i)
    (e : shift L (i-1) (f-g) = 0) : f = g :=
  sub_eq_zero.mp (cancel_shift (different h k) (by omega : i-1 ≠ 0) e)

theorem solve_v (h : Ends L f) (k : Ends L g) (hi : 3 < i)
    (e : shift L (i-1) (shift L (i-2) (f-g)) = 0) : f = g :=
  sub_eq_zero.mp (cancel_shift (different h k) (by omega : i-2 ≠ 0)
    (cancel_shift ((different h k).shifted _) (by omega : i-1 ≠ 0) e))

theorem solve_u (h : Ends L f) (k : Ends L g) (hi : 4 < i)
    (e : shift L (i-1) (shift L (i-3) (shift L (i-4) (f-g))) = 0) : f = g :=
  sub_eq_zero.mp (cancel_shift (different h k) (by omega : i-4 ≠ 0)
    (cancel_shift ((different h k).shifted _) (by omega : i-3 ≠ 0)
      (cancel_shift (((different h k).shifted _).shifted _) (by omega : i-1 ≠ 0) e)))

theorem solve_four (h : Ends L f)
    (e : shift L 3 (shift L 1 (L f)) = 0) : L f = 0 :=
  cancel_shift (stop_log h) (by decide : (1:ℤ) ≠ 0)
    (cancel_shift ((stop_log h).shifted _) (by decide : (3:ℤ) ≠ 0) e)

theorem three_logs (h : L (L (L f)) = 0) : Ends L f := ⟨3,h⟩

end

end QS.RankTransverse.V.Fast
