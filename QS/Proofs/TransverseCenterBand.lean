module

public import QS.Proofs.TransverseCenterBridge
import QS.Proofs.TransverseSeventh
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Comparison with the signed weight-seven row of `TransverseKernelRigidity`.
Use the full corrected N before specializing c and ℓ to zero. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle

open QS.ParticularAlg QS.ParticularAlg.Fast.Branch.Signed
open StarSeries

noncomputable section

namespace Signed

variable [CharZero LField] {z : Jet LField}

/-- Compact charts at weight seven at c=ℓ=0. The two oscillator entries here are b₂₀ and c₃₀. Slot
29 is Π/4 after setting b₁₁ to zero. -/
def choices (z : Jet LField) : ℕ → ℂ
  | 2 | 3 => 1
  | 25 => (z.c.e:ℂ)/4
  | 28 => (z.c.higher 2 2:ℂ)/3
  | 29 => (z.c.higher 1 3:ℂ)-(z.c.e:ℂ)*z.c.j/4
  | _ => 0

theorem profile_d : profileD (choices z) = 2-(z.c.e:ℂ) := by
  simp only [profileD,Symbols.profile,Symbols.Form.value,Symbols.Form.scale,choices]
  push_cast
  ring

theorem profile_h : profileH (choices z) =
    Common.profile (z.c.e:ℂ) (z.c.higher 2 2:ℂ) := by
  simp only [profileH,profile_d,choices,Common.profile]
  ring

variable (u : Signed z)

/-- The finite source comparison for N. Normalize the three bands at the actual jets, without
choosing k = √K. Only the guards 0 ≤ i ≤ 6 occur in the input. -/
theorem seventh (hk : z.K*z.r = 1) (hn : z.N = 0)
    (hc : z.K*c z^2 = y z*(1-u.t^2))
    (P T : ℕ → u.R)
    (hp : ∀ i ≤ 6, c z^(i+1)*(z.D^[i] z.p + u.i*z.D^[i] z.T) =
      (1+u.t)*(P i).val)
    (ht : ∀ i ≤ 6, c z^(i+1)*(z.D^[i] z.p - u.i*z.D^[i] z.T) =
      (1-u.t)*(T i).val) :
    u.chart.Boundary (NRow.formula 0 0 u.chart.y u.chart.x u.chart.t
      (algebraMap ℂ _ u.j) (algebraMap ℂ _ (2:ℂ)⁻¹)
      (fun i => algebraMap ℂ _ (choices z i)) P T) := by
  refine Seventh.boundary u hk hn hc P T ⟨hp,ht⟩ (choices z) ?_
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
    16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | _+30 =>
    simp [choices,Seventh.restrict,Seventh.params,QS.PressurePlace.mapR,map_ofNat]

end Signed
end
end QS.RankTransverse.V.Fast.Angle
