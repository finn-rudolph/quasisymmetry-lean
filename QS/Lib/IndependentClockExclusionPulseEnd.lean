module

public import QS.Lib.IndependentClockExclusionPulseInput
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The ordinary moving obstruction from a single support check. -/

public section

namespace QS.ClockExclusion.Series.Pulse

open PressurePlace PressurePlace.Face

variable {K : Type*} [Field K] [CharZero K] {y : ℕ → K}

theorem phases (hc : onlyScalars (normal residual) = true)
    (h : Kinematics y) (r : FiniteRows y)
    (hb : y 26 = 0) (hd : D y = 12*E y+7) (hj : y 29 = 0)
    (ι : ℂ →+* K) (κ n A a t : ℂ)
    (hk : y 0 = ι κ) (hn : y 2 = ι n) (hx : x₁ y = ι A)
    (ha : E y = ι a) (ht : T y = ι t)
    (hp : ∀ i, 25 ≤ i → i < 39 → ∃ z : ℂ, y i = ι z) :
    ∃ z : ℂ, ι z + (ι (n^2*L a t)*y 19 + ι (n*A*H a t)*y 20) +
      (ι (-(n^2)/50)*y 21 + ι (-(n*A)/50)*y 22) = 0 := by
  obtain ⟨z,hz⟩ := source_mem hc h r hb hd hj (inputs h r hb hd hj ι κ n A a hk hn hx ha hp)
  have hu : Cubic.E₀.val y = E y := by simp [Cubic.E₀,E,Formula.val,sub_eq_add_neg]
  have hx' : y 39 = ι A := hx
  have hs := Cubic.spin_relation h r hb hd hj
  refine ⟨-z/57600,?_⟩
  simp only [L,H,map_add,map_sub,map_mul,map_neg,map_pow,map_div₀,map_ofNat,
    ← hn,← hx',← ha,← ht,hz,T]
  simp only [source,Cubic.n,Cubic.A,Cubic.W,Cubic.t,Edge.prod,Edge.sum,Formula.val,
    val_power,hu]
  push_cast
  linear_combination -(y 2^2*y 19+2*y 2*y 39*y 20)*hs/2000

end QS.ClockExclusion.Series.Pulse
