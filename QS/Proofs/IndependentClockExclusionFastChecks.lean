module

public import QS.Lib.IndependentClockExclusionPulseEnd
public import QS.Proofs.IndependentClockExclusionPulse

/-! Finite obligations for the fast branch at a growing end. The input
`Series.model` uses the actual four forced rows. All indices below
are powers of z, using z⁵ for M. Each oscillator *pair* is kept.
No initial coefficient of a pair is assumed nonzero. -/

@[expose] public section

namespace QS.ClockExclusion.Series

open ActiveClock

noncomputable section

variable {K : Type*} [Field K] [CharZero K] {y : ℕ → K}

structure Start (y : ℕ → K) : Prop where
  speed : v₁ y = 0
  spin : u₂ y = 0
  tilt : 2*x₁ y^2+y 2^2 = 0
  q : E y = (D y+4)*x₁ y^2/(6*y 2^2) + x₁ y*y 26/y 2 + D y/6 - 1/4

structure Third (y : ℕ → K) : Prop extends Start y where
  b : y 26 = 0
  d : D y = 12*E y+7

def relation (y : ℕ → K) := y 28 =
  y 30-6*E y^2/5-13*E y/5-47/60-7*x₁ y*y 29/(5*y 2)

structure Fourth (y : ℕ → K) : Prop extends Third y where
  m : relation y
  c : y 29 = 0

/-- Orders one and two. In integer normalizations N₁ is −11520 V₁.
After V₁ = 0, X₂ = −X₁²−n², use N₂−(192 D+576 E−832 n I₂−388) Q₂. -/
theorem start (h : Kinematics y) (e : Early y) : Start y :=
  ⟨Initial.vel h e,Initial.spin h e,Initial.tilt h e,Initial.offset h e⟩

/-- The pivot for c₃₀ in the unscaled M₃ is −30 n². -/
theorem m_three (h : Kinematics y) (e : FiniteRows y) (r : Third y) : relation y :=
  Cubic.pivot h e r.b r.d

/-- Use C₃ and C₄−3((−8E−5)/n + 2I₂ + 4U₁)Q₃. This avoids N₃. -/
theorem c_four (h : Kinematics y) (e : FiniteRows y) (r : Fourth y) :
    3648*E y^3 + 2744*E y^2 - (120*E y+110)*T y - 1902*E y - 1315 = 0 :=
  Cubic.cubic h e r.b r.d r.c

/-- Moving part in N₅−8(M₆+X₁ M₅)/5 in the unscaled normalization.
The two free coefficients U₃,U₄ must cancel, as must V₃,V₄ if
left free. The slot numbers for the oscillators are 19 through 22. -/
theorem moving (h : Kinematics y) (e : FiniteRows y) (r : Fourth y)
    (ι : ℂ →+* K) (κ n A a t : ℂ)
    (hk : y 0 = ι κ) (hn : y 2 = ι n) (hx : x₁ y = ι A)
    (ha : E y = ι a) (ht : T y = ι t)
    (hp : ∀ i, 25 ≤ i → i < 39 → ∃ z : ℂ, y i = ι z) :
    ∃ z : ℂ, ι z + (ι (n^2*L a t)*y 19 + ι (n*A*H a t)*y 20) +
      (ι (-(n^2)/50)*y 21 + ι (-(n*A)/50)*y 22) = 0 :=
  Pulse.phases Pulse.verified h e r.b r.d r.c ι κ n A a t hk hn hx ha ht hp

end
end QS.ClockExclusion.Series
