module

public import QS.Lib.IndependentClockExclusionLossSource
import Mathlib.Tactic.Ring

/-! Common input for the five comparisons in IndependentClockExclusionProjection.
Start with ChartAt.place and use the orientation in Watch.Realizes. An
expansion of the first valuation ring must intertwine Fibre.act with
the desired operator. The equations below then hold on its actual image.
Existence and support of such an expansion are separate questions. -/

@[expose] public section

namespace QS.ClockExclusion

open Cert RowLift PressurePlace PressurePlace.Face

noncomputable section

variable {K : Type*} [CommRing K]

namespace Harmonic

/-- t is the oriented clock and H is the reciprocal curvature.
The normalized slots 4, 5 and 12 are X, U and T. Slot 3 is n⁻¹.
The extra U−X acts only on the spin jets. -/
structure System (D : K → K) (t H : K) (y : ℕ → K) : Prop where
  tick : D t = t
  curvature : D H = (y 4-y 5)*H
  riccati : D (y 4) = y 4^2-1+H^4-2*H*y 12*y 3
  speed : ∀ i < 6, D (y (5+i)) = y (5+(i+1))
  spin : ∀ i < 6, y (12+(i+1)) = D (y (12+i)) + (y 5-y 4)*y (12+i)
  q : row H (inputs y) 2 jet_Q2_0 = 0
  c : row H (inputs y) 3 jet_C_0 = 0
  m : row H (inputs y) 2 jet_M_0 = 0
  n : row H (inputs y) 4 jet_N_0 = 0

end Harmonic

namespace Site.Fibre

open Harmonic

variable {u : Site} (f : u.Fibre) (φ : u.Loc →+* K)

theorem system_of_map (D : K → K) (h : ∀ a, D (φ a) = φ (f.act a)) :
    System D (φ f.tick) (φ (param u)) (f.dataAt φ) := by
  obtain ⟨hq,hc,hm,hn⟩ := f.all_rows φ
  rw [← f.data_inputs φ] at hq hc hm hn
  refine ⟨by rw [h,f.act_tick],?_,?_,?_,?_,hq,hc,hm,hn⟩
  · rw [h,f.act_param,map_mul,map_sub,f.data_map,f.data_map]
  · rw [← f.data_map,h,f.act_tilt]
    simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,f.data_map]
  · intro i hi
    rw [← f.data_map,h,f.act_speed i hi,f.data_map]
  intro i hi
  rw [← f.data_map φ (12+(i+1)),f.act_spin i hi,map_add,map_mul,map_sub,
    ← h,f.data_map,f.data_map,f.data_map]

end Site.Fibre
end
end QS.ClockExclusion
