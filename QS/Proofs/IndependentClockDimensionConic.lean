module

public import QS.Proofs.IndependentClockDimensionCoordinate
import QS.Lib.IndependentClockDimensionOscillator
import QS.Lib.ActiveClockFieldActivity

/-! Prove the conic bound for the actual two Taylor oscillators. -/

public section

namespace QS.IndependentClock

open Pressure TaylorField ActiveClock ActiveClock.Polar IntermediateField LaurentSeries

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

namespace FreeTest

variable (h : FreeTest d J s)
include h

theorem all_phases :
    let R := fiber (plane d s) (taylorAt d.pD s) (taylorAt d.Yc s)
    let x := polarPoint d s
    (x 19 ∈ R ∧ x 20 ∈ R) ∧ (x 21 ∈ R ∧ x 22 ∈ R) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  let E := plane d s
  let R := fiber E (taylorAt d.pD s) (taylorAt d.Yc s)
  have ht : Transcendental (reals R) (signedClock d s) := by
    unfold signedClock
    split
    · intro ha
      have hm := ha.inv
      rw [inv_inv] at hm
      exact h.clock_trans h.offset hm
    exact h.clock_trans h.offset
  have hn := signed_ne d s
  have hi : (HahnSeries.C Complex.I : ℂ⸨X⸩)^2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hi' : (HahnSeries.C Complex.I : ℂ⸨X⸩) ≠ 0 := HahnSeries.C_ne_zero Complex.I_ne_zero
  have hμ : laurentD.intDeriv (HahnSeries.C (Complex.I * (d.profiles.n : ℂ))) = 0 := by
    change derivative ℂ (HahnSeries.C (Complex.I * (d.profiles.n : ℂ)) : ℂ⸨X⸩) = 0
    rw [← algebraMap_C, D_const]
  obtain ⟨u,hp,hm⟩ := signed_pair (d := d) (j := 1) (m := 1) h.regular h.center
    (by decide) (by unfold TransportPairs.slot; decide)
  rw [pow_one] at hp hm
  obtain ⟨w,hq,hl⟩ := signed_pair (d := d) (j := 2) (m := 2) h.regular h.center
    (by decide) (by unfold TransportPairs.slot; decide)
  have hv : (HahnSeries.C u : ℂ⸨X⸩) = 0 → (HahnSeries.C (starRingEnd ℂ u) : ℂ⸨X⸩) = 0 := by
    intro hh
    have hu : u = 0 := by
      by_contra hu
      exact HahnSeries.C_ne_zero hu hh
    rw [hu, map_zero, map_zero]
  exact h.special.pairs ht hn (C_mem R _) hμ (signed_D d s) (C_mem E _) hi
    (C_mem E _) (C_mem E _) hv hp hm
    (Band.pair hn (C_mem R _) hi' (C_mem R _) (C_mem R _) two_ne hq hl)

theorem impossible : False := by
  let R := fiber (plane d s) (taylorAt d.pD s) (taylorAt d.Yc s)
  obtain ⟨j,m,hj,hm,ha⟩ := h.active
  have hp : taylorAt (d.modes.a j m) s ∈ R ∧ taylorAt (d.modes.b j m) s ∈ R := by
    have hjm : j = 1 ∧ m = 1 ∨ j = 2 ∧ m = 2 := by
      unfold TransportPairs.slot at hm
      omega
    rcases hjm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h.all_phases.1
    exact h.all_phases.2
  have hu := clock_of_pair_mem h.regular h.compatible h.center (hj.trans (by decide)) hm ha
    hp.1 hp.2
  obtain ⟨p,n,hw,_,he⟩ := reduced h.compatible h.center h.active
  apply h.clock_trans h.offset
  apply IsAlgebraic.of_pow hw.2.1
  rw [he]
  exact hu.pow _

end FreeTest

/-- The conic bound without the quartic rank test. -/
theorem conic_bound (h : Chart d J s) : ConicBound d s := by
  intro hg hx
  by_contra hp
  exact FreeTest.impossible ⟨h,hg,hx,hp⟩

end QS.IndependentClock
