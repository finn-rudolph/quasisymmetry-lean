module

public import QS.Lib.IndependentClockExclusionLossPolar
import QS.Lib.ActiveClockFieldActivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two cubic cosine slots are two-sided Laurent sums even when
the first or second pair vanishes. The order-four support bound on
their explicit powers of H can thus be used in either orientation. -/

@[expose] public section

namespace QS.ClockExclusion.Site.Fibre

open Pressure ActiveClock MomentField Harmonic IndependentClock

noncomputable section

variable {u : Site} (f : u.Fibre) {K : Type*} [CommRing K] (φ : u.Loc →+* K)

theorem no_second (h : ¬u.present 2 2) :
    f.dataAt φ 21 = 0 ∧ f.dataAt φ 22 = 0 := by
  obtain ⟨ha,hb⟩ := inactive_zero u.data.regular u.data.center (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) h
  have hu : f.slot 21 = 0 := u.germ_inj (by rw [f.at_mode (by decide),map_zero]; exact ha)
  have hv : f.slot 22 = 0 := u.germ_inj (by rw [f.at_mode (by decide),map_zero]; exact hb)
  simp [dataAt,view,grow,opposite,hu,hv]

theorem two_sided {m : ℕ} (hm : TransportPairs.slot 3 m) :
    ∃ a b : ℂ, u.a 3 m = c a*(u.clock f.r)⁻¹^m + c b*u.clock f.r^m := by
  obtain ⟨z,hp,hn⟩ := signed_pair u.data.regular u.data.center (by decide : 3 ≤ 4) hm
  let t := signedClock u.d u.s
  have he : u.a 3 m =
      c (starRingEnd ℂ z/2)*t⁻¹^m + c (z/2)*t^m := by
    have hh : 2*u.a 3 m = c (starRingEnd ℂ z)*t⁻¹^m + c z*t^m := by
      change 2*u.a 3 m = _ + _
      rw [show c (starRingEnd ℂ z)*t⁻¹^m = _ from hn.symm,show c z*t^m = _ from hp.symm]
      unfold Site.a
      ring
    let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
    rw [map_div₀,map_div₀,map_ofNat]
    linear_combination hh/2
  cases h : f.r
  · exact ⟨_,_,he⟩
  refine ⟨z/2,starRingEnd ℂ z/2,?_⟩
  simp only [clock,ite_true,inv_inv]
  exact he.trans (add_comm _ _)

def Cubic (m : ℕ) (y : K) :=
  ∃ a b : ℂ, y = φ (baseMap u a)*φ f.back^m + φ (baseMap u b)*φ f.tick^m

theorem cubic_mode {m i : ℕ} (hm : TransportPairs.slot 3 m)
    (hi : u.germ (f.slot i) = u.a 3 m) : f.Cubic φ m (φ (f.slot i)) := by
  obtain ⟨a,b,he⟩ := f.two_sided hm
  refine ⟨a,b,?_⟩
  rw [← map_pow,← map_pow,← map_mul,← map_mul,← map_add]
  apply congrArg φ
  apply u.germ_inj
  rw [hi,map_add,map_mul,map_mul,base_germ,base_germ,map_pow,map_pow]
  exact he

theorem cubics :
    f.Cubic φ 1 (f.dataAt φ 23) ∧ f.Cubic φ 3 (f.dataAt φ 24) :=
  ⟨f.cubic_mode φ (i := 23) (by unfold TransportPairs.slot; decide) (f.at_mode (by decide)),
    f.cubic_mode φ (i := 24) (by unfold TransportPairs.slot; decide) (f.at_mode (by decide))⟩

end
end QS.ClockExclusion.Site.Fibre
