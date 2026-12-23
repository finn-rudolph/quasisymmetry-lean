module

public import QS.Lib.IndependentClockExclusionLossCubic
import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! The normalized jet values before reduction modulo H. The slot
expressions are functorial under a homomorphism of coefficient rings.
No splitting of either residue map is required. -/

@[expose] public section

namespace QS.ClockExclusion.Site.Fibre

open ActiveClock MomentField Harmonic LaurentSeries TaylorField

noncomputable section

variable {u : Site} (f : u.Fibre) {K : Type*} [CommRing K] (φ : u.Loc →+* K)

def localData := f.dataAt (RingHom.id u.Loc)

theorem data_map (i : ℕ) : φ (f.localData i) = f.dataAt φ i := by
  rcases le_or_gt 23 i with hi|hi
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm]
    rfl
  interval_cases i <;>
    simp only [localData,dataAt,view,grow,opposite,Function.comp_apply,RingHom.comp_apply,
      RingHom.id_apply,map_pow,map_mul,map_sub,map_add]

theorem data_profile {i : ℕ} (hi : 25 ≤ i) {z : ℂ} (hz : u.jets i = c z) :
    f.dataAt φ i = φ (baseMap u z) := by
  have he : f.slot i = baseMap u z := u.germ_inj (by rw [f.at_mode (by omega),hz,base_germ])
  rw [← he]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm]
  rfl

theorem data_X : f.dataAt u.germ 4 = u.X f.r := by
  change u.germ (baseMap u ((orientation f.r*u.N)⁻¹))*u.germ (f.slot 4) = _
  rw [base_germ,map_inv₀,f.slot_eq,show Edge.base.w 4 = 0 by decide,zpow_zero,mul_one,
    mul_comm,← div_eq_mul_inv]
  rfl

theorem data_U : f.dataAt u.germ 5 = u.U f.r := by
  change u.germ (baseMap u ((orientation f.r*u.N)⁻¹))*u.germ (f.slot 5) = _
  rw [base_germ,map_inv₀,f.slot_eq,show Edge.base.w 5 = 0 by decide,zpow_zero,mul_one,
    mul_comm,← div_eq_mul_inv]
  rfl

theorem data_T : f.dataAt u.germ 12 = u.T := by
  change u.germ (f.slot 12) = _
  rw [f.slot_eq,show Edge.base.w 12 = 1 by decide,zpow_one,H,← div_eq_mul_inv]
  rfl

theorem speed_jet (i : ℕ) (hi : i ≤ 6) :
    f.dataAt u.germ (5+i) = (u.rate f.r)⁻¹^(i+1)*u.jets (5+i) := by
  have he : f.dataAt u.germ (5+i) =
      u.germ (baseMap u ((orientation f.r*u.N)⁻¹))^(i+1)*u.germ (f.slot (5+i)) := by
    interval_cases i <;> first | rfl | rw [pow_one]; rfl
  have hw : Edge.base.w (5+i) = 0 := by
    unfold Edge.base Edge.Vertex.w Weight.curvature Weight.rate Weight.spin
    split_ifs <;> simp <;> omega
  rw [he,base_germ,map_inv₀,f.slot_eq,hw,zpow_zero,mul_one]
  rfl

theorem spin_jet (i : ℕ) (hi : i ≤ 6) :
    f.dataAt u.germ (12+i) = (u.rate f.r)⁻¹^i*(u.jets (12+i)*u.H) := by
  have he : f.dataAt u.germ (12+i) =
      u.germ (baseMap u ((orientation f.r*u.N)⁻¹))^i*u.germ (f.slot (12+i)) := by
    interval_cases i <;> first | rfl | rw [pow_zero,one_mul]; rfl | rw [pow_one]; rfl
  have hw : Edge.base.w (12+i) = 1 := by
    unfold Edge.base Edge.Vertex.w Weight.curvature Weight.rate Weight.spin
    split_ifs <;> simp <;> omega
  rw [he,base_germ,map_inv₀,f.slot_eq,hw,zpow_one]
  rfl

end
end QS.ClockExclusion.Site.Fibre
