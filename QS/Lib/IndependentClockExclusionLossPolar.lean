module

public import QS.Lib.IndependentClockExclusionLossLift
import QS.Lib.ActiveClockFieldActivity
import Mathlib.Tactic.Ring

/-! Interpretation of the mode slots under an arbitrary expansion
homomorphism. The paired modes are allowed to vanish. When present
the coefficients are the same A and B as in Site.Polar. -/

@[expose] public section

namespace QS.ClockExclusion.Site.Fibre

open Pressure ActiveClock MomentField Harmonic IndependentClock

noncomputable section

variable {u : Site} (f : u.Fibre) {K : Type*} [CommRing K] (φ : u.Loc →+* K)

def tick : u.Loc :=
  u.lift (u.clock f.r) (u.clock_unit f.r).1 (u.clock_unit f.r).good.2

def back : u.Loc :=
  let h := u.good_base (inv_mem (u.clock_fields f.r).1)
  u.lift _ h.1 h.2

theorem tick_back : f.tick * f.back = 1 := by
  apply u.germ_inj
  rw [map_mul,map_one]
  exact mul_inv_cancel₀ (u.clock_ne _)

theorem at_mode {i : ℕ} (hi : 19 ≤ i) : u.germ (f.slot i) = u.jets i := by
  have hw : Edge.base.w i = 0 := by
    unfold Edge.base Edge.Vertex.w Weight.curvature Weight.rate Weight.spin
    split_ifs <;> omega
  rw [f.slot_eq,hw,zpow_zero,mul_one]

theorem mapped_pair {m i : ℕ} {A B : ℂ} (ha : u.germ (f.slot i) = u.a m m)
    (hb : u.germ (f.slot (i+1)) = u.b m m) (p : u.Polar f.r m A B) :
    grow (φ.comp (baseMap u)) (orientation f.r) (u.N^m) (φ (f.slot i)) (φ (f.slot (i+1))) =
      φ (baseMap u A)*φ f.back^m ∧
    opposite (φ.comp (baseMap u)) (orientation f.r) (u.N^m) (φ (f.slot i)) (φ (f.slot (i+1))) =
      φ (baseMap u B)*φ f.tick^m := by
  have hn := mul_ne_zero (mul_ne_zero two_ne_zero (Site.j_ne f.r)) (pow_ne_zero m u.N_ne)
  have he (z : ℂ) : c ((2*orientation f.r*u.N^m)⁻¹)*c (2*orientation f.r*u.N^m*z) = c z := by
    rw [← map_mul,inv_mul_cancel_left₀ hn]
  simp only [grow,opposite,RingHom.comp_apply,← map_mul,← map_sub,← map_add,← map_pow]
  constructor
  · apply congrArg φ
    apply u.germ_inj
    rw [map_mul,base_germ,map_sub,ha,map_mul,base_germ,hb,p.growing,
      ← mul_assoc,he,map_mul,base_germ,map_pow]
    rfl
  apply congrArg φ
  apply u.germ_inj
  rw [map_mul,base_germ,map_add,ha,map_mul,base_germ,hb,p.opposite,
    ← mul_assoc,he,map_mul,base_germ,map_pow]
  rfl

theorem first_pair {A B : ℂ} (p : u.Polar f.r 1 A B) :
    f.dataAt φ 19 = φ (baseMap u A)*φ f.back ∧
    f.dataAt φ 20 = φ (baseMap u B)*φ f.tick := by
  have he := f.mapped_pair φ (i := 19) (f.at_mode (by decide)) (f.at_mode (by decide)) p
  simp only [pow_one] at he
  exact he

theorem second_pair {A B : ℂ} (p : u.Polar f.r 2 A B) :
    f.dataAt φ 21 = φ (baseMap u A)*φ f.back^2 ∧
    f.dataAt φ 22 = φ (baseMap u B)*φ f.tick^2 :=
  f.mapped_pair φ (i := 21) (f.at_mode (by decide)) (f.at_mode (by decide)) p

theorem no_first (h : ¬u.present 1 1) :
    f.dataAt φ 19 = 0 ∧ f.dataAt φ 20 = 0 := by
  obtain ⟨ha,hb⟩ := inactive_zero u.data.regular u.data.center (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) h
  have hu : f.slot 19 = 0 := u.germ_inj (by rw [f.at_mode (by decide),map_zero]; exact ha)
  have hv : f.slot 20 = 0 := u.germ_inj (by rw [f.at_mode (by decide),map_zero]; exact hb)
  simp [dataAt,view,grow,opposite,hu,hv]

end
end QS.ClockExclusion.Site.Fibre
