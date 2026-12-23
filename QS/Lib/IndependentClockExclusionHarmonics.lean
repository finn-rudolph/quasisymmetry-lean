module

public import QS.Lib.IndependentClockExclusionPlace
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A Laurent identity at generic initial clock separates its harmonics.
The valuation is trivial on the whole clock field, so we may recover an
exact identity of series first, then apply the oscillator equation twice.
This avoids choosing an embedding of the residue field. -/

@[expose] public section

namespace QS.ClockExclusion

open Pressure TaylorField LaurentSeries ActiveClock IndependentClock MomentField

noncomputable section

abbrev c : ℂ →+* Ser := HahnSeries.C

structure Wave (a b w : Ser) : Prop where
  da : derivative ℂ a = -w * b
  db : derivative ℂ b = w * a
  dw : derivative ℂ w = 0
  nz : w ≠ 0

def linear (a b : Ser) (A B : ℂ) := c A * a + c B * b

namespace Wave

variable {a b w : Ser} (h : Wave a b w) (A B : ℂ)
include h

theorem first : derivative ℂ (linear a b A B) = w * (c B * a - c A * b) := by
  unfold linear c
  rw [map_add,derivative_mul,derivative_mul,derivative_C,derivative_C,h.da,h.db]
  ring

theorem second : derivative ℂ (derivative ℂ (linear a b A B)) =
    -(w^2) * linear a b A B := by
  rw [h.first,derivative_mul,h.dw,map_sub]
  unfold linear c
  rw [derivative_mul,derivative_mul,derivative_C,derivative_C,h.da,h.db]
  ring

theorem vanish (ha : a^2+b^2 ≠ 0) (he : linear a b A B = 0) :
    A = 0 ∧ B = 0 := by
  have hd := h.first A B
  rw [he,map_zero] at hd
  have hh := (mul_eq_zero.mp hd.symm).resolve_left h.nz
  unfold linear at he
  constructor
  · apply c.injective
    rw [map_zero]
    apply mul_right_cancel₀ ha
    linear_combination a*he-b*hh
  · apply c.injective
    rw [map_zero]
    apply mul_right_cancel₀ ha
    linear_combination b*he+a*hh

end Wave

namespace Site

variable (u : Site)

def a (j m : ℕ) := taylorAt (u.d.modes.a j m) u.s
def b (j m : ℕ) := taylorAt (u.d.modes.b j m) u.s
def present (j m : ℕ) := u.d.modes.ActiveAt u.s j m
def freq (m : ℕ) := c (m * (u.d.profiles.n : ℂ))

theorem wave {j m : ℕ} (hj : j ≤ 4) (hm : TransportPairs.slot j m) :
    Wave (u.a j m) (u.b j m) (u.freq m) := by
  obtain ⟨ha,hb⟩ := oscillator_D u.data.regular u.data.center hj hm
  exact ⟨ha,hb,derivative_C _,frequency_ne u.data.regular hm⟩

theorem norm_mode {j m : ℕ} (hj : j ≤ 4) (hm : TransportPairs.slot j m)
    (ha : u.present j m) : u.a j m^2 + u.b j m^2 ≠ 0 := by
  unfold a b
  rw [oscillator_norm u.data.regular u.data.center hj hm]
  exact HahnSeries.C_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ha))

theorem unit {y : Ser} (hy : y ∈ u.F) (hn : y ≠ 0) : u.o y = 0 :=
  u.place.base _ hy hn

theorem bounded {y : Ser} (hy : y ∈ u.F) : OrdGe u.o y 0 :=
  or_iff_not_imp_left.mpr fun hn => (u.unit hy hn).ge

theorem trivial {y : Ser} (hy : y ∈ u.F) (hh : Higher u.o y 0) : y = 0 := by
  by_contra hn
  exact (u.unit hy hn).not_gt (hh.resolve_left hn)

theorem modes {j m : ℕ} (hj : j ≤ 4) (hm : TransportPairs.slot j m) :
    u.a j m ∈ u.F ∧ u.b j m ∈ u.F := by
  obtain ⟨ha,hb⟩ := pair_phases_mem u.data.regular u.data.center hj hm
  exact ⟨u.overClock ha,u.overClock hb⟩

theorem linear_mem {j m : ℕ} (hj : j ≤ 4) (hm : TransportPairs.slot j m) (A B : ℂ) :
    linear (u.a j m) (u.b j m) A B ∈ u.F := by
  obtain ⟨ha,hb⟩ := u.modes hj hm
  exact add_mem (mul_mem (C_mem _ _) ha) (mul_mem (C_mem _ _) hb)

def test (z A B C D : ℂ) :=
  c z + linear (u.a 1 1) (u.b 1 1) A B + linear (u.a 2 2) (u.b 2 2) C D

theorem separate {z A B C D : ℂ} (he : Higher u.o (u.test z A B C D) 0) :
    z = 0 ∧ (u.present 1 1 → A = 0 ∧ B = 0) ∧ (u.present 2 2 → C = 0 ∧ D = 0) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have h₁ : TransportPairs.slot 1 1 := by unfold TransportPairs.slot; decide
  have h₂ : TransportPairs.slot 2 2 := by unfold TransportPairs.slot; decide
  have ht := u.trivial (add_mem (add_mem (C_mem _ z) (u.linear_mem (by decide) h₁ A B))
    (u.linear_mem (by decide) h₂ C D)) he
  have h := u.wave (by decide) h₁
  have g := u.wave (by decide) h₂
  let L := linear (u.a 1 1) (u.b 1 1) A B
  let M := linear (u.a 2 2) (u.b 2 2) C D
  have hD : ∀ y r : Ser, derivative ℂ r = 0 →
      derivative ℂ (derivative ℂ (-(r^2)*y)) = -(r^2)*derivative ℂ (derivative ℂ y) := by
    intro y r hr
    simp only [sq,derivative_mul,map_neg,hr,zero_mul,mul_zero,add_zero,zero_add,neg_zero]
  have h₀ := congrArg (fun y => derivative ℂ (derivative ℂ y)) ht
  simp only [map_add,derivative_C,map_zero,zero_add,h.second,g.second] at h₀
  have h₄ := congrArg (fun y => derivative ℂ (derivative ℂ y)) h₀
  simp only [map_add,map_zero,hD _ _ h.dw,hD _ _ g.dw,h.second,g.second] at h₄
  have hf : u.freq 2 = 2 * u.freq 1 := by
    unfold freq
    rw [Nat.cast_ofNat,Nat.cast_one,one_mul,map_mul,map_ofNat]
  rw [hf] at h₀ h₄
  have hm : M = 0 := by
    apply mul_left_cancel₀ (show 12 * u.freq 1 ^ 4 ≠ 0 from
      mul_ne_zero (by norm_num) (pow_ne_zero _ h.nz))
    unfold M
    linear_combination h₄ + u.freq 1^2*h₀
  have hl : L = 0 := by
    change -(u.freq 1 ^ 2) * L + -((2*u.freq 1)^2)*M = 0 at h₀
    rw [hm,mul_zero,add_zero] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ h.nz))
  change c z + L + M = 0 at ht
  rw [hl,hm,add_zero,add_zero] at ht
  exact ⟨c.injective (ht.trans (map_zero c).symm),
    fun ha => h.vanish A B (u.norm_mode (by decide) h₁ ha) hl,
    fun ha => g.vanish C D (u.norm_mode (by decide) h₂ ha) hm⟩

end Site
end
end QS.ClockExclusion
