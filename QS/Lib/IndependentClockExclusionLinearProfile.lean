module

public import QS.Lib.IndependentClockExclusionLinearSlots
public import QS.Lib.IndependentClockExclusionLinearFirst
public import QS.Lib.IndependentClockExclusionReality
import QS.Lib.ActiveClockFieldInfinity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.IntermediateField

/-! Initial profile identities, including the removed weight-five
coefficient of M. -/

@[expose] public section

namespace QS.ClockExclusion.Expansion

open ActiveClock MomentField Site Edge Packed

noncomputable section

variable {u : Site} {i : Bool} (w : Expansion u i)

def k := w.t.κ^2
def j := (w.t.κ⁻¹)^2
def I (u : Site) : ℂ := u.d.profiles.I₂

theorem kj : w.k*w.j = 1 := by
  unfold k j
  rw [← mul_pow,mul_inv_cancel₀ w.κ_ne,one_pow]

theorem k_ne : w.k ≠ 0 := pow_ne_zero _ w.κ_ne

theorem profile : u.d₀ = 8+80*w.j := by
  have he := w.t.profile
  rw [w.t.small i rfl] at he
  apply mul_left_cancel₀ w.k_ne
  change w.k*u.d₀ = 8*w.k+20*(4+(0:ℂ)^2) at he
  linear_combination he - 80*w.kj

theorem s0 : w.env 0 = c w.t.κ := rfl
theorem s1 : w.env 1 = c w.t.κ⁻¹ := rfl
theorem s2 : w.env 2 = c u.N := rfl
theorem s3 : w.env 3 = c u.N⁻¹ := (map_inv₀ c u.N).symm
theorem s4 : w.env 4 = c w.x := rfl
theorem s5 : w.env 5 = c w.v := rfl
theorem s6 : w.env 6 = c w.r := rfl
theorem s7 : w.env 7 = c w.X := rfl
theorem s8 : w.env 8 = c w.V := rfl
theorem s9 : w.env 9 = c w.R := rfl
theorem s19 : w.env 19 = u.a 1 1 := rfl
theorem s20 : w.env 20 = u.b 1 1 := rfl
theorem s22 : w.env 22 = u.b 2 2 := rfl
theorem s25 : w.env 25 = c (u.d.profiles.b 2 0) := ActiveClock.taylor_const _ _
theorem s26 : w.env 26 = c u.B₁₁ := ActiveClock.taylor_const _ _
theorem s27 : w.env 27 = c (u.d.profiles.b 0 2) := ActiveClock.taylor_const _ _
theorem s29 : w.env 29 = c u.C₂₁ := ActiveClock.taylor_const _ _
theorem s35 : w.env 35 = c (I u) := ActiveClock.taylor_const _ _
theorem s37 : w.env 37 = c u.d.profiles.pp := ActiveClock.taylor_const _ _

theorem pp : Gives w.env Linear.pp (w.env 37) := by
  have hh := ((num w.env (-6)).add ((num w.env 2).mul (Packed.var w.env 27))).add
    (((num w.env (-4)).mul (Packed.var w.env 25)).add
      ((num w.env (-80)).mul (Packed.var w.env 1).square))
  have he := w.profile
  unfold d₀ j at he
  have hf : (-6:ℂ)+2*(u.d.profiles.b 0 2:ℂ)+
      (-4*(u.d.profiles.b 2 0:ℂ)+ -80*(w.t.κ⁻¹)^2) = u.d.profiles.pp := by
    linear_combination he
  rw [w.s37,← hf]
  simp only [w.s27,w.s25,w.s1] at hh
  simpa only [Linear.pp,map_add,map_mul,map_pow,map_neg,map_ofNat,Int.cast_neg,Int.cast_ofNat] using hh

theorem subst {p : Packed} {x : Ser} (h : Gives w.env p x) : Gives w.env (Linear.profile p) x := by
  intro he
  exact (subst_val p w.pp he).trans (h (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp he).1).1)

theorem pi (w : Expansion u i) : (12*u.offset-6-80*w.j)*u.B₁₁ + 4*u.C₂₁ = 0 := by
  have hn : u.x ≠ 0 := by
    intro h
    have hh := w.t.tilt.neg u.ho
    rw [h,zero_mul,zero_sub,neg_neg] at hh
    exact one_ne_zero (u.trivial (one_mem _) hh)
  have he : Cert.eval u.jets headM + Cert.eval u.jets tailM = 0 :=
    (split_eval excessM RowLift.jet_M_0 u.jets).trans u.data.four_rows.1.m
  rw [tail_zero w.line.toGrowing le_rfl,add_zero,head_val] at he
  have hp := (mul_eq_zero.mp he).resolve_right
    (mul_ne_zero (pow_ne_zero 2 u.kn) (pow_ne_zero 3 hn))
  have h₃ : u.jets 3 = c u.N⁻¹ := by exact (ActiveClock.jet_n_inv _ _).trans (map_inv₀ c u.N).symm
  have hs := w.s25
  have ht := w.s26
  have hl := w.s27
  have hc := w.s29
  have hd := w.s37
  rw [w.env_high (n := 25) (by decide)] at hs
  rw [w.env_high (n := 26) (by decide)] at ht
  rw [w.env_high (n := 27) (by decide)] at hl
  rw [w.env_high (n := 29) (by decide)] at hc
  rw [w.env_high (n := 37) (by decide)] at hd
  simp only [piFactor,Edge.prod,Edge.sum,PressurePlace.Formula.val,h₃,hs,ht,hl,hc,hd,
    ← map_intCast c,← map_mul,← map_add] at hp
  have hh := c.injective (hp.trans (map_zero c).symm)
  push_cast at hh
  have hb := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by norm_num))).resolve_left
    (inv_ne_zero u.N_ne)
  have hx := w.profile
  unfold d₀ at hx
  unfold Site.offset
  linear_combination hb + u.B₁₁*hx

end
end QS.ClockExclusion.Expansion
