module

public import QS.Lib.IndependentClockExclusionMixedFace
public import QS.Lib.IndependentClockExclusionMixed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.IntermediateField

/-! Transfer the mixed-spin M equation to an oscillator test. -/

public section

namespace QS.ClockExclusion.Site

open Pressure ActiveClock MomentField Edge

variable {u : Site} {A B C S : ℂ} {v w y z : Ser}

theorem at_zero (he : Higher u.o (v-c A) 0) : u.Lead v (c A) 0 := by
  rw [show (0:ℚ) = -0 by simp] at he
  refine ⟨?_,he⟩
  have hh := u.ho.ge_add he.ge ((u.bounded (C_mem _ A)).mono (show -(0:ℚ) ≤ 0 by norm_num))
  rwa [sub_add_cancel] at hh

theorem Lead.times (h : u.Lead v w 0) (k : u.Lead y z 0) : u.Lead (v*y) (w*z) 0 := by
  simpa only [zero_add] using h.mul k

theorem Lead.sq (h : u.Lead v w 0) : u.Lead (v^2) (w^2) 0 := by
  simpa only [mul_zero] using h.pow 2

theorem rest_lead (h : u.Lead v (c A) 0) (k : u.Lead w (c B) 0) (a b d : ℂ) :
    u.Lead (mRest (c a) (c b) (c d) v w) (c (mRest a b d A B)) 0 := by
  unfold mRest
  simp only [map_add,map_mul,map_sub,map_ofNat,map_pow]
  have hc : u.Lead (c d) (c d) 0 := Lead.refl (by rw [neg_zero]; exact u.bounded (C_mem _ d))
  rw [mul_assoc (11468:Ser),mul_assoc (11468:Ser)]
  exact (((h.scalar (C_mem _ a)).add (k.scalar (C_mem _ b))).add hc).add
    (((h.sq.scalar (ofNat_mem _ 14992)).sub ((h.times k).scalar (ofNat_mem _ 11468))).sub
      (k.sq.scalar (ofNat_mem _ 3804)))

theorem mixed_jet (h : u.Line .large) (he : Higher u.o (u.Y/u.P - c S) 0) :
    ∃ z, Higher u.o (u.test z (9*S/(2*u.N)) 0 0 0) 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  obtain ⟨A,B,C,hm⟩ := mixed_row h.toGrowing
  have hr : u.Lead u.square (c mixed) 0 := at_zero h.root
  have hs := at_zero he
  have ht : u.Lead (u.T^2) (c (S^2*mixed)) 0 := by
    rw [map_mul,map_pow]
    convert hs.sq.times hr using 1
    unfold T square
    field_simp [h.speed.ne,u.kn]
  have hl := rest_lead hr ht A B C
  have hw : 54*u.a 1 1*u.n⁻¹ ∈ u.F :=
    mul_mem (mul_mem (ofNat_mem _ 54)
      (u.modes (by decide) (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)).1)
      (inv_mem (C_mem _ u.N))
  have hv := (hl.add ((hs.times hr).scalar hw)).small
  rw [neg_zero] at hv
  have ht' := hm.sub u.ho hv
  rw [sub_sub_cancel] at ht'
  let d := mRest A B C mixed (S^2*mixed)
  have hn : c mixed ≠ 0 := HahnSeries.C_ne_zero (by norm_num [mixed])
  refine ⟨d/(12*mixed),?_⟩
  apply kill (mul_mem (ofNat_mem _ 12) (C_mem _ mixed)) (mul_ne_zero (by norm_num) hn)
  convert ht' using 1
  simp only [test,ClockExclusion.linear,map_div₀,map_mul,map_ofNat,map_zero,zero_mul,
    add_zero,show c u.N = u.n from rfl]
  unfold d
  field_simp [u.nz]
  ring

end QS.ClockExclusion.Site
