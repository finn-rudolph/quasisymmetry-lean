module

public import QS.Proofs.SliceDriftNormal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Differential consequences of the physical chart. Form the material
derivative by adding (v + 2I)D. No choice of a rigid motion is needed. -/

@[expose] public section

namespace QS.SliceDrift.Surface

variable {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
  (k : Surface A)

def quarter : A := k.half^2

theorem four_quarter : 4*k.quarter = 1 := by
  unfold quarter
  linear_combination (2*k.half+1)*k.half_eq

theorem const_quarter (D : Diff A) : D k.quarter = 0 := by
  have h := congrArg D k.four_quarter
  rw [dmul,dnum,Derivation.map_one_eq_zero,zero_mul,zero_add] at h
  linear_combination k.quarter*h - D k.quarter*k.four_quarter

def wave (v : A) (hd : k.D v = 0) (ht : k.T v = 0) : Wave A where
  D := k.D
  M := k.T + (v + 2*k.I) • k.D
  commute f := by
    change k.T (k.D f) + (v+2*k.I)*k.D (k.D f) = k.D (k.T f + (v+2*k.I)*k.D f)
    rw [k.tx,map_add,dmul,map_add,dmul,hd,k.DI,dnum]
    ring
  w := k.w
  z := k.z
  y := k.y
  v := v
  q := k.quarter
  Dv := hd
  Mv := by
    change k.T v + (v + 2*k.I)*k.D v = 0
    rw [ht,hd,mul_zero,add_zero]
  Dq := k.const_quarter k.D
  Mq := by
    change k.T k.quarter + (v+2*k.I)*k.D k.quarter = 0
    rw [const_quarter,const_quarter,mul_zero,add_zero]
  Dw := k.Dw

theorem wave_M {v : A} {hd : k.D v = 0} {ht : k.T v = 0} (a : A) :
    (k.wave v hd ht).M a = k.T a + (v+2*k.I)*k.D a := rfl

theorem wave_R {v : A} {hd : k.D v = 0} {ht : k.T v = 0} :
    (k.wave v hd ht).R = k.D k.z + (v-2*k.y)*k.y + k.quarter*k.w := rfl

theorem wave_S {v : A} {hd : k.D v = 0} {ht : k.T v = 0} :
    (k.wave v hd ht).S = k.D k.y - (v-2*k.y)*k.z := rfl

theorem phase_eq {v : A} {hd : k.D v = 0} {ht : k.T v = 0} :
    k.D k.phase + k.w*k.z + (v+2*k.I)*k.D k.y - k.D (k.wave v hd ht).R =
      2*k.z*(k.wave v hd ht).R + 2*k.y*(k.wave v hd ht).S := by
  rw [wave_R,wave_S]
  simp only [phase,y,map_add,map_sub,dsq,dmul,k.DI,hd,dnum,const_quarter,k.Dw]
  linear_combination -k.w*k.z*k.four_quarter

theorem speed_eq {v : A} {hd : k.D v = 0} {ht : k.T v = 0} :
    k.speed + (v+2*k.I)*k.z + (k.wave v hd ht).S = 0 := by
  rw [wave_S,speed,y,map_sub,k.DI]
  ring

theorem energy_eq {v : A} {hd : k.D v = 0} {ht : k.T v = 0} :
    k.D (1-k.h*k.p+k.n*(4*k.y*k.τ-2*k.D k.z)) +
    2*k.n*(k.D k.phase+k.w*k.z) - 4*k.n*k.speed*k.y =
    8*k.n*(k.z*(k.wave v hd ht).R + k.y*(k.wave v hd ht).S) := by
  rw [wave_R,wave_S]
  simp only [phase,speed,y,map_add,map_sub,dsq,dmul,k.DI,k.Dh,k.Dp,
    k.Dn,dnum,Derivation.map_one_eq_zero]
  linear_combination -2*k.n*k.w*k.z*k.four_quarter

namespace Motion

variable {k : Surface A} {π : A →+* R} {σ : A →+* S} (m : k.Motion π σ)
    {v : A} {hd : k.D v = 0} {ht : k.T v = 0}
include m

theorem errW : π ((k.wave v hd ht).M k.w + 2*k.w*(k.wave v hd ht).S) = 0 := by
  rw [wave_M,map_add,map_add,m.Tw,← map_add,← map_add,k.Dw,← map_zero π]
  apply congrArg π
  linear_combination 2*k.w*(k.speed_eq (hd := hd) (ht := ht))

theorem errZ : π (k.wave v hd ht).errZ = 0 := by
  have e := congrArg k.D (k.speed_eq (hd := hd) (ht := ht))
  rw [map_add,map_add,dmul,map_add,dmul,hd,dnum,k.DI,map_zero] at e
  change π ((k.wave v hd ht).M k.z + k.D (k.wave v hd ht).S) = 0
  rw [wave_M,map_add,map_add,m.Tz,← map_add,← map_add, ← map_zero π]
  apply congrArg π
  linear_combination e

theorem errY : π (k.wave v hd ht).errY = 0 := by
  change π ((k.wave v hd ht).M k.y - k.D (k.wave v hd ht).R -
    (2*k.z*(k.wave v hd ht).R + 2*k.y*(k.wave v hd ht).S)) = 0
  rw [wave_M,map_sub,map_sub,map_add,m.Ty,← map_add,← map_sub,← map_sub,
    k.phase_eq,sub_self,map_zero]

theorem Tn : π (k.T k.n) = -2*π k.n*π k.speed := by
  rw [k.T.leibniz_of_mul_eq_one ((mul_comm _ _).trans k.inv),smul_eq_mul,
    map_mul,m.Tw,map_mul,map_mul,map_ofNat,map_neg,map_pow]
  linear_combination -2*π k.n*π k.speed*m.now.toCut.wn

theorem cubic : π (k.T k.h - 2*k.s*k.T (k.T k.b) + k.r*k.T (k.T k.u) +
    8*k.n*(k.z*(k.wave v hd ht).R + k.y*(k.wave v hd ht).S)) = 0 := by
  have e := m.time (a := k.D k.s + k.h - 2*k.s*k.T k.b + k.r*k.T k.u + 2*k.n*k.y)
    (b := 0) (m.cut.turn.trans (map_zero σ).symm)
  have f := m.now.diff m.Ts
  rw [← k.tx] at f
  rw [← k.energy_eq]
  simp only [map_sub,map_add,dmul,dnum,map_zero,map_mul,map_ofNat,m.now.c,m.now.d,
    m.Tn,m.Ty,f] at e
  simp only [map_sub,dmul,dnum,map_zero,map_add,map_mul,map_ofNat]
  linear_combination e

end Motion

end QS.SliceDrift.Surface
