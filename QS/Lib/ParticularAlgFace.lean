module

public import QS.Lib.ParticularAlgBandC
public import QS.Lib.ParticularAlgBandM
public import QS.Lib.ParticularAlgAxis
public import QS.Lib.ParticularAlgDynamics
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries

noncomputable section

open Symbols Form EndPoint

variable {R : Type} [CommRing R]

def first (B Y : R) := -Y-B
def second (B S Y : R) := B^2+3*B*Y-S-2*Y
def third (B S Y L : R) := -B^3-7*B^2*Y+5*B*S+12*B*Y-L+6*S*Y+2*Y^2-4*Y
def det2 (B S Y : R) := S-2*Y*B
def det3 (B S Y L : R) := B^3+3*B^2*Y-2*B*S-6*B*Y+L-5*S*Y

def fieldS (B S Y : R) := 16*B*Y + 5*S*Y + 4*Y^2 + B^2*(2-Y) + 2*B*S + B*Y^2 - 2*S - 8*Y

def cubic (B S Y : R) := -2*Y^3 + 7*Y^2*B - 24*Y^2 - 4*Y*B^2 + 26*Y*B - Y^2*S - 7*Y*S -
    68*Y - B^3 + 6*B^2 + B*S*Y + B*S - 20*B - S^2 - 16*S - 16

structure Face (z : ℕ → R) (K U G J B S Y L : R) : Prop where
  k : z 0 = K
  inv : z 1 = U
  p : z 5 = 1
  p₁ : z 6 = first B Y
  p₂ : z 7 = second B S Y
  p₃ : z 8 = third B S Y L
  norm : z 9 = G
  polar : z 12 = -J
  m₁ : z 16 = J*G*B
  m₂ : z 17 = J*G*det2 B S Y
  m₃ : z 18 = J*G*det3 B S Y L
  radius : K^2 = 4*G*Y
  cancel : U^2*G*(4*Y) = 1
  unity : IsUnit G
  sq : J^2 = -1

variable {z : ℕ → R} {K U G J B S Y L : R} (f : Face z K U G J B S Y L)

include f

theorem Face.angular :
    value z BandC.face = -24*G*J*(L-fieldS B S Y) := by
  simp only [BandC.face,value,scale,f.k,f.p,f.p₁,f.p₂,f.norm,f.polar,f.m₁,f.m₂,f.m₃,
    mul_one,one_mul,← pow_two K,f.radius]
  unfold first second det2 det3 fieldS
  ring

theorem Face.cubic :
    4*Y*value z BandM.face = 48*(Signed.cubic B S Y-B*(L-fieldS B S Y)) := by
  let a := first B Y
  let b := second B S Y
  let c := third B S Y L
  let u := det2 B S Y
  let v := det3 B S Y L
  have hh := f.cancel
  have eq : 4*Y*value z BandM.face =
      4*Y*(-384-216*a-84*a^2) +
      (-768+4224*a-1056*a^2-1248*b+3264*B-2592*a*B-672*a*b-288*b*B-336*a^3-
        672*a^2*B-2016*u-336*a*u+48*b^2+96*b*u+48*a*c+48*c*B+48*a*v) := by
    simp only [BandM.face,value,scale,f.inv,f.p,f.p₁,f.p₂,f.p₃,f.norm,f.polar,f.m₁,f.m₂,f.m₃,
      mul_one,one_mul]
    calc
      _ = 4*Y*(-384-216*a-84*a^2) + U^2*G*(4*Y)*
        (-768+4224*a-1056*a^2-1248*b+3264*B-2592*a*B-672*a*b-288*b*B-336*a^3-
          672*a^2*B-2016*u-336*a*u+48*b^2+96*b*u+48*a*c+48*c*B+48*a*v) := by
          dsimp [a,b,c,u,v]
          ring_nf
          rw [f.sq]
          ring
      _ = _ := by rw [hh,one_mul]
  rw [eq]
  unfold a b c u v first second third det2 det3 fieldS Signed.cubic
  ring

variable [Algebra ℂ R]

theorem Face.equations (hc : value z BandC.face = 0) (hm : value z BandM.face = 0) :
    L = fieldS B S Y ∧ Signed.cubic B S Y = 0 := by
  have hu := IsUnit.of_mul_eq_one (a := J) (-J) (by rw [mul_neg,← pow_two,f.sq,neg_neg])
  have h : L = fieldS B S Y := by
    rw [f.angular] at hc
    exact sub_eq_zero.mp ((((natUnit R 24).neg.mul f.unity).mul hu).mul_left_cancel
      (hc.trans (mul_zero _).symm))
  have he := f.cubic
  rw [h,sub_self,mul_zero,sub_zero,hm,mul_zero] at he
  exact ⟨h,(natUnit R 48).mul_left_cancel (he.symm.trans (mul_zero _).symm)⟩

end

end QS.ParticularAlg.Signed
