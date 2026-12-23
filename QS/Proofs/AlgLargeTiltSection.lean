module

public import QS.Proofs.AlgLargeTiltRadial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two longer rows of the angular variational calculation.
Apply the product rule to the given equations before collecting terms.
No derivatives of the pressure polynomial are stored. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {p : Frame A} {D : Derivation ℂ A A} {E : Derivation ℂ B B}
  {d h j Y : ℂ} {w t : A} {f : Difference A B}

namespace Variation

variable (g : Variation p D d h w t j Y f E)

include g

theorem spin : 16*E (S p f j) = -algebraMap ℂ B j*f.dx (p.spin (algebraMap ℂ A d))+
    16*S p f j := by
  have v : f.base (p.spin (algebraMap ℂ A d)) = -48*algebraMap ℂ B j*f.base t := by
    simp only [Frame.spin,map_mul,map_add,map_sub,map_neg,map_ofNat,map_pow,
      g.line.u,g.line.v,g.line.a,g.line.b,g.line.s,g.line.y,f.base.commutes,zero_mul,
      mul_zero,zero_add,add_zero,sub_zero]
    linear_combination 8*algebraMap ℂ B j*(-1-2*f.base t)*g.prod
  have e : E (S p f j) = -algebraMap ℂ B j*(2*f.up (D p.s)-algebraMap ℂ B j*E (f.base t)) := by
    rw [S,E.leibniz,smul_eq_mul,map_neg,E.map_algebraMap,neg_zero,smul_zero,add_zero,
      Difference.dx,map_sub,g.act,g.line.s,E.leibniz,E.map_algebraMap,smul_zero,add_zero,
      smul_eq_mul,map_add,map_neg,E.map_one_eq_zero,neg_zero,zero_add]
  rw [e,show f.dx (p.spin (algebraMap ℂ A d)) =
    32*f.up (D p.s)-(-48*algebraMap ℂ B j*f.base t) from by
      rw [Difference.dx,v,← (g.eq g.system.ds).1,map_mul,map_ofNat],S]
  linear_combination 16*(E (f.base t)+3*f.base t)*g.sq - 16*g.motion

/-- Only the linear parts of the seven angular terms survive. -/
theorem ds : Pair (f.base t) (P p f j) (M p f j) 3 0 0
    (E (S p f j)-((4*f.base t+14)*H p f d-36*Z p f d)) := by
  have e := g.spin
  simp only [Frame.spin,f.mul,f.add,f.sub,f.neg,f.pow,f.num,f.scalar,g.db,map_mul,map_add,
    map_sub,map_pow,map_neg,map_ofNat,g.line.u,g.line.v,g.line.a,g.line.b,g.line.s,g.line.y,
    f.base.commutes,zero_mul,mul_zero,zero_add,add_zero,sub_zero] at e
  norm_num at e
  have v := (Pair.quad (t := f.base t) (P := P p f j) (M := M p f j)
    (128-16*Y) (36*Y-80) (24*Y-40) (16*Y-128) (68*Y-336) (40*Y-72)).lower (by decide : 2 < 3)
  have he : Pair (f.base t) (P p f j) (M p f j) 3 0 0
      (16*(E (S p f j)-((4*f.base t+14)*H p f d-36*Z p f d))) := by
    convert v using 1
    rw [mul_sub,e]
    simp only [H,Z,P,M,S,map_mul,map_sub,map_ofNat]
    have j2 := g.sq
    have dY := g.prod
    have dr := g.dy_eq
    let J := algebraMap ℂ B j
    let L := algebraMap ℂ B Y
    let T := f.base t
    let y := algebraMap ℂ B d*f.dx p.y
    linear_combination (16*y*T+8*y+8*f.dx p.a*(-32*T-40)+
      8*f.dx p.u*(-13*L*T-8*L+52*T+14)+
      8*f.dx p.v*(4*L*J*T^2+4*L*J*T+L*J-32*J*T^2-32*J*T-8*J))*j2 -
      f.dx p.v*J*(L+8)*dY + (-16*T-8)*dr
  have c : algebraMap ℂ B (1/16)*16 = 1 := by
    rw [← map_ofNat (algebraMap ℂ B) 16,← map_mul]; norm_num
  have hh := he.times (1/16)
  rwa [← mul_assoc,c,one_mul] at hh

-- The full 101-term input is differentiated by the first-order product rule.
set_option maxHeartbeats 1600000 in
theorem pressure : Pair (f.base t) (P p f j) (M p f j) 3 256 (-256)
    (-((640*f.base t^2+640*f.base t-224)*H p f d+
      (-1536*f.base t^2-1536*f.base t-72)*Z p f d+(-256*f.base t+64)*S p f j-12*f.dx w)) := by
  have e : f.dx (p.pressure (algebraMap ℂ A d) (algebraMap ℂ A h) w) = 0 := by
    rw [Difference.dx,kill f.up g.c g.l g.system.row,
      kill f.base g.line.c g.line.l g.system.row,sub_zero]
  simp only [Frame.pressure,f.mul,f.add,f.sub,f.neg,f.pow,f.num,f.scalar,g.db,
    map_mul,map_add,map_sub,map_pow,map_neg,map_ofNat,g.line.u,g.line.v,g.line.a,g.line.b,
    g.line.s,g.line.y,f.base.commutes,zero_mul,mul_zero,zero_add,add_zero,sub_zero] at e
  norm_num at e
  have v := Pair.cubic (t := f.base t) (P := P p f j) (M := M p f j)
    (32*Y+768) (120*Y-528) (28-126*Y) (32*Y) (1488-8*Y) (204-154*Y)
  convert v using 1
  simp only [H,Z,P,M,S,map_mul,map_sub,map_add,map_ofNat]
  have j2 := g.sq
  have dY := g.prod
  have dr := g.dy_eq
  let J := algebraMap ℂ B j
  let L := algebraMap ℂ B Y
  let T := f.base t
  let y := algebraMap ℂ B d*f.dx p.y
  linear_combination -e -
    8*(2*T+1)*(-2*y*T-y+f.dx p.a*(64*T+32)+f.dx p.u*(4*L*T+5*L+48*T+36)+
      f.dx p.v*(32*J*T^2+32*J*T+8*J))*j2 +
    (2*y-104*f.dx p.a+f.dx p.u*(-13*L-8)+f.dx p.v*(4*L*J*T+2*L*J+80*J*T+40*J))*dY +
    (-32*T^2-32*T+62)*dr

end Variation
end
end QS.LargeTilt
