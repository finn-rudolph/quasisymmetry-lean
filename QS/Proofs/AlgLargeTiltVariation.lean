module

public import QS.Proofs.AlgLargeTiltAngular
public import QS.Proofs.AlgLargeTiltRank
public import QS.Lib.AlgLargeTiltTerms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! First variations on the angular curve, with the time scale E=2δ.
The parameter t uses b, so the displacement in b vanishes. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {p : Frame A} {D : Derivation ℂ A A} {E : Derivation ℂ B B}
  {d h j Y : ℂ} {w t : A} {f : Difference A B}

structure Variation (p : Frame A) (D : Derivation ℂ A A) (d h : ℂ) (w t : A)
    (j Y : ℂ) (f : Difference A B) (E : Derivation ℂ B B) : Prop where
  system : System p D d h w
  line : Angular p w t j Y f.base
  sign : j^2 = -1
  dy : d*Y = -12
  regular : Regular (f.base t)
  c : f.up p.c = 0
  l : f.up p.l = 0
  b : f.up p.b = f.base p.b
  act : ∀ x, E (f.up x) = 2*f.up (D x)

namespace Variation

variable (g : Variation p D d h w t j Y f E)

include g

theorem sq : algebraMap ℂ B j ^ 2 = -1 := by rw [← map_pow,g.sign,map_neg,map_one]

theorem prod : algebraMap ℂ B d * algebraMap ℂ B Y = -12 :=
  by rw [← map_mul,g.dy,map_neg,map_ofNat]

theorem num (n : ℕ) [n.AtLeastTwo] (x : B) (hx : (ofNat(n):B)*x = 0) : x = 0 := by
  apply g.regular (Polynomial.C (ofNat(n):ℂ)) (by simp)
  rwa [Polynomial.aeval_C,map_ofNat]

theorem db : f.dx p.b = 0 := by rw [Difference.dx,g.b,sub_self]

theorem eq {x y : A} (hz : x-y ∈ p.cut) :
    f.up x = f.up y ∧ f.base x = f.base y :=
  ⟨sub_eq_zero.mp ((map_sub f.up x y).symm.trans (kill f.up g.c g.l hz)),
   sub_eq_zero.mp ((map_sub f.base x y).symm.trans (kill f.base g.line.c g.line.l hz))⟩

theorem motion : E (f.base t)+3*f.base t = algebraMap ℂ B j*f.dx p.s := by
  have he := g.act p.b
  rw [(g.eq g.system.db).1,map_sub,g.b,g.line.b,E.leibniz,E.map_algebraMap,smul_zero,
    add_zero,smul_eq_mul,map_sub,map_neg,E.map_one_eq_zero,E.leibniz,smul_eq_mul,
    show E 2 = 0 from E.map_natCast 2,smul_zero,add_zero] at he
  rw [Difference.dx,g.line.s]
  apply sub_eq_zero.mp
  apply g.num 2
  linear_combination algebraMap ℂ B j*he +
    (2*E (f.base t)+6*f.base t)*g.sq

theorem clock (x : A) : (E (f.base t)+3*f.base t)*f.dx x = 0 := by
  rw [g.motion,mul_assoc,f.nil,mul_zero]

theorem irregular : Irregular E (f.base t)
    (f.dx p.u+algebraMap ℂ B j*f.dx p.v) (f.dx p.u-algebraMap ℂ B j*f.dx p.v) := by
  have du : E (f.dx p.u) =
      2*((-1-1)*f.dx p.u-algebraMap ℂ B j*(-1-2*f.base t)*f.dx p.v) := by
    have e : f.dx (D p.u) = f.dx ((p.a-1)*p.u-p.b*p.v) :=
      congrArg₂ (· - ·) (g.eq g.system.du).1 (g.eq g.system.du).2
    have z : f.base (D p.u) = 0 := by
      rw [(g.eq g.system.du).2,map_sub,map_mul,g.line.u,mul_zero,map_mul,g.line.v,mul_zero,sub_zero]
    rw [f.vanish _ g.line.u,g.act,← f.vanish _ z,e,f.sub,f.mul,f.mul,map_sub,map_one,g.line.a,
      g.line.u,g.line.b,g.line.v,zero_mul,zero_mul,add_zero,add_zero,f.vanish _ g.line.u]
  have dv : E (f.dx p.v) =
      2*((-1-1)*f.dx p.v+algebraMap ℂ B j*(-1-2*f.base t)*f.dx p.u) := by
    have e : f.dx (D p.v) = f.dx ((p.a-1)*p.v+p.b*p.u) :=
      congrArg₂ (· - ·) (g.eq g.system.dv).1 (g.eq g.system.dv).2
    have z : f.base (D p.v) = 0 := by
      rw [(g.eq g.system.dv).2,map_add,map_mul,g.line.v,mul_zero,map_mul,g.line.u,mul_zero,add_zero]
    rw [f.vanish _ g.line.v,g.act,← f.vanish _ z,e,f.add,f.mul,f.mul,map_sub,map_one,g.line.a,
      g.line.v,g.line.b,g.line.u,zero_mul,zero_mul,add_zero,add_zero,f.vanish _ g.line.v]
  refine ⟨?_,?_,?_,?_⟩
  · rw [map_add,du,E.leibniz,E.map_algebraMap,smul_zero,add_zero,smul_eq_mul,dv]
    linear_combination 2*(-1-2*f.base t)*f.dx p.u*g.sq
  · rw [map_sub,du,E.leibniz,E.map_algebraMap,smul_zero,add_zero,smul_eq_mul,dv]
    linear_combination -2*(-1-2*f.base t)*f.dx p.u*g.sq
  · rw [mul_add,g.clock,mul_left_comm,g.clock,mul_zero,add_zero]
  rw [mul_sub,g.clock,mul_left_comm,g.clock,mul_zero,sub_zero]

theorem y : E (f.dx p.y) = 4*(f.dx p.u-f.dx p.a)*algebraMap ℂ B Y := by
  have z : f.base (D p.y) = 0 := by
    rw [g.system.dy,map_mul,map_mul,map_sub,map_sub,g.line.u,g.line.a,map_one]; ring
  have e := g.act p.y
  rw [← f.vanish _ z,g.system.dy,f.mul,f.mul,f.sub,f.sub,f.one,f.num,
    map_mul,map_ofNat,map_sub,map_sub,map_one,g.line.u,g.line.a,g.line.y] at e
  rw [Difference.dx,map_sub,e,g.line.y,E.map_algebraMap]
  ring

theorem a : 4*E (f.dx p.a) = (-12+8*algebraMap ℂ B Y)*f.dx p.u+28*f.dx p.a -
    2*algebraMap ℂ B Y*(1+2*f.base t)*(algebraMap ℂ B j*f.dx p.v) -
      algebraMap ℂ B d*f.dx p.y := by
  have e : f.dx (8*D p.a) = f.dx (p.radial (algebraMap ℂ A d)) :=
    congrArg₂ (· - ·) (g.eq g.system.da).1 (g.eq g.system.da).2
  have z : f.base (8*D p.a) = 0 := by
    rw [(g.eq g.system.da).2]
    simp only [Frame.radial,map_mul,map_add,map_sub,map_ofNat,g.line.u,g.line.v,
      g.line.a,g.line.y,f.base.commutes]
    linear_combination -g.prod
  rw [f.vanish _ z,map_mul,map_ofNat] at e
  simp only [Frame.radial,f.mul,f.add,f.sub,f.num,f.scalar,map_mul,map_add,map_sub,map_ofNat,
    g.line.u,g.line.v,g.line.a,g.line.b,g.line.y,f.base.commutes] at e
  have he : E (f.dx p.a) = 2*f.up (D p.a) := by
    rw [Difference.dx,g.line.a,map_sub,g.act,map_neg,E.map_one_eq_zero,neg_zero,sub_zero]
  rw [he]
  linear_combination e

end Variation
end
end QS.LargeTilt
