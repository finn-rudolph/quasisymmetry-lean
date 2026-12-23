module

public import QS.Proofs.AlgLargeTiltVariation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two regular radial modes and the variation of w. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {p : Frame A} {D : Derivation ℂ A A} {E : Derivation ℂ B B}
  {d h j Y : ℂ} {w t : A} {f : Difference A B}

namespace Variation

def r (p : Frame A) (f : Difference A B) (d : ℂ) := algebraMap ℂ B (d/12)*f.dx p.y

def Z (p : Frame A) (f : Difference A B) (d : ℂ) := f.dx p.a-r p f d
def H (p : Frame A) (f : Difference A B) (d : ℂ) := 4*f.dx p.a-3*r p f d
def S (p : Frame A) (f : Difference A B) (j : ℂ) := -algebraMap ℂ B j*f.dx p.s
def P (p : Frame A) (f : Difference A B) (j : ℂ) := f.dx p.u+algebraMap ℂ B j*f.dx p.v
def M (p : Frame A) (f : Difference A B) (j : ℂ) := f.dx p.u-algebraMap ℂ B j*f.dx p.v

variable (g : Variation p D d h w t j Y f E)

include g

theorem dy_eq : algebraMap ℂ B d*f.dx p.y = 12*r p f d := by
  have e : 12*algebraMap ℂ B (d/12) = algebraMap ℂ B d := by
    rw [← map_ofNat (algebraMap ℂ B) 12,← map_mul]
    congr 1; ring
  rw [r,← mul_assoc,e]

theorem dr : E (r p f d) = 4*(f.dx p.a-f.dx p.u) := by
  have e : algebraMap ℂ B (d/12)*algebraMap ℂ B Y = -1 := by
    rw [← map_mul,div_mul_eq_mul_div,g.dy]; norm_num
  rw [r,E.leibniz,E.map_algebraMap,smul_zero,add_zero,smul_eq_mul,g.y]
  linear_combination 4*(f.dx p.u-f.dx p.a)*e

theorem dz : Pair (f.base t) (P p f j) (M p f j) 2 0 0 (E (Z p f d)-3*Z p f d) := by
  have v := (Pair.affine (t := f.base t) (P := P p f j) (M := M p f j)
    (-Y/2) (3*Y/4+1/2) (Y/2) (5*Y/4+1/2)).lower (by decide : 1 < 2)
  convert v using 1
  apply sub_eq_zero.mp
  apply g.num 4
  have a := g.a
  rw [g.dy_eq] at a
  rw [Z,map_sub,g.dr]
  simp only [P,M]
  have e1 : 4*algebraMap ℂ B (-Y/2) = -2*algebraMap ℂ B Y := by
    rw [← map_ofNat (algebraMap ℂ B) 4,← map_mul,← map_ofNat (algebraMap ℂ B) 2,← map_neg,
      ← map_mul]; congr 1; ring
  have e2 : 4*algebraMap ℂ B (3*Y/4+1/2) = 3*algebraMap ℂ B Y+2 := by
    rw [← map_ofNat (algebraMap ℂ B) 4,← map_mul,← map_ofNat (algebraMap ℂ B) 3,
      ← map_ofNat (algebraMap ℂ B) 2,← map_mul,← map_add]; congr 1; ring
  have e3 : 4*algebraMap ℂ B (Y/2) = 2*algebraMap ℂ B Y := by
    rw [← map_ofNat (algebraMap ℂ B) 4,← map_mul,← map_ofNat (algebraMap ℂ B) 2,
      ← map_mul]; congr 1; ring
  have e4 : 4*algebraMap ℂ B (5*Y/4+1/2) = 5*algebraMap ℂ B Y+2 := by
    rw [← map_ofNat (algebraMap ℂ B) 4,← map_mul,← map_ofNat (algebraMap ℂ B) 5,
      ← map_ofNat (algebraMap ℂ B) 2,← map_mul,← map_add]; congr 1; ring
  linear_combination a - f.base t*(f.dx p.u+algebraMap ℂ B j*f.dx p.v)*e1 -
    (f.dx p.u+algebraMap ℂ B j*f.dx p.v)*e2 - f.base t*(f.dx p.u-algebraMap ℂ B j*f.dx p.v)*e3 -
    (f.dx p.u-algebraMap ℂ B j*f.dx p.v)*e4

theorem dh : Pair (f.base t) (P p f j) (M p f j) 2 0 0 (E (H p f d)-4*H p f d) := by
  have v := (Pair.affine (t := f.base t) (P := P p f j) (M := M p f j)
    (-2*Y) (3*Y) (2*Y) (5*Y)).lower (by decide : 1 < 2)
  convert v using 1
  have a := g.a
  rw [g.dy_eq] at a
  rw [H,map_sub,E.leibniz,E.leibniz,show E 4 = 0 from E.map_natCast 4,
    show E 3 = 0 from E.map_natCast 3,g.dr]
  simp only [P,M,map_mul,map_neg,map_ofNat,smul_eq_mul]
  linear_combination a

theorem dw : Pair (f.base t) (P p f j) (M p f j) 3 0 0
    (E (f.dx w)-(128*f.base t^2*H p f d-384*f.base t^2*Z p f d-
      64*f.base t*S p f j-6*f.dx w)) := by
  have e : f.dx (D w) = f.dx ((4*p.u-5-2*p.a)*w) :=
    congrArg₂ (· - ·) (g.eq g.system.dw).1 (g.eq g.system.dw).2
  simp only [f.mul,f.sub,f.num,map_sub,map_mul,map_ofNat,g.line.u,g.line.a,g.line.pressure] at e
  have e' : f.up (D w) = f.dx (D w) + f.base ((4*p.u-5-2*p.a)*w) := by
    rw [Difference.dx,(g.eq g.system.dw).2,sub_add_cancel]
  have v := (Pair.quad (t := f.base t) (P := P p f j) (M := M p f j)
    (-128) 0 0 (-128) 0 0).lower (by decide : 2 < 3)
  convert v using 1
  rw [show f.dx w = f.up w-f.base w from rfl,map_sub,g.act,e',e,g.line.pressure,
    E.leibniz,show E (-32) = 0 by rw [map_neg,show E 32 = 0 from E.map_natCast 32,neg_zero],
    E.leibniz_pow]
  simp only [P,M,S,H,Z,Difference.dx,map_sub,map_mul,map_ofNat,map_neg,map_zero,g.line.u,
    g.line.a,g.line.pressure,smul_eq_mul,nsmul_eq_mul]
  have m := g.motion
  unfold Difference.dx at m
  norm_num
  linear_combination 64*f.base t*m

end Variation
end
end QS.LargeTilt
