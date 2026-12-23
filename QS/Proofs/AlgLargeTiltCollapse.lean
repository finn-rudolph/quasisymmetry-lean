module

public import QS.Proofs.AlgLargeTiltSection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two lifts agree on each of the eight X-chart generators. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {p : Frame A} {D : Derivation ℂ A A} {E : Derivation ℂ B B}
  {d h j Y : ℂ} {w t : A} {f : Difference A B}

namespace Variation

variable (g : Variation p D d h w t j Y f E)

include g

theorem linear : LinearEdge E (f.base t) (Z p f d) (H p f d) (S p f j)
    (P p f j) (M p f j) (f.dx w) := by
  refine ⟨g.regular,g.irregular,?_,?_,?_,g.dz,g.dh,g.ds,g.dw,g.pressure⟩
  · rw [Z,mul_sub,g.clock,r,mul_left_comm,g.clock,mul_zero,sub_zero]
  · rw [H,mul_sub,mul_left_comm,g.clock,mul_zero,mul_left_comm _ 3,r,mul_left_comm _ (algebraMap ℂ B _),
      g.clock,mul_zero,mul_zero,sub_zero]
  rw [S,mul_left_comm,g.clock,mul_zero]

theorem collapse (gen : Generates p) (x : A) : f.up x = f.base x := by
  obtain ⟨hp,hm,hh,hz,hs,_⟩ := g.linear.vanish
  unfold P at hp
  unfold M at hm
  unfold H at hh
  unfold Z at hz
  unfold S at hs
  have sign {b : B} (h : algebraMap ℂ B j*b = 0) : b = 0 := by
    linear_combination -algebraMap ℂ B j*h + b*g.sq
  have hu : f.dx p.u = 0 := by apply g.num 2; linear_combination hp + hm
  have hv : f.dx p.v = 0 := by apply sign; apply g.num 2; linear_combination hp - hm
  have ha : f.dx p.a = 0 := by linear_combination hh - 3*hz
  have hy : f.dx p.y = 0 := by
    apply g.num 12
    linear_combination f.dx p.y*g.prod - algebraMap ℂ B Y*g.dy_eq -
      12*algebraMap ℂ B Y*(hh-4*hz)
  have ss : f.dx p.s = 0 := sign (by linear_combination -hs)
  refine gen.induct (fun z => f.up z = f.base z)
    (fun z => by rw [f.up.commutes,f.base.commutes])
    (fun x y hx hy => by rw [map_add,map_add,hx,hy])
    (fun x y hx hy => by rw [map_mul,map_mul,hx,hy])
    (sub_eq_zero.mp hu) (sub_eq_zero.mp hv) (sub_eq_zero.mp ha) g.b (sub_eq_zero.mp ss)
    (sub_eq_zero.mp hy) (g.c.trans g.line.c.symm) (g.l.trans g.line.l.symm) x

end Variation
end
end QS.LargeTilt
