module

public import QS.Proofs.TransverseAlgDifferentiate
public import QS.Data.TransverseAlgLifted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Normalized component jets through the third derivative. All six entries follow by the same
differentiation rule. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Conic

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {R : Type} [Field R] [CharZero R] [Algebra ℝ R]
variable {P : QS.MixedArc.Germ F} {E : R → R} {ψ : regular P →ₐ[ℝ] R} {σ : Reduction ψ E}

variable {v : QS.MixedArc.Place F} {z : Jet F} {J : F} {i : Fin 5}
variable {a : Data z J v} {l : Largest z v i}
variable {φ : regular a.germ →ₐ[ℝ] R} {τ : Reduction φ E}

namespace Direction

variable (s : Direction a l τ)
include s

theorem p0 : Slice s.scale 1 z.p 1 1 0 := by
  refine ⟨Image.one τ,?_⟩
  change Image τ ((z.p/z.p^1-1)/deviations z i) 0
  rw [pow_one,div_self a.p.ne,sub_self,zero_div]
  exact Slice.zero τ

theorem t0 : Slice s.scale 1 z.T (chart z z.p).t s.t 0 := by
  refine ⟨s.pt,?_⟩
  change Image τ ((z.T/z.p^1-z.T/z.p)/deviations z i) 0
  rw [pow_one,sub_self,zero_div]
  exact Slice.zero τ

theorem p1 : Slice s.scale 2 (z.D z.p) (-(chart z z.p).b*(chart z z.p).t) (-s.b*s.t)
    (s.x 1) := by
  refine (s.next s.p0 (Slice.zero τ) (Slice.zero τ)
    (by rw [v.hd.one]; ring)).replace rfl ?_ ?_ ?_
  · ring
  · ring
  rw [τ.hd.zero]
  ring

theorem t1 : Slice s.scale 2 (z.D z.T) (chart z z.p).b s.b (s.x 1*s.t) := by
  have g := s.pb.mul ((Image.one τ).add s.pt.sq)
  refine (s.next s.t0 g (Slice.zero τ)
    (by rw [a.turn_eq]; ring)).replace rfl ?_ ?_ ?_
  · ring
  · ring
  rw [τ.hd.zero]
  ring

theorem db : Image τ ((chart z z.p).b*((chart z z.p).t*(chart z z.p).b-2))
    (s.b*(s.t*s.b-2)) := s.pb.mul ((s.pt.mul s.pb).sub (Image.num τ 2))

theorem p2 : Slice s.scale 3 (z.D (z.D z.p))
    (-(chart z z.p).b^2+2*(chart z z.p).b*(chart z z.p).t) (-s.b^2+2*s.b*s.t)
    (-2*s.x 1*s.b*s.t+s.H-s.U*s.t) := by
  have g := (s.db.neg.mul s.pt).sub (s.pb.sq.mul ((Image.one τ).add s.pt.sq))
  refine (s.next s.p1 g s.pt.neg ?_).replace rfl ?_ ?_ ?_
  · rw [v.hd.mul,v.hd.neg]
    linear_combination -(chart z z.p).t * spin_eq a - (chart z z.p).b * a.turn_eq
  · ring
  · ring
  · unfold H y
    ring

theorem t2 : Slice s.scale 3 (z.D (z.D z.T))
    (-(chart z z.p).b^2*(chart z z.p).t-2*(chart z z.p).b)
    (-s.b^2*s.t-2*s.b) (2*s.x 1*s.b+s.H*s.t+s.U) := by
  refine (s.next s.t1 s.db (Image.one τ) (by rw [spin_eq a,one_mul])).replace rfl ?_ ?_ ?_
  · ring
  · ring
  rw [τ.hd.mul,s.turn]
  unfold H y
  ring

theorem p3 : Slice s.scale 4 (z.D (z.D (z.D z.p)))
    ((chart z z.p).b^3*(chart z z.p).t-2*(chart z z.p).b^2*(chart z z.p).t^2+
      6*(chart z z.p).b^2-4*(chart z z.p).b*(chart z z.p).t)
    (s.b^3*s.t-2*s.b^2*s.t^2+6*s.b^2-4*s.b*s.t)
    (-3*s.x 1*s.b^2+6*s.x 1*s.b*s.t-3*s.H*s.b*s.t+s.L-3*s.U*s.b-s.V*s.t) := by
  have d := ((Image.num τ 2).neg.mul s.pb).add ((Image.num τ 2).mul s.pt)
  have g := (d.mul s.db).add (((Image.num τ 2).mul s.pb.sq).mul ((Image.one τ).add s.pt.sq))
  refine (s.next s.p2 g d ?_).replace rfl ?_ ?_ ?_
  · simp only [v.hd.add,v.hd.mul,v.hd.neg,v.hd.ofNat,pow_two]
    linear_combination (-2*(chart z z.p).b+2*(chart z z.p).t)*spin_eq a +
      2*(chart z z.p).b*a.turn_eq
  · ring
  · ring
  · simp only [τ.hd.add,τ.hd.sub,τ.hd.mul,τ.hd.neg,τ.hd.ofNat,s.spin,s.turn,U,V,L,y]
    rw [show s.H = E (s.x 1)+s.k*s.x 1-s.t*s.b*s.x 1 from rfl] -- expand the first radial rate
    ring

theorem t3 : Slice s.scale 4 (z.D (z.D (z.D z.T)))
    (-(chart z z.p).b^3+8*(chart z z.p).b^2*(chart z z.p).t+4*(chart z z.p).b)
    (-s.b^3+8*s.b^2*s.t+4*s.b)
    (-3*s.x 1*s.b^2*s.t-6*s.x 1*s.b+3*s.H*s.b+s.L*s.t-3*s.U*s.b*s.t+s.V) := by
  have d := (((Image.num τ 2).neg.mul s.pb).mul s.pt).sub (Image.num τ 2)
  have g := (d.mul s.db).sub (s.pb.sq.mul (s.pb.mul ((Image.one τ).add s.pt.sq)))
  refine (s.next s.t2 g d ?_).replace rfl ?_ ?_ ?_
  · simp only [v.hd.sub,v.hd.mul,v.hd.neg,v.hd.ofNat,pow_two]
    linear_combination (-2*(chart z z.p).b*(chart z z.p).t-2)*spin_eq a -
      (chart z z.p).b^2*a.turn_eq
  · ring
  · ring
  · simp only [τ.hd.add,τ.hd.sub,τ.hd.mul,τ.hd.neg,τ.hd.ofNat,s.spin,s.turn,U,V,L,y]
    unfold H y
    ring

theorem jets : Jets s.scale z (chart z z.p).t (chart z z.p).b s.t s.b (s.x 0) (s.x 1)
    s.U s.H s.L s.V s.K s.r := by
  refine ⟨Slice.const _ s.pK,Slice.const _ s.pr,⟨Slice.zero τ,?_⟩,s.p0,s.t0,s.p1,s.t1,
    s.p2,s.t2,s.p3,s.t3⟩
  rw [pow_one,sub_zero]
  exact s.px 0

end Direction

end Fast.Conic

end

end QS.RankTransverse.V
