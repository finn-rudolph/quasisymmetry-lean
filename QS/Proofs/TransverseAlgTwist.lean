module

public import QS.Proofs.TransverseAlgDifferentiate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The Riccati and curvature rates and the nonstationary angular column. Differentiate the error
of the conic before reduction. -/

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

theorem rateX : s.y 0 = s.t*s.b*s.x 0 + 2*s.t*s.x 4 := by
  have h := ((a.x τ).mul (s.px 0)).add (((Image.num τ 2).mul s.pt).mul (s.px 4))
  have q := (h.sub ((s.pr.mul s.pc0).mul (s.px 4))).sub (s.lambda.mul (s.px 0))
  refine ((s.delta (s.px 0)).eq q ?_).trans (by ring)
  change (1-z.X/z.p)*v.D (z.X/z.p)/deviations z i = z.X/z.p*(z.X/z.p/deviations z i)+
    2*(z.T/z.p)*(z.r/z.p/deviations z i)-z.r*(1/z.p)*(z.r/z.p/deviations z i)-
    z.D z.p/z.p^2*(z.X/z.p/deviations z i)
  have kn : z.p-z.X ≠ 0 := fun f => a.moving (by rw [a.state.dK,f,mul_zero])
  rw [a.dv,Jet.euler,a.state.der.div a.p.ne,a.state.dX]
  field_simp [a.p.ne,l.ne]

theorem rateZ : s.y 4 = (s.t*s.b-2)*s.x 4 := by
  have q := ((((Image.num τ 2).neg.mul s.speed).sub s.lambda).mul (s.px 4))
  refine ((s.delta (s.px 4)).eq q ?_).trans (by ring)
  change (1-z.X/z.p)*v.D (z.r/z.p)/deviations z i =
    (-2*(1-z.X/z.p)-z.D z.p/z.p^2)*(z.r/z.p/deviations z i)
  have kn : z.p-z.X ≠ 0 := fun f => a.moving (by rw [a.state.dK,f,mul_zero])
  rw [a.dv,Jet.euler,a.state.der.div a.p.ne,a.state.dr]
  field_simp [a.p.ne,l.ne]

theorem rateC : E s.c+s.k*s.c = s.t*s.b*s.c := by
  refine ((s.delta s.pc).eq (s.lambda.neg.mul s.pc) ?_).trans (by ring)
  change (1-z.X/z.p)*v.D (1/z.p)/deviations z i =
    -(z.D z.p/z.p^2)*(1/z.p/deviations z i)
  have kn : z.p-z.X ≠ 0 := fun f => a.moving (by rw [a.state.dK,f,mul_zero])
  rw [a.dv,Jet.euler,a.state.der.div a.p.ne,a.state.der.one]
  field_simp [a.p.ne,l.ne]
  ring

def err (z : Jet F) :=
  ((chart z z.p).b+2*(chart z z.p).t)^2-2*(1+(chart z z.p).t^2)

def I := algebraMap ℝ R z.c.I*s.c

theorem defect : Image τ (err z/deviations z i)
    (2*(s.b+2*s.t)*(s.x 2-s.I)) := by
  let T := (chart z z.p).t
  let B := (chart z z.p).b
  let c := algebraMap ℝ F z.c.I/z.p
  have n : s.b+2*s.t ≠ 0 := by
    intro e
    have p := s.conic
    rw [e,zero_pow (by decide)] at p
    exact mul_ne_zero (by norm_num) s.ne p.symm
  have q := (s.pb.add (a.shifted τ)).add ((Image.num τ 2).mul s.pt)
  have u : B+c+2*T ≠ 0 := fun e =>
    n (by simpa using q.eq (Slice.zero τ) e)
  have h : Image τ (c/deviations z i) s.I :=
    ((Image.real τ z.c.I).mul s.pc).replace (by unfold c; ring) rfl
  have p := (Image.num τ 2).mul q
  have f := (Image.num τ 2).mul (s.pb.add ((Image.num τ 2).mul s.pt))
  refine ((p.mul (s.px 2)).sub ((f.add (a.shifted τ)).mul h)).replace ?_ (by ring)
  change 2*(B+c+2*T)*((((B+c+2*T)^2-2*(1+T^2))/(2*(B+c+2*T)))/deviations z i) -
    (2*(B+2*T)+c)*(c/deviations z i) = ((B+2*T)^2-2*(1+T^2))/deviations z i
  rw [← mul_div_assoc,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) u)]
  ring

omit s in
theorem drift_err (d : Data z J v) :
    (1-(chart z z.p).x)*v.D (err z) =
      2*((chart z z.p).b+2*(chart z z.p).t)*drift z +
      2*(chart z z.p).b*(chart z z.p).t*err z := by
  simp only [err,pow_two,v.hd.sub,v.hd.mul,v.hd.add,v.hd.ofNat,v.hd.one]
  linear_combination 2*((chart z z.p).b+2*(chart z z.p).t)*spin_eq d +
    4*((chart z z.p).b+(chart z z.p).t)*d.turn_eq

theorem rateB : s.y 2 = -s.b*s.x 1 + (2*s.t^2+5*s.t*s.b+s.b^2)*s.x 2 + s.x 3 := by
  have n : s.b+2*s.t ≠ 0 := by
    intro e
    have p := s.conic
    rw [e,zero_pow (by decide)] at p
    exact mul_ne_zero (by norm_num) s.ne p.symm
  have p := ((Image.num τ 2).mul (s.pb.add ((Image.num τ 2).mul s.pt))).mul s.driftImage
  have q := (((Image.num τ 2).mul s.pb).mul s.pt).mul s.defect
  have e := (s.delta s.defect).eq (p.add q) (by rw [drift_err a,add_div,mul_div_assoc,mul_div_assoc])
  simp only [I,τ.hd.mul,τ.hd.add,τ.hd.sub,τ.hd.ofNat,τ.hd.const,s.spin,s.turn,U] at e
  apply mul_left_cancel₀ n
  unfold y
  linear_combination e/2 + (s.b+2*s.t)*algebraMap ℝ R z.c.I*s.rateC -
    (s.b+2*s.t)*s.x 2*s.conic

end Direction

end Fast.Conic

end

end QS.RankTransverse.V
