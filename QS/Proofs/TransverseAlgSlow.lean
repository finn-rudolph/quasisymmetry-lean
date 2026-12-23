module

public import QS.Proofs.TransverseAlgFixedAngle
public import QS.Proofs.TransverseAlgPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Stationary leading estimates. The decay order of a comes from the largest deviation. The
inverse p has strictly larger order and hence X has a pole. -/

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

theorem null_image {u : F} {b : R} (h : Image τ u b) (n : b = 0) : v.Small u 0 :=
  h.reg.bd.cases.resolve_right fun e => h.ne e n

theorem rate_image {u : F} {b : R} (l : Largest z v i)
    (h : Image τ (u/deviations z i) b) (n : b = 0) : v.Small u (v.ord (deviations z i)) := by
  simpa only [div_mul_cancel₀ _ l.ne,zero_add] using
    (null_image h n).mul (v.exact_ord l.ne).bound

theorem exact_image {u : F} {b : R} (l : Largest z v i)
    (h : Image τ (u/deviations z i) b) (n : b ≠ 0) : v.Exact u (v.ord (deviations z i)) := by
  have f := h.reg.bd.cases.resolve_left fun e => n (h.vanish e)
  change v.Exact (u/deviations z i) 0 at f
  simpa only [div_mul_cancel₀ _ l.ne,zero_add] using f.mul (v.exact_ord l.ne)

namespace Direction

variable (s : Direction a l τ)
include s

def order := v.ord s.scale.W

theorem positive : 0 < s.order := (null_image s.pw rfl).resolve_left l.ne

theorem exactX : v.Exact (z.X/z.p) s.order := by
  have n := s.fixed.2.1
  exact exact_image l (s.px 0) (by rw [n]; exact mul_ne_zero (by norm_num) s.fixed.1)

theorem zSmall : v.Small (1/z.p) s.order :=
  rate_image l s.pc ((mul_eq_zero.mp (s.z_eq.trans s.fixed.2.2.1)).resolve_left s.rn)

theorem pole : z.X ≠ 0 ∧ v.ord z.X < 0 := by
  have n : z.X ≠ 0 := fun e => s.exactX.ne (by rw [e,zero_div])
  have h := s.zSmall.resolve_left (div_ne_zero one_ne_zero a.p.ne)
  have g := s.exactX.ord_eq
  rw [v.ho.div one_ne_zero a.p.ne,v.ho.one] at h
  rw [v.ho.div n a.p.ne] at g
  exact ⟨n,by linarith⟩

theorem slow : Image τ ((v.D z.G/z.G)/deviations z i) (2*s.x 1) := by
  have ex : v.Exact (1-(chart z z.p).x) 0 := v.one.sub a.c.1
  refine (((Image.num τ 2).mul (s.px 1)).div s.speed ex).replace ?_ (by ring)
  change 2*(z.D z.G/(2*z.G*z.p)/deviations z i)/(1-z.X/z.p) = _
  have pn := a.p.ne
  have gn := a.state.spin
  have kn : z.p-z.X ≠ 0 := fun f => a.moving (by rw [a.state.dK,f,mul_zero])
  rw [a.dv,Jet.euler,show 1-z.X/z.p = (z.p-z.X)/z.p by rw [sub_div,div_self pn]]
  field_simp [l.ne]

theorem small_sum : v.Small (z.X/z.p + 2*(v.D z.G/z.G)) s.order := by
  refine rate_image l (((s.px 0).add ((Image.num τ 2).mul s.slow)).replace ?_ rfl) ?_
  · change z.X/z.p/deviations z i + _ = _
    ring
  rw [s.fixed.2.1]
  ring

theorem exact_log : v.Exact (v.D z.G/z.G) s.order :=
  exact_image l s.slow (mul_ne_zero (by norm_num) s.fixed.1)

theorem small_log : v.Small (v.D (v.D z.G/z.G)) s.order := by
  have g := s.slow.deriv.add (s.pk.mul s.slow)
  refine rate_image l (g.replace ?_ rfl) ?_
  · change v.D (v.D z.G/z.G/deviations z i) + _ = _
    rw [v.hd.div l.ne]
    field_simp [l.ne]
    ring
  have h := s.fixed.2.2.2
  unfold y at h
  rw [τ.hd.mul,τ.hd.ofNat]
  linear_combination 2*h

theorem model : Primitive.Model a.germ z.r (chart z z.p).t (chart z z.p).b s.order := by
  have m : a.germ.Term s.order (chart z z.p).x := ⟨a.member 0,s.exactX.bound⟩
  have t : a.germ.Reg (chart z z.p).t := s.pt.reg
  have b : a.germ.Reg (chart z z.p).b := s.pb.reg
  refine ⟨s.pr.reg,t,⟨b.mem,null_image s.pb s.stationary⟩,?_,?_,?_⟩
  · change v.D z.r = _
    have kn : z.p-z.X ≠ 0 := fun f => a.moving (by rw [a.state.dK,f,mul_zero])
    rw [a.dv,Jet.euler,a.state.dr]
    field_simp
  · convert t.deriv.smul m using 1
    change v.D (chart z z.p).t-_ = v.D (chart z z.p).t*_
    linear_combination a.turn_eq
  have f : a.germ.Term s.order (drift z) := by
    have h := s.driftImage.reg.mul (show a.germ.Term s.order (deviations z i) from
      ⟨a.member _,(v.exact_ord l.ne).bound⟩)
    simpa only [div_mul_cancel₀ _ l.ne,zero_add] using h
  convert (b.deriv.smul m).add f using 1
  change v.D (chart z z.p).b-_ = v.D (chart z z.p).b*_ + _
  linear_combination spin_eq a

end Direction

end Fast.Conic

end

end QS.RankTransverse.V
