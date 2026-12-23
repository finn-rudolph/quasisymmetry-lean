module

public import QS.Data.MixedArcPullback
public import QS.Proofs.MixedArcReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The shifted row 31 and prescribed derivative in angular variables. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace Pull

variable {I w iw m f x y T J L G g k : K} {D : K → K} {c : Profile}

structure State (D : K → K) (I : K) (c : Profile) (w iw m f x y T J L G g k : K) : Prop where
  s : System D I c w iw m f x y
  flow : SixStateFlow D c w iw m x y T J
  norm : x^2+y^2=G
  heq : G*g=1
  scale : L*G=w
  rate : k*G=D (fS D w x y)

def F (c : Profile) (L G g m x y T k : K) : K :=
  normF (algebraMap ℝ K c.e) (algebraMap ℝ K c.P) (algebraMap ℝ K c.I)
      (algebraMap ℝ K (c.higher 0 4)) (algebraMap ℝ K (c.higher 1 3))
      (algebraMap ℝ K (c.higher 2 2)) (algebraMap ℝ K (c.higher 3 1)) (algebraMap ℝ K c.a₃) L G g m x y T k

def Q (c : Profile) (L G g m x y T k : K) : K :=
  normD (algebraMap ℝ K c.e) (algebraMap ℝ K c.P) (algebraMap ℝ K c.I)
      (algebraMap ℝ K (c.higher 0 4)) (algebraMap ℝ K (c.higher 1 3))
      (algebraMap ℝ K (c.higher 2 2)) (algebraMap ℝ K (c.higher 3 1)) (algebraMap ℝ K c.a₃) L G g m x y T k

namespace State

variable (r : State D I c w iw m f x y T J L G g k)

include r

theorem g0 : G ≠ 0 := left_ne_zero_of_mul_eq_one r.heq

theorem rad : D G = -(w*(x+algebraMap ℝ K c.e*m))/2 := by
  rw [← r.norm,r.flow.dG,r.flow.J_def]; ring

theorem jet : p31 (fun i => D^[i] x) (fun i => D^[i] y) =
    normJet (algebraMap ℝ K c.e) w m x y (D x) (D y) (D (D x)) (D (D y)) := by
  have hd := r.s.hC.deriv
  have h := congrArg D (congrArg D (norm_deriv hd r.s.arc))
  simp only [hd.div_ofNat,hd.neg] at h
  have hp : p31 (fun i => D^[i] x) (fun i => D^[i] y) =
      16*(D x*D (D x)+D y*D (D y))+(8/3)*D (D (w*(x+algebraMap ℝ K c.e*m))) := by
    rw [show (8/3)*D (D (w*(x+algebraMap ℝ K c.e*m))) =
        -(16/3)*D (D (D (x^2+y^2))) by linear_combination (16/3)*h]
    simp only [p31,Function.iterate_succ_apply',Function.iterate_zero_apply, hd.add,hd.sq,
      hd.mul,hd.ofNat,hd.zero]
    ring
  have h1 : D (w*(x+algebraMap ℝ K c.e*m)) =
      2*w*x*(x+algebraMap ℝ K c.e*m)+w*(D x+algebraMap ℝ K c.e)+2*algebraMap ℝ K c.e*y := by
    rw [hd.mul,r.s.arc.dw,hd.add,hd.const_mul,r.s.arc.dm]
    linear_combination 2*algebraMap ℝ K c.e*y * r.s.arc.inv
  rw [hp,h1]
  simp only [normJet,hd.add,hd.mul,hd.ofNat,hd.const,r.s.arc.dw,r.s.arc.dm]
  linear_combination (32/3)*algebraMap ℝ K c.e*x*y * r.s.arc.inv

theorem beta : J/G = -(algebraMap ℝ K c.e*L*m)/4 := by
  rw [r.flow.J_def,← r.scale]
  have := r.g0
  field_simp

theorem dbeta :
    D (J/G) = J/G*(2*x-2*(J/G)+L*x/2)-algebraMap ℝ K c.e*L/4-algebraMap ℝ K c.e*y*g/2 := by
  have hd := r.s.hC.deriv
  have hJ : D J = 2*x*J - algebraMap ℝ K c.e*w/4 - algebraMap ℝ K c.e*y/2 := by
    rw [r.flow.J_def,hd.div_ofNat,hd.neg,hd.mul,hd.const_mul,r.s.arc.dw,r.s.arc.dm]
    linear_combination -(algebraMap ℝ K c.e*y/2) * r.s.arc.inv
  have hG : D G = 2*J-w*x/2 := by rw [← r.norm,r.flow.dG]
  rw [hd.div r.g0,hJ,hG,← r.scale,eq_inv_of_mul_eq_one_right r.heq]
  have := r.g0
  field_simp
  ring

theorem dt : D T = k-J/G*(2*T+L*y/2) := by
  rw [r.flow.dT,r.norm,← r.rate,← r.scale]
  have := r.g0
  field_simp

theorem dx : D x = (2*y-T)*y-L*G/4+(J/G)*x := by
  rw [r.flow.dx,r.norm,r.scale]; ring

theorem dy : D y = (T-2*y)*x+(J/G)*y := by
  rw [r.flow.dy,r.norm]; ring

theorem ddx : D (D x) =
    (2*D y-D T)*y+(2*y-T)*D y-L*G*x/2+D (J/G)*x+(J/G)*D x := by
  have hd := r.s.hC.deriv
  have h := congrArg D r.dx
  rw [r.scale,hd.add,hd.sub,hd.div_ofNat,r.s.arc.dw,hd.mul,hd.sub,hd.mul 2,hd.ofNat,
    hd.mul (J/G)] at h
  rw [r.scale]
  linear_combination h

theorem ddy : D (D y) =
    (D T-2*D y)*x+(T-2*y)*D x+D (J/G)*y+(J/G)*D y := by
  have hd := r.s.hC.deriv
  have h := congrArg D r.dy
  rw [hd.add,hd.mul,hd.sub,hd.mul 2,hd.ofNat,hd.mul (J/G)] at h
  linear_combination h

theorem solve : 6*w^2*drift c m f = G*F c L G g m x y T k := by
  have h := rawF_eq c w iw m f (fun i => D^[i] x) (fun i => D^[i] y) r.s.arc.inv
  rw [r.s.arc.r31,mul_zero,zero_add,r.jet] at h
  rw [← sub_add_cancel (6*w^2*drift c m f) (normJet (algebraMap ℝ K c.e) w m x y
    (D x) (D y) (D (D x)) (D (D y))),h,← r.scale]
  exact normalizeF (algebraMap ℝ K c.e) (algebraMap ℝ K c.P) (algebraMap ℝ K c.I)
      (algebraMap ℝ K (c.higher 0 4)) (algebraMap ℝ K (c.higher 1 3))
      (algebraMap ℝ K (c.higher 2 2)) (algebraMap ℝ K (c.higher 3 1)) (algebraMap ℝ K c.a₃) L G g m x y T k r.norm r.heq (D x) (D y) (D (D x))
    (D (D y)) (J/G) (D (J/G)) (D T) r.beta r.dbeta r.dt r.dx r.dy r.ddx r.ddy

theorem prescribed : w^2*D f = Q c L G g m x y T k := by
  rw [r.s.arc.df,rawD_eq _ _ _ _ _ _ _ r.s.arc.inv,← r.scale]
  exact normalizeD (algebraMap ℝ K c.e) (algebraMap ℝ K c.P) (algebraMap ℝ K c.I)
      (algebraMap ℝ K (c.higher 0 4)) (algebraMap ℝ K (c.higher 1 3))
      (algebraMap ℝ K (c.higher 2 2)) (algebraMap ℝ K (c.higher 3 1)) (algebraMap ℝ K c.a₃) L G g m x y T k r.norm r.heq (D x) (D y) (D (D x))
    (D (D y)) (J/G) (D (J/G)) (D T) r.beta r.dbeta r.dt r.dx r.dy r.ddx r.ddy

end State

end Pull

end
end QS.RankMixed.MixedArc
