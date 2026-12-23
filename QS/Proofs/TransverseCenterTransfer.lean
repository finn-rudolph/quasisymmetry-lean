module

public import QS.Proofs.TransverseCenterSectionRows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Common power series input for the product tests of `TransverseKernelRigidity` and
`ParticularAlgebraicity`. The pressure polynomial below is 48 R₀, where R₀ omits the
coordinate W. The only profile scalars it needs are d and the p-chart value of h. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle

open QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

namespace Common

def euler {K : Type} [Field K] (a : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => (n:K) * PowerSeries.coeff n a

def profile (e k : ℂ) :=
  let d := 2-e
  13*d^2/16-53*d/16-3*k+29/8

def pressure {R : Type} [CommRing R] (E : R → R) (x t a b s y d h : R) :=
  let L := a-b*t
  let H := E a+L*a+a^2+b^2
  let N := s+2*a*b
  let F := E H+(3*L+b*t)*H+b*N
  let G := E N+(3*L+b*t)*N+b*H
  let T := M.shift (2-d) x 1 (-(t^2)) L (t*(b-a*t)) (H-t*N)
  let Y := x^2*(48*h-3*d^2+75*d-102)+x*(48-72*d)
  4*(six x t a b H N F G+y*four t a b y H)+
    (4*T+Y*(y*(1-t^2)))*y

structure Laws {R : Type} [CommRing R] (E : R → R) (x t a b s y d h : R) : Prop where
  dx : E x = (x-(a-b*t))*x
  dt : E t = b*(t^2-1)
  db : E b = s-(a-b*t)*b
  dy : E y = 2*(1-x-a)*y
  q : 8*E a+qForm x t a b y d = 0
  spin : 24*E s+sForm x t a b s y d (E a) = 0
  m : E (pressure E x t a b s y d h) =
    (4-2*a-4*(a-b*t)-x)*pressure E x t a b s y d h

theorem profile_eq (e k : ℂ) :
    48*profile e k-3*(2-e)^2+75*(2-e)-102 = 4*(9*e^2-15*e-36*k+12) := by
  unfold profile; ring

end Common

namespace Chart.Trace

open Common

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K] (p : Trace w D χ K)
  {e k r : ℂ}

theorem euler_image (v : A) : euler (p.φ v) = p.φ (D v) := by
  apply PowerSeries.ext
  intro n
  rw [euler,PowerSeries.coeff_mk,p.deriv]

theorem pressure_image (e k r : ℂ) :
    Common.pressure euler (p.φ w.x) (p.φ w.t) (p.φ w.a) (p.φ w.b) (p.φ w.s) (p.φ w.y)
      (algebraMap ℂ _ (2-e)) (algebraMap ℂ _ (Common.profile e k)) =
    p.φ (4*w.polynomial D e k r) := by
  have he := congrArg (algebraMap ℂ (PowerSeries K)) (profile_eq e k)
  simp only [map_mul,map_add,map_sub,map_ofNat,map_pow] at he
  have h : p.φ (w.H D) = euler (p.φ w.a)+(p.φ w.a-p.φ w.b*p.φ w.t)*p.φ w.a+
      p.φ w.a^2+p.φ w.b^2 := by rw [H,rate]; simp only [map_add,map_mul,map_sub,map_pow,p.euler_image]
  have n : p.φ w.N = p.φ w.s+2*p.φ w.a*p.φ w.b := by rw [N]; simp only [map_add,map_mul,map_ofNat]
  unfold Common.pressure
  dsimp only
  rw [← h,← n,p.euler_image,p.euler_image]
  simp only [polynomial,remainder,Signed.correction,R,O,rate,six,four,M.shift,
    map_mul,map_neg,map_add,map_sub,map_pow,map_one,map_ofNat,p.c,p.φ.commutes]
  linear_combination (p.φ w.x^2*(p.φ w.y*(1-p.φ w.t^2))*p.φ w.y)*he

theorem Section.common {p : Trace w D χ K} (q : p.Section e k r) :
    Laws euler (p.φ w.x) (p.φ w.t) (p.φ w.a) (p.φ w.b) (p.φ w.s) (p.φ w.y)
      (algebraMap ℂ _ (2-e)) (algebraMap ℂ _ (Common.profile e k)) := by
  have f := q.rules
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [p.euler_image,p.dx f,rate,map_sub,map_sub,map_mul]
  · rw [p.euler_image,f.dt,map_mul,map_sub,map_pow,map_one]
  · rw [p.euler_image,f.db,map_sub,map_mul,map_sub,map_mul]
  · rw [p.euler_image,f.dy,map_mul,map_mul,map_ofNat,map_sub,map_sub,map_one]
  · simpa only [qForm,p.euler_image,map_add,map_mul,map_sub,map_pow,map_one,
      map_ofNat,p.φ.commutes] using p.boundary q.q
  · simpa only [sForm,p.euler_image,map_add,map_mul,map_sub,map_pow,map_one,
      map_ofNat,p.φ.commutes] using p.boundary q.s
  rw [p.pressure_image e k r,p.euler_image,D.leibniz,
    show D 4 = 0 from D.map_natCast 4,smul_zero,add_zero,smul_eq_mul,map_mul,q.m]
  simp only [speedP,rate,map_mul,map_sub,map_ofNat]
  ring

end Chart.Trace
end
end QS.RankTransverse.V.Fast.Angle
