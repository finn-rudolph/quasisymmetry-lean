module

public import QS.Proofs.AngularHOneFrame
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The three signed rows at H1. The error ideal retains the linear
terms in c, ℓ c and ℓ Y. No assertion is made away from this precision. -/

@[expose] public section

namespace QS.AngularHOne

open ParticularAlg.Fast.Branch.Signed

noncomputable section

structure Profile where
  d : ℂ
  Z : ℂ
  I : ℂ
  K : ℂ

namespace Frame

variable {A : Type} [CommRing A] [Algebra ℂ A]
  (p : Frame A) (D : Derivation ℂ A A) (r : Profile) (W : A)

def z := algebraMap ℂ A r.Z*(p.l*p.c)
def h := algebraMap ℂ A r.I*p.c
def k := algebraMap ℂ A r.K*(p.l*p.y)

def qErr := 4*p.z r*(p.b-3)-4*p.x*p.k r
def spinErr :=
  p.z r*(-504+472*p.a-764*p.x*p.a-648*p.x^2+676*p.x) +
    p.h r*(192*p.a*p.x+120*p.x^2) + 60*p.k r*(p.x^2-2*p.x)

def extra :=
  p.z r*(p.a*(-1092*p.x^2+1104*p.x-7168)-2388*p.x^2-224*p.x-96) +
    p.h r*(p.a*(-48*p.x^2+912*p.x+3264)+528*p.x^2+1104*p.x) +
    p.k r*p.x*(180*p.x^2-232*p.x+288)

def shift (e : A) :=
  (106-26*e)*p.x^3-(60+12*e)*p.x^2+(6*e-42)*p.x^2*p.L-(372-192*e)*p.x^2*p.t^2-
    108*p.x+(100+72*e)*p.x*p.L+1236*p.x*p.t^2-30*p.x*(p.H D-p.t*p.N)+
      (72*e-84)*p.x*(p.t*(p.b-p.a*p.t))

structure Rows : Prop where
  dt : D p.t = p.b*(p.t^2-1)
  db : D p.b = p.s-p.L*p.b
  dy : D p.y = 2*(1-p.x-p.a)*p.y
  dc : D p.c = -p.L*p.c
  dl : D p.l = 2*(p.x-1)*p.l
  dx : p.proj (D p.x) = p.proj ((p.x-p.L)*p.x-2*p.z r)
  q : p.proj (8*D p.a + qForm p.x p.t p.a p.b p.y (algebraMap ℂ A r.d)) = p.proj (p.qErr r)
  spin : p.proj (24*D p.s + sForm p.x p.t p.a p.b p.s p.y (algebraMap ℂ A r.d) (D p.a)) =
    p.proj (p.spinErr r)

structure Laws : Prop extends p.Rows D r where
  dw : p.proj (D W) = p.proj ((4-2*p.a-4*p.L-p.x)*W)
  press : p.proj (W+p.rem D+p.y*p.shift D (2-algebraMap ℂ A r.d)+p.extra r) = 0

variable {p D r W}

theorem Rows.flow (f : p.Rows D r) : p.Flow D := by
  refine ⟨?_,f.dt,f.db,f.dy,f.dc,f.dl⟩
  rw [p.forget f.dx]
  simp only [z,map_add,map_mul,map_sub,map_ofNat,p.red_L,p.red_c]
  ring

theorem Rows.core (f : p.Rows D r) : p.Core D := by
  apply f.flow.core (d := algebraMap ℂ A r.d)
  · rw [p.forget f.q]
    simp [qErr,z,k,p.red_c,p.red_y]
  rw [p.forget f.spin]
  simp [spinErr,z,h,k,p.red_c,p.red_y]

theorem Core.R (f : p.Core D) : p.reduce (p.R D) = -24 := by
  have he := f.stable_red (show p.reduce (p.H D) = p.reduce (4+4*p.a) by
    rw [f.red_H,map_add,map_mul,map_ofNat])
  simp only [Frame.R,map_add,map_mul,map_ofNat,he,D.leibniz,show D 4 = 0 from D.map_natCast 4,
    smul_eq_mul,map_zero,p.red_b,p.red_t,p.red_N,p.red_L,f.red_H,f.q]
  ring

theorem Core.O (f : p.Core D) : p.reduce (p.O D) = 24 := by
  have he := f.stable_red (show p.reduce p.N = p.reduce (4*p.a-4) by
    rw [p.red_N,map_sub,map_mul,map_ofNat])
  simp only [Frame.O,map_add,map_sub,map_mul,map_ofNat,he,D.leibniz,show D 4 = 0 from D.map_natCast 4,
    smul_eq_mul,map_zero,p.red_b,p.red_t,p.red_N,p.red_L,f.red_H,f.q]
  ring

theorem Core.rem (f : p.Core D) : p.reduce (p.rem D) = 0 := by
  simp only [Frame.rem,six,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,
    p.red_y,p.red_t,p.red_b,p.red_N,f.red_H,f.R,f.O,zero_mul,add_zero]
  linear_combination (-180*(p.reduce p.x)^2+232*p.reduce p.x-288)*p.red_a

theorem Laws.w_mem (f : p.Laws D r W) : W ∈ p.tilt := by
  have e := p.forget (f.press.trans (map_zero p.proj).symm)
  simp only [extra,z,h,k,map_zero,map_add,map_mul,p.red_y,p.red_c,mul_zero,
    zero_mul,add_zero,f.core.rem] at e
  exact Ideal.Quotient.eq_zero_iff_mem.mp e

end Frame
end
end QS.AngularHOne
