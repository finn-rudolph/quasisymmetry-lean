module

public import QS.Proofs.AlgFastBranchLiftRank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Linearization in a ring where the errors generate a square-zero
ideal. First use the two acceleration laws and their radial derivative.
Then homogenize in t+1, assigning weight one to a,b and weight two
to s, to make the change to normal coordinates polynomial. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.Normal

noncomputable section

variable {R : Type} [CommRing R]

def ea (t a : R) := (t+1)*a-2*(t-1)
def eb (t b : R) := (t+1)*b-4
def es (t s : R) := (t+1)^2*s+8*(3*t-1)

variable {x t a b s y d ap app sp dp : R}

theorem flow_x (h : Null x y (ea t a) (eb t b) (es t s)) :
    2*(t+1)*((x-(a-b*t))*x) = 4*(t+1)*x := by
  have h₁ := h.xa
  have h₂ := h.xb
  unfold ea at h₁
  unfold eb at h₂
  linear_combination 2*(t+1)*h.xx-2*h₁+2*t*h₂

theorem flow_y (h : Null x y (ea t a) (eb t b) (es t s)) :
    2*(t+1)*(2*(1-x-a)*y) = -4*(t-3)*y := by
  have h₁ := h.ya
  unfold ea at h₁
  linear_combination -4*(t+1)*h.xy-4*h₁

theorem flow_b (h : Null x y (ea t a) (eb t b) (es t s)) :
    2*(t+1)*((b*(t^2-1))*b+(t+1)*(s-(a-b*t)*b)) =
    -8*ea t a+(28*t-12)*eb t b+2*es t s := by
  have h₁ := h.ab
  have h₂ := h.bb
  unfold ea eb es at *
  linear_combination -2*h₁+2*(2*t-1)*h₂

theorem flow_a [Algebra ℂ R] (h : Null x y (ea t a) (eb t b) (es t s))
    (g : Identities x t a b s y d ap app sp dp) :
    2*(t+1)*((b*(t^2-1))*(a-2)+(t+1)*ap) =
      (-4*t+20)*ea t a+(4*t^2-12*t+8)*eb t b+(3*t^2+2*t-1)*x+(t^2+2*t+1)*y := by
  have q := g.q
  have h₁ := h.ab
  have h₂ := h.aa
  have h₃ := h.xa
  have h₄ := h.ya
  have h₅ := h.yb
  have h₆ := h.xy
  unfold qForm at q
  unfold ea eb at *
  apply sub_eq_zero.mp
  apply int_cancel (n := 4) (by decide)
  push_cast
  linear_combination (t+1)^2*q + 4*(4*t-2)*h₁ - 24*h₂ + 4*(t+1)*h₃ -
    2*(t+1)*h₄ + 2*(t+1)*t*h₅ + (t+1)^2*(6-d*x)*h₆

def spinForm (x t a b s y : R) :=
  -40*a*b-24*a*s+8*b^2*t+8*b*s*t-8*s+x*(-24*a*b+26*a*t-18*b-10*s)+y*(-a^2*t-4*a*t-b^2*t+4*b*t^2+
      2*b-s-8*t)

theorem spin_value [Algebra ℂ R] (h : Null x y (ea t a) (eb t b) (es t s))
    (g : Identities x t a b s y d ap app sp dp) :
    4*sp = spinForm x t a b s y := by
  obtain ⟨q,u,_⟩ := g
  unfold qForm at q
  dsimp only [sForm] at u
  apply sub_eq_zero.mp
  apply int_cancel (n := 24) (by decide)
  push_cast
  unfold spinForm
  linear_combination 4*u-(24*b-3*t*y+48*t)*q +
    (24*b*d*y-240*b-3*d*t*y^2-24*d*t*y+240*t)*h.xx+
    (36*a*t-168*b+18*t*y+252*t)*h.xy+(-6*a*t+6*b*t^2)*h.yy

def spinHom (r x t a b s y : R) :=
  -40*a*b*r-24*a*s+8*b^2*r*t+96*b*r*t-96*b*r+16*b*s*t-8*b*s-8*r*s+x*(-24*a*b*r+
      26*a*r^2*t-18*b*r^2-10*r*s)+y*(-a^2*r*t-4*a*r^2*t-b^2*r*t+4*b*r^2*t^2+2*b*r^2-8*r^3*t-r*s)

theorem spin_linear {A B S : R} (h : Null x y A B S) (t : R) :
    spinHom (t+1) x t (A+2*(t-1)) (B+4) (S-8*(3*t-1)) y =
      2*((208*t-176)*A+(-152*t^2+192*t-40)*B+(4*t+4)*S+
        (26*t^4+26*t^3-38*t^2-18*t+20)*x+(-2*t^4+2*t^3+10*t^2+6*t)*y) := by
  unfold spinHom
  linear_combination (-24*B*t-24*B+26*t^3+52*t^2-70*t-96)*h.xa+
    (-66*t^2-36*t+30)*h.xb+
    (-10*t-10)*h.xs+
    (-A*t^2-A*t-8*t^3-8*t^2)*h.ya+
    (-B*t^2-B*t+4*t^4+8*t^3-2*t^2-4*t+2)*h.yb+
    (-t-1)*h.ys+
    (-40*t-40)*h.ab+
    (-24)*h.«as»+
    (8*t^2+8*t)*h.bb+
    (16*t-8)*h.bs

theorem flow_s [Algebra ℂ R] (h : Null x y (ea t a) (eb t b) (es t s))
    (g : Identities x t a b s y d ap app sp dp) :
    2*(t+1)*(2*(t+1)*(b*(t^2-1))*s+(t+1)^2*sp+24*b*(t^2-1)) =
      (208*t-176)*ea t a+(-152*t^2+192*t-40)*eb t b+(4*t+4)*es t s+
        (26*t^4+26*t^3-38*t^2-18*t+20)*x+(-2*t^4+2*t^3+10*t^2+6*t)*y := by
  have hh := spin_linear h t
  have he := spin_value h g
  simp only [ea,eb,es,spinHom,sub_add_cancel,add_sub_cancel_right] at hh ⊢
  unfold spinForm at he
  apply sub_eq_zero.mp
  apply int_cancel (n := 2) (by decide)
  push_cast
  linear_combination (t+1)^3*he+hh

def hom (r x t a b s y : R) :=
  768*a^4+a^3*r*(-768*x+288*y-192)+a^2*b*r*(-96*t*y+2112*t)+a^2*r^2*(-144*t^2*y-3072*t^2-1920*x)+
      a*b^2*r*(768*x-192)+a*b*r^2*(288*t*x+192*t*y-4992*t)+a*r^3*(2688*t^2+x*(1248*t^2+1728)+
      y*(1152-768*t^2)+4224)+a*r*s*(48*t*y+1344*t)-192*b^3*r*t+b^2*r^2*(768*t^2+480*x-240*y+
      384)+b*r^3*(-384*t^3-3744*t*x-3456*t+y*(192*t^3-192*t))+b*r*s*(192*x+48*y+192)+
      r^4*(-1536*t^2+x*(960*t^2+960)+y*(192-1728*t^2)-1536)+r^2*s*(-576*t*x-3072*t)-192*s^2

-- Reduce the complete third polynomial by the radial and spin equations.
set_option maxHeartbeats 900000 in
theorem reduce (h : Null x y (ea t a) (eb t b) (es t s))
    (g : Identities x t a b s y d ap app sp dp) :
    4*mValue x t a b s y ap app sp = hom 1 x t a b s y := by
  obtain ⟨q,u,v⟩ := g
  dsimp only [qForm,sForm,dQ,mValue,hom,six,four] at q u v ⊢
  linear_combination 24*a*v-8*b*u+
    (48*a^2-72*a*b*t+60*a*x-12*a*y-240*a+24*ap+24*b^2+288*b*t-3*d*x^2*y+
      18*t^2*y-744*t^2-90*x^2+18*x*y-4*x-18*y+120)*q+
    (120*a^2*d*y+480*a^2-72*a*d*x*y+18*a*d*y^2+144*a*d*y-24*a*dp*y-1080*a*x+
      468*a*y-2352*a-24*b^2*d*y+336*b^2-6*b*d*t*y^2-144*b*d*t*y-180*b*t*y-624*b*t+
      3*d^2*x^2*y^2-18*d*t^2*y^2+744*d*t^2*y+90*d*x^2*y-36*d*x*y^2-8*d*x*y+18*d*y^2-120*d*y+
      1008*t^2-540*x*y-1080*x+108*y^2+48*y+768)*h.xx+
    (-648*a^2-168*a*b*t+72*a*t^2-108*a*y-976*a+192*b^2+36*b*t*y+664*b*t+
      108*t^2*y-4392*t^2-108*y+648)*h.xy+
    (24*a^2-24*a*b*t-36*a*t^2+36*a+36*b*t^3-36*b*t-144*t^2+144)*h.yy

theorem change_scale (r x t a b s y : R) :
    r^4*hom 1 x t a b s y = hom r x t (r*a) (r*b) (r^2*s) y := by
  unfold hom
  ring

-- Expand the weight-four term at the curve and collect its quadratic remainder.
set_option maxHeartbeats 900000 in
theorem linearize {A B S : R} (h : Null x y A B S) (t : R) :
    hom (t+1) x t (A+2*(t-1)) (B+4) (S-8*(3*t-1)) y = full t x y A B S := by
  simp only [hom,full,baseVal,tangent,value,dot]
  push_cast
  linear_combination (-768*A^2*t-768*A^2-6528*A*t^2-3840*A*t+2688*A+768*B^2*t+768*B^2+288*B*t^3+576*B*t^2+6432*B*t+
      6144*B+1248*t^5+3744*t^4-10272*t^3+10272*t^2+35520*t+12480)*h.xa+
    (2016*B*t^2+960*B*t-1056*B+192*S*t+192*S-3168*t^4-10656*t^3-288*t^2+288*t-6912)*h.xb+
    (-576*t^3-1152*t^2+192*t+768)*h.xs+
    (288*A^2*t+288*A^2-96*A*B*t^2-96*A*B*t-144*A*t^4-288*A*t^3+
      1200*A*t^2-384*A*t-1728*A-192*B*t^3+384*B*t^2+576*B*t+48*S*t^2+48*S*t-1344*t^5-2880*t^4+
      960*t^3+576*t^2+2688*t+4608)*h.ya+
    (-240*B*t^2-480*B*t-240*B+48*S*t+48*S+192*t^6+576*t^5+384*t^4+
      384*t^3-3648*t^2-5568*t-1536)*h.yb+
    (96*t^3+96*t+192)*h.ys+
    (768*A^2+5952*A*t-6336*A+2112*B*t^2+2112*B*t-3072*t^4-6144*t^3+22656*t^2-28416*t+19584)*h.aa+
    (-192*B*t-192*B+3456*t^3-9984*t^2-14976*t-1536)*h.ab+
    (1344*t^2+1344*t)*h.«as»+
    (-192*B*t^2-192*B*t+768*t^4+1536*t^3-1536*t^2-1536*t+768)*h.bb+
    (192*t+192)*h.bs+
    (-192)*h.ss

theorem pressure_value (h : Null x y (ea t a) (eb t b) (es t s))
    (g : Identities x t a b s y d ap app sp dp) :
    (t+1)^4*(4*mValue x t a b s y ap app sp) = full t x y (ea t a) (eb t b) (es t s) := by
  rw [reduce h g,change_scale]
  simpa only [ea,eb,es,sub_add_cancel,add_sub_cancel_right] using linearize h t

variable [Algebra ℂ R]

theorem normal_rows (D : Derivation ℂ R R) {m : R}
    (h : Null x y (ea t a) (eb t b) (es t s))
    (g : Identities x t a b s y d (D a) (D (D a)) (D s) dp)
    (hm : m = mValue x t a b s y (D a) (D (D a)) (D s))
    (hx : D x = (x-(a-b*t))*x) (ht : D t = b*(t^2-1))
    (hb : D b = s-(a-b*t)*b) (hy : D y = 2*(1-x-a)*y)
    (hr : D m = (4-2*a-4*(a-b*t)-x)*m) :
    ∃ V : Derivation ℂ R R, Flow V t x y (ea t a) (eb t b) (es t s) ∧
      value t x y (ea t a) (eb t b) (es t s) pressure = 0 := by
  let V := (2*(t+1)) • D
  have hv (z : R) : V z = 2*(t+1)*D z := rfl
  have hf : Flow V t x y (ea t a) (eb t b) (es t s) := by
    refine ⟨?_,?_,?_,?_,?_,?_,(mul_comm _ _).trans h.xb,(mul_comm _ _).trans h.yb,
      (mul_comm _ _).trans h.ab,h.bb,h.bs⟩
    · rw [hv,ht,eb]; ring
    · rw [hv,hx]
      exact flow_x h
    · rw [hv,hy]
      exact flow_y h
    · rw [hv]
      simp only [ea,map_add,map_sub,D.leibniz,smul_eq_mul,D.map_one_eq_zero,
        show D 2 = 0 from D.map_natCast 2,ht]
      convert flow_a h g using 1 <;> (try unfold ea) <;> ring
    · rw [hv]
      simp only [eb,map_add,map_sub,D.leibniz,smul_eq_mul,D.map_one_eq_zero,
        show D 4 = 0 from D.map_natCast 4,ht,hb]
      convert flow_b h using 1 <;> (try unfold eb) <;> ring
    · rw [hv]
      simp only [es,pow_two,map_add,map_sub,D.leibniz,smul_eq_mul,D.map_one_eq_zero,
        show D 3 = 0 from D.map_natCast 3,show D 8 = 0 from D.map_natCast 8,ht]
      convert flow_s h g using 1 <;> (try unfold es) <;> ring
  refine ⟨V,hf,hf.first h ?_⟩
  have he : full t x y (ea t a) (eb t b) (es t s) = (t+1)^4*(4*m) := by
    rw [hm]
    exact (pressure_value h g).symm
  rw [he,hv]
  simp only [variation,ea,eb,show (t+1)^4 = (t+1)*(t+1)*(t+1)*(t+1) by ring,
    D.leibniz,map_add,D.map_one_eq_zero,show D 4 = 0 from D.map_natCast 4,smul_eq_mul,ht,hr]
  ring

end

end QS.ParticularAlg.Fast.Branch.Signed.Normal
