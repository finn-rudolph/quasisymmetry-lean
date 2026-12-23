module

public import QS.Lib.IndependentClockExclusionObserveProfile
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Scale separately by the possible poles of v and g = T².
Use h−v = ell−x *before* specializing the quadratic term in Q. -/

@[expose] public section

namespace QS.ClockExclusion

open ActiveClock MomentField

noncomputable section

namespace Bounds

variable {K : Type*} [Field K]

def Q (a x v h dv dh g i r l : K) :=
  (a*i-6*x*v+2*dv)*r+g*(-2*i-4*x*v-4*x*h+16*h*(l-x)+8*dh)

def C (a x v h dv dh g i r : K) :=
  (a*i^2-10*x*v*i+8*v^2+4*dv*i+(2*v-x*i)*h-h^2-dh*i)*r -
    2*g*((5*x^2-1)*i+13*x*h)*i

variable {o : K → ℚ} {p : IsOrder o}
  {a x v h dv dh g i r l : K} {a' x' v' h' dv' dh' g' i' r' l' : Out p}

theorem q_limit (ha : Special p a a') (hx : Special p x x') (hv : Special p v v')
    (hh : Special p h h') (hd : Special p dv dv') (he : Special p dh dh')
    (hg : Special p g g') (hi : Special p i i') (hr : Special p r r') (hl : Special p l l') :
    Special p (Q a x v h dv dh g i r l) (Q a' x' v' h' dv' dh' g' i' r' l') := by
  unfold Q
  repeat' first | assumption | apply Special.add | apply Special.sub | apply Special.mul |
    apply Special.neg | apply Special.num

theorem c_limit (ha : Special p a a') (hx : Special p x x') (hv : Special p v v')
    (hh : Special p h h') (hd : Special p dv dv') (he : Special p dh dh')
    (hg : Special p g g') (hi : Special p i i') (hr : Special p r r') :
    Special p (C a x v h dv dh g i r) (C a' x' v' h' dv' dh' g' i' r') := by
  unfold C
  repeat' first | assumption | apply Special.add | apply Special.sub | apply Special.mul |
    apply Special.pow | apply Special.one | apply Special.num

end Bounds

namespace Site.Fibre.Watch

variable {u : Site} {f : Fibre u} (p : Watch f)

open Bounds

def a := p.ι (6*u.offset+3-6*orientation f.r*u.B₁₁)

variable {i r : u.Res} {v h dv dh g i' r' l : p.L}

theorem q (hv : Special p.ho (f.v*i) v) (hh : Special p.ho (f.h*i) h)
    (hd : Special p.ho (f.D f.v*i) dv) (he : Special p.ho (f.D f.h*i) dh)
    (hg : Special p.ho (f.y^2*r) g) (hi : Special p.ho i i') (hr : Special p.ho r r')
    (hl : Special p.ho f.ell l) : Q p.a 1 v h dv dh g i' r' l = 0 := by
  apply (q_limit p.profile p.tilt hv hh hd he hg hi hr hl).drop
  have ht := f.q_balance
  unfold Q
  unfold qBalance at ht
  rw [show f.ell-f.x = f.h-f.v by unfold Fibre.h; ring]
  linear_combination i*r*ht

theorem c (hn : f.y ≠ 0) (hv : Special p.ho (f.v*i) v) (hh : Special p.ho (f.h*i) h)
    (hd : Special p.ho (f.D f.v*i) dv) (he : Special p.ho (f.D f.h*i) dh)
    (hg : Special p.ho (f.y^2*r) g) (hi : Special p.ho i i') (hr : Special p.ho r r') :
    C p.a 1 v h dv dh g i' r' = 0 := by
  apply (c_limit p.profile p.tilt hv hh hd he hg hi hr).drop
  have ht := f.c_balance hn
  unfold C
  unfold cBalance at ht
  linear_combination i^2*r*ht

end Site.Fibre.Watch
end
end QS.ClockExclusion
