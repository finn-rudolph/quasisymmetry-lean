module

public import QS.Proofs.AngularHOneRows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The c and ℓY coefficients of each corrected row are needed only
on the moving tilt curve. The terms in c² and cY drop out there. -/

@[expose] public section

namespace QS.AngularHOne.Frame

open ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  (p : Frame A) (D : Derivation ℂ A A) (r : Profile)

def radial := 8*D p.a + qForm p.x p.t p.a p.b p.y (algebraMap ℂ A r.d)
def angular := 24*D p.s + sForm p.x p.t p.a p.b p.s p.y (algebraMap ℂ A r.d) (D p.a)

def qC := 4*algebraMap ℂ A r.Z*p.l*(p.b-3)
def qL := -4*p.x*algebraMap ℂ A r.K
def sC := algebraMap ℂ A r.Z*p.l*(-504+472*p.a-764*p.x*p.a-648*p.x^2+676*p.x) +
    algebraMap ℂ A r.I*(192*p.a*p.x+120*p.x^2)
def sL := 60*algebraMap ℂ A r.K*(p.x^2-2*p.x)
def mC := algebraMap ℂ A r.Z*p.l*(p.a*(-1092*p.x^2+1104*p.x-7168)-2388*p.x^2-224*p.x-96) +
    algebraMap ℂ A r.I*(p.a*(-48*p.x^2+912*p.x+3264)+528*p.x^2+1104*p.x)
def mL := algebraMap ℂ A r.K*p.x*(180*p.x^2-232*p.x+288)

def Compare (v a b : A) := ∃ e f : A, v = p.c*a+p.l*p.y*b+p.c*p.c*e+p.c*p.y*f

variable {p D r} {v a b : A}

theorem Compare.zero (q : p.Compare v a b) : p.reduce v = 0 := by
  obtain ⟨e,f,rfl⟩ := q
  simp only [map_add,map_mul,p.red_c,p.red_y,mul_zero,zero_mul,add_zero]

theorem Compare.project (q : p.Compare v a b)
    {u w : A} (h : p.reduce a = p.reduce u) (k : p.reduce b = p.reduce w) :
    p.proj v = p.proj (p.c*u+p.l*p.y*w) := by
  obtain ⟨e,f,rfl⟩ := q
  rw [map_add,map_add,map_add,p.drop p.small_c h,p.drop p.small_l k,
    map_mul _ (p.c*p.c),p.cc,map_mul _ (p.c*p.y),p.cy,zero_mul,zero_mul,add_zero,add_zero,map_add]

theorem Compare.q (q : p.Compare (p.radial D r) a b)
    (h : p.reduce a = p.reduce (p.qC r)) (k : p.reduce b = p.reduce (p.qL r)) :
    p.proj (p.radial D r) = p.proj (p.qErr r) := by
  rw [q.project h k]
  congr 1
  unfold qC qL qErr z Frame.k
  ring

theorem Compare.s (q : p.Compare (p.angular D r) a b)
    (h : p.reduce a = p.reduce (p.sC r)) (k : p.reduce b = p.reduce (p.sL r)) :
    p.proj (p.angular D r) = p.proj (p.spinErr r) := by
  rw [q.project h k]
  congr 1
  unfold sC sL spinErr z Frame.h Frame.k
  ring

theorem Compare.m (q : p.Compare (-v) a b)
    (h : p.reduce a = p.reduce (p.mC r)) (k : p.reduce b = p.reduce (p.mL r)) :
    p.proj (v+p.extra r) = 0 := by
  have he := q.project h k
  rw [show p.c*p.mC r+p.l*p.y*p.mL r = p.extra r by unfold mC mL extra z Frame.h Frame.k; ring,
    map_neg] at he
  rw [map_add,← he,add_neg_cancel]

end
end QS.AngularHOne.Frame
