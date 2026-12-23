module

public import QS.Lib.IndependentClockExclusionLinearProfile
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Two scalar eliminations. The simplified first scalar row forces
the shear to vanish. The last residual is independent of I₂. -/

@[expose] public section

namespace QS.ClockExclusion.Expansion

open Site

noncomputable section

def shear (k : ℂ) := 2*k^2+313*k+2996
def obstruction (k : ℂ) := 17*k^3 - 1652*k^2 - 48457*k - 292284

variable {u : Site} {i : Bool} (w : Expansion u i)

theorem constants : w.k+52 ≠ 0 ∧ shear w.k ≠ 0 ∧ w.k+24 ≠ 0 ∧ obstruction w.k ≠ 0 := by
  have h : w.k*Site.root i = 1 := w.root
  cases i
  · have hk : w.k = -9 := by
      simp only [Site.root,Bool.false_eq_true,ite_false] at h
      linear_combination -9*h
    rw [hk]
    norm_num [shear,obstruction]
  have hk : w.k = 583/5 := by
    simp only [Site.root,ite_true] at h
    linear_combination 583/5*h
  rw [hk]
  norm_num [shear,obstruction]

theorem shear_zero {k j E x B n L : ℂ}
    (hk : k ≠ 0) (hu : k+52 ≠ 0) (hj : k*j = 1) (hE : E = 3/2+20*j)
    (hx : x*(k+52) = B*k*n) (hl : (12*E-6-80*j)*B + 4*L = 0)
    (hm : 3*B*n*(54*E*k + 39*k + 614) + 108*k*L*n + 2*(2*x)*(6*k+1127+7660*j)
      - 2*x*(6*k-185-820*j) = 0) : 24*B*n*shear k = 0 := by
  have he : L = -(12*E-6-80*j)*B/4 := by linear_combination hl/4
  have hp : x = B*k*n/(k+52) := (eq_div_iff hu).mpr hx
  have hq : j = 1/k := (eq_div_iff hk).mpr (by rw [mul_comm,hj])
  rw [he,hp,hE,hq] at hm
  have hb : 24*B*n*shear k/(k+52) = 0 := by
    rw [← hm]
    unfold shear
    field_simp
    ring
  exact (div_eq_zero_iff.mp hb).resolve_right hu

def qValue (k E n X V : ℂ) :=
  -6*E*k*n^2-4*k*V-4*k*X+5*k*n^2-128*V+88*n^2

def residual (k E W n X V : ℂ) :=
  576*E^2*k^2*n^2-12*E*k*n^2*(224*k*W-196*k-2431)
  -4*V*(-216*E*k^2-6432*E*k+432*k^2*W-1212*k^2+13888*k*W+20315*k+144468)
  -4*X*(264*E*k^2+10080*E*k+496*k^2*W-252*k^2+1344*k*W+56887*k+843540)
  +2*n^2*(1088*k^2*W-1836*k^2+18816*k*W-65289*k-701216)

theorem residual_zero {k j E W n X V : ℂ}
    (hk : k ≠ 0) (hu : k+24 ≠ 0) (hj : k*j = 1) (hE : E = 3/2+20*j)
    (hv : V = 3*X+n^2) (hq : qValue k E n X V = 0)
    (hm : residual k E W n X V = 0) : -96*n^2*obstruction k = 0 := by
  have hx : X = -n^2*(k+20)/(2*(k+24)) := by
    apply (eq_div_iff (mul_ne_zero two_ne_zero hu)).mpr
    unfold qValue at hq
    rw [hv,hE] at hq
    linear_combination -hq/8 - 15*n^2*hj
  have h' : j = 1/k := (eq_div_iff hk).mpr (by rw [mul_comm,hj])
  rw [hv,hx,hE,h'] at hm
  have hb : -96*n^2*obstruction k/(k+24) = 0 := by
    rw [← hm]
    unfold residual obstruction
    field_simp
    ring
  exact (div_eq_zero_iff.mp hb).resolve_right hu

end
end QS.ClockExclusion.Expansion
