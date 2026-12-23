module

public import QS.Proofs.PlaceMixtureCrossRows
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Reject both first fractional terms. The two higher equations
at 5/2 are used together, without dividing by the variation. -/

public section

namespace QS.PressurePlace.LiftJet.Cross

open Formula Cert Face Rows

private theorem fifth_eq {A V Y p u : ℂ} (ha : A = 0) (hp : 5*p-6*u = 0)
    (hq : -490*A+405*V-162*Y+(135*p+594*u)*p-81*u^2 = 0)
    (hc : -990*A+1005*V-342*Y+(360*p+2854*u)*p-1542*u^2 = 0)
    (hm : -6240*A+6180*V-2292*Y+(1260*p+24324*u)*p-17567*u^2 = 0) :
    p = 0 ∧ u = 0 := by
  subst A
  have he : p = 6*u/5 := by linear_combination hp/5
  rw [he] at hq hc hm
  have hu : u^2 = 0 := by linear_combination (211*hq/27+3*hc-hm)/224
  rw [sq_eq_zero_iff] at hu
  exact ⟨by rw [he,hu]; ring,hu⟩

private theorem half_eq {A V Y p u t W B : ℂ} (ht : t^2 = -1/4) (hb : B = 89/192-3*W/4)
    (hp : 2*p-u = 0)
    (hr : -A + t*(4*p-4*u) = 0)
    (hq : 10*A-12*Y+t*(48*p-31*u) = 0)
    (hc : t*(288*A-288*V-528*Y)+(150*p+59*u-288*W*u) = 0)
    (hm : -395*A+432*V+792*Y+t*(968*p+217*u)-1296*W*(t*u) = 0)
    (hn : -29816*A+3024*V+16548*Y+t*(17136*p-40309*u)+
      W*(-768*A+192*Y+t*(31040*p-23536*u))+20736*B*(p*t) = 0) :
    p = 0 ∧ u = 0 := by
  have he : u = 2*p := by linear_combination -hp
  subst u B
  have ha : A = -4*p*t := by linear_combination -hr
  subst A
  have hy : Y = -9/2*p*t := by linear_combination -hq/12
  subst Y
  have hv : V = (8*W+19/36)*p*t := by
    linear_combination t*hc/72 - (17*p*t-4*V)*ht
  rw [hv] at hm hn
  have hpt : p*t = 0 := by linear_combination -(hn+6*hm)/9600
  have h0 : p = 0 := (mul_eq_zero.mp hpt).resolve_right (by
    intro ht0; rw [ht0] at ht; norm_num at ht)
  simp [h0]

variable {a : ℕ → ℂ}

theorem fifth_zero (l : Legal a 1) (ht : a 18 ≠ 0)
    (hi : firstQ.val a = 0) (hr : (ric false).val a = 0) (hq : (q false).val a = 0)
    (hc : (cRow false).val a = 0) (hm : (mRow false).val a = 0) : a 13 = 0 ∧ a 14 = 0 := by
  have h₀ := l.ok firstQ_ok
  have h₁ := l.ok ric₆_ok
  have h₂ := l.ok q₆_ok
  have h₃ := l.ok c₆_ok
  have h₄ := l.ok m₆_ok
  have hn := left_ne_zero_of_mul_eq_one l.hn
  simp only [val_subF,val_sc,val,hi,hr,hq,hc,hm] at h₀ h₁ h₂ h₃ h₄
  norm_num [val_subF,val_sc,val,n,t,val_sqF,hn,ht,tailF,P,U] at h₀ h₁ h₂ h₃ h₄
  norm_num [q₆,c₆,m₆,linear,quad,tailF,P,U,val_sqF,val_sc,val] at h₂ h₃ h₄
  exact fifth_eq (V := a 10) (Y := a 11) h₁ (by linear_combination h₀)
    (by linear_combination h₂) (by linear_combination h₃) (by linear_combination h₄)

theorem half_zero (l : Legal a 4) (hb : a 25 = 89/192-3*(a 35*a 2)/4)
    (hi : firstM.val a = 0) (hr : (ric true).val a = 0) (hq : (q true).val a = 0)
    (hc : (cRow true).val a = 0) (hm : (mRow true).val a = 0) (hz : nRow.val a = 0) :
    a 13 = 0 ∧ a 14 = 0 := by
  have h₀ := l.ok firstM_ok
  have h₁ := l.ok ric₅_ok
  have h₂ := l.ok q₅_ok
  have h₃ := l.ok c₅_ok
  have h₄ := l.ok m₅_ok
  have h₅ := l.ok n₅_ok
  have hn := left_ne_zero_of_mul_eq_one l.hn
  have hj : a 19 ≠ 0 := by intro h; have := l.hj; rw [h] at this; norm_num at this
  have ht := l.hg (by decide)
  norm_num at ht
  simp only [val_subF,val_sc,val,hi,hr,hq,hc,hm,hz] at h₀ h₁ h₂ h₃ h₄ h₅
  norm_num [val_sc,val,n,t,val_sqF,hn,hj,tailF,P,U] at h₀ h₁ h₂ h₃ h₄ h₅
  norm_num [r₅,q₅,c₅,m₅,n₅,pair,linear,tailF,P,U,n,t,Spin.W,val_subF,val_sc,val] at h₁ h₂ h₃ h₄ h₅
  exact half_eq (A := a 2*a 9) (V := a 2*a 10) (Y := a 2*a 11)
    (t := a 18) (by linear_combination ht/4) hb (by linear_combination h₀)
    (by linear_combination h₁) (by linear_combination h₂) (by linear_combination h₃)
    (by linear_combination h₄) (by linear_combination h₅)

end QS.PressurePlace.LiftJet.Cross
