module

public import QS.Proofs.PlaceMixtureLineRows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Interpretation of the two order-two identities on the linear jet.
The same three scalar equations serve K and P with no appeal to a
common limit across classes. -/

public section

namespace QS.PressurePlace.LiftJet.Line.Mix

open Pole Formula Cert Face Rows Bounded
open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {A r : ℂ} {t : Triple ℂ}

variable (l : Data h v x p Y e A r t)
include l

theorem Data.error : ric.val (args e A r t) = 0 ∧ tiltEq.val (args e A r t) = 0 := by
  have hr := l.chart.ric
  norm_num at hr
  have hn : 24*A^2+1 ≠ 0 := by rcases l.hy with h|h <;> rw [h] <;> norm_num
  have ht := (second_values l.hy l.hb l.chart).2.1
  rw [tilt,eq_div_iff (by simp [hn])] at ht
  norm_num [ric,tiltEq,N,W,Z,val_sc,val_subF,val_sqF,val_power,val,I.gap,args,alpha,point]
  constructor
  · linear_combination e 2^2*hr
  linear_combination e 2^2*ht

theorem Data.remove {q : Formula} {a b d i : ℤ} {u w U g : Formula}
    (hc : q.val (args e A r t) = 0)
    (hu : (mCheck d u w U q g a).val (args e A r t) = 0) (ha : (a:ℂ) ≠ 0)
    {u' w' U' g' : Formula}
    (hv : (nCheck i u' w' U' q g' b).val (args e A r t) = 0) (hb : (b:ℂ) ≠ 0) :
    g.val (args e A r t) = 0 ∧ g'.val (args e A r t) = 0 := by
  obtain ⟨hr,ht⟩ := l.error
  obtain ⟨hm,hn⟩ := l.eqs
  have hA : alpha.val (args e A r t) ≠ 0 := l.chart.src.na
  simp only [mCheck,nCheck,correct,val_sc,val_subF,val,hm,hn,hr,ht,hc,
    mul_zero,zero_add,zero_sub,neg_eq_zero,mul_eq_zero,ha,hb,hA,false_or] at hu hv
  exact ⟨hu,hv⟩

theorem Data.special :
    linearM (A^2) (e 27-e 25) (e 2*e 35) (3*e 25+4*e 30) (e 2*r) (e 25) (e 2^4) (e 2*e 36) ∧
    linearN (A^2) (e 27-e 25) (e 2*e 35) (e 2*r) (e 2^4) := by
  let a := args e A r t
  have hc := line_c l
  have hi : e 3 = (e 2)⁻¹ := eq_inv_of_mul_eq_one_right l.chart.src.inv
  rcases l.hy with h|h
  · have check {g : Formula} (hg : Rule.check (spinChecks (-1) 9) g = true) :=
      Rule.check_ok hg a l.chart.src.inv (by
        simp [spinChecks,Rule.Good,a,args,point,h]; norm_num)
    norm_num [linearM,linearN,linearC,h,div_eq_mul_inv] at hc ⊢
    have hh : cL.val a = 0 := by
      norm_num [cL,cEq,C,H,pair,tri,W,Z,I.gap,val_power,val_sc,val_subF,val,a,args,point,hi]
      linear_combination hc
    obtain ⟨hm,hn⟩ := l.remove hh (check mL_ok) (by norm_num) (check nL_ok) (by norm_num)
    norm_num [mL,nL,nEq,C,pair,lin,tri,W,Z,N,F₄,I.gap,val_sqF,val_power,val_sc,val_subF,val,
      args,point] at hm hn
    exact ⟨by linear_combination hm,by linear_combination hn⟩
  have check {g : Formula} (hg : Rule.check (spinChecks 5 583) g = true) :=
    Rule.check_ok hg a l.chart.src.inv (by
      simp [spinChecks,Rule.Good,a,args,point,h]; norm_num)
  norm_num [linearM,linearN,linearC,h,div_eq_mul_inv] at hc ⊢
  have hh : cR.val a = 0 := by
    norm_num [cR,cEq,C,H,pair,tri,W,Z,I.gap,val_power,val_sc,val_subF,val,a,args,point,hi]
    linear_combination hc
  obtain ⟨hm,hn⟩ := l.remove hh (check mR_ok) (by norm_num) (check nR_ok) (by norm_num)
  norm_num [mR,nR,nEq,C,pair,lin,tri,W,Z,N,F₄,I.gap,val_sqF,val_power,val_sc,val_subF,val,
    args,point] at hm hn
  exact ⟨by linear_combination hm,by linear_combination hn⟩

omit l in
theorem test : LinearTest := by
  intro d S s a v y hv hk hl
  obtain ⟨A,r,t,rfl,l⟩ := at_orbit a hv hk hl
  refine ⟨(d.profiles.n:ℂ)*r,(limit_const v _).mul l.lim hv,?_⟩
  have ⟨hm,hn⟩ := l.special
  have hc := line_c l
  have he (i : ℕ) (hi : i < 39) : Lift.coefficients d s i = constants d s i := by
    unfold Lift.coefficients Lift.args
    rw [ite_eq_right (by omega)]
    rfl
  simp only [he 2 (by decide),he 27 (by decide),he 25 (by decide),he 32 (by decide),
    he 35 (by decide),he 30 (by decide),he 36 (by decide)] at hc hm hn
  constructor <;> unfold delta <;> rw [Complex.ofReal_sub]
  · exact hc
  · exact hm
  exact hn

end QS.PressurePlace.LiftJet.Line.Mix
