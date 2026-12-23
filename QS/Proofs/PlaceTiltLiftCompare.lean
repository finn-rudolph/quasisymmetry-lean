module

public import QS.Proofs.PlaceTiltLiftNext
public import QS.Proofs.PlaceTiltLiftCompat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The two lifts at bounded spin. At a fixed square of the leading amplitude all poles have the
same spin limit and the same correction to k²(x−L), whether or not the signs agree. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Bounded

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {A S r : ℂ} {b c t : Triple ℂ}

theorem params_zero (l : Base h v x p Y e A 0) (hb : e 26 = 0) :
    Parameters e (point e A S r b c t) parZero := by
  intro i hi
  unfold parZero
  split
  · subst i; simp [val,hb]
  split
  · subst i
    have hc := l.chief
    norm_num [chiefParam,val,hb] at hc
    change e 29 = e 31
    linear_combination -hc/4
  split
  · subst i
    simp only [c30Zero,val_subF,val_sc,val_sqF,val,I.gap,tri,val_power]
    norm_num [alpha,point,val]
    have hm := leadingM l
    rw [hb] at hm
    linear_combination hm/6
  exact params l i hi

theorem spin_value (hy : casesY (A^2)) (hb : e 26 = 0)
    (l : Chart h v x p Y e 0 0 k⁻¹ A 0 nil nil ⟨0,0,r⟩ 1 1 0 0) :
    r = spin e (A^2) := by
  let a := p₁ e A ⟨0,0,r⟩
  have ha := l.src.na
  have hn := l.src.motion.nn
  have hfit : Model.Fit h x p Y atOne a e (Rep v 0 0 k⁻¹) := by
    refine l.fit (by simp [val]) (by simp [val]) (by simp [val]) (by simp [val])
      rfl (by simp [val]) rfl rfl ?_ (params_zero l.src hb)
    simp [Triple.atC,spinCol,val,a,p₁,point]
  have hc := hfit.vanish I.c_bound l.src.C
  rcases hy with hy | hy
  · have H := Rule.check_ok spin_left a l.src.inv (by
      simp [spinChecks,Rule.Good,a,p₁,point,hy]; norm_num)
    rw [val,val_sc,val,hc,mul_zero,mul_zero,zero_add,val_sc,val,val_power] at H
    have hh := (mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (by norm_num))).resolve_left
      (by simp [val,alpha,a,p₁,point,ha])
    norm_num only [spinLeft,spinExpr,val_sc,val_subF,val_sqF,val,tri,val_power,I.gap,a,p₁,point] at hh
    rw [spin,ite_eq_left hy]
    unfold spinValue
    rw [eq_div_iff (by simp [hn])]
    linear_combination hh
  · have H := Rule.check_ok spin_right a l.src.inv (by
      simp [spinChecks,Rule.Good,a,p₁,point,hy]; norm_num)
    rw [val_subF,val_sc,val,hc,mul_zero,mul_zero,zero_sub,neg_eq_zero,val_sc,val,val_power] at H
    have hh := (mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (by norm_num))).resolve_left
      (by simp [val,alpha,a,p₁,point,ha])
    norm_num only [spinRight,spinExpr,val_sc,val_subF,val_sqF,val,tri,val_power,I.gap,a,p₁,point] at hh
    rw [spin,ite_eq_right (by rw [hy]; norm_num)]
    unfold spinValue
    rw [eq_div_iff (by simp [hn])]
    linear_combination hh

theorem second_values (hy : casesY (A^2)) (hb : e 26 = 0)
    (l : Chart h v x p Y e k⁻¹ 0 (k⁻¹^2) A 0 ⟨0,0,r⟩ nil t 2 0 1 0) :
    t.U = 0 ∧ A*t.X = tilt e (A^2) r ∧ t.X - t.V = diff e (A^2) r * A := by
  let a := point e A 0 2 ⟨0,0,r⟩ nil t
  have ha := l.src.na
  have hfit : Model.Fit h x p Y atTwo a e (Rep v k⁻¹ 0 (k⁻¹^2)) := by
    refine l.fit (by norm_num [val]) (by simp [val]) (by simp [val]) (by simp [val])
      rfl (by simp [val]) ?_ rfl rfl (params_zero l.src hb)
    simp [Triple.atC,spinCol,val,a,point]
  have hq := hfit.vanish I.q_bound l.src.q
  have hc := hfit.vanish I.c_bound l.src.C
  have eq := Rule.check_ok q_two a l.src.inv (by simp)
  have ec := Rule.check_ok c_two a l.src.inv (by simp)
  rw [val_subF,hq,zero_sub,neg_eq_zero] at eq
  rw [val_subF,hc,zero_sub,neg_eq_zero] at ec
  norm_num only [c₂,q₂,val_sc,val_subF,val_sqF,val,I.gap,alpha,a,point] at eq ec
  have hn : 288*A^2+25 ≠ 0 ∧ 24*A^2+1 ≠ 0 := by
    rcases hy with hy | hy <;> rw [hy] <;> norm_num
  have hr := l.ric
  norm_num at hr
  have hx : A*t.X = tilt e (A^2) r := by
    rw [tilt,eq_div_iff (by simp [hn.2])]
    linear_combination -eq - (128*A^2+4)*hr
  refine ⟨by simpa [ha,hn.1] using ec,hx,?_⟩
  rw [diff,← hx,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ ha)]
  linear_combination -A*hr

end
end QS.PressurePlace.LiftJet.Line.Bounded
