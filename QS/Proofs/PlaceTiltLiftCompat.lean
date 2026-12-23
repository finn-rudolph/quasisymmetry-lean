module

public import QS.Proofs.PlaceTiltLiftFirst
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Interpretation of the first compatibility test on the actual
extended profile vector. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Bounded

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {A : ℂ} {b : Triple ℂ}

def p₁ (e : ℕ → ℂ) (A : ℂ) (b : Triple ℂ) := point e A 0 1 nil nil b

theorem leadingM (l : Base h v x p Y e A 0) :
    let E := e 27 - e 25
    3144*(A^2)^2 + 476*A^2 + 17 + (12*E - (18 + 240*A^2))*E -
      6*e 26^2 + 2*(e 32*e 3) - 6*e 28 + 6*e 30 = 0 := by
  have em := checked_ok line_const_check (args e 1 Complex.I A 0 0) (by simp [args]) l.inv Complex.I_sq
  rw [line_match (t := 0) (d := A) (by simp [zeroF, val]) rfl,l.M,lineConst,val] at em
  have h₀ := (mul_eq_zero.mp em.symm).resolve_left (by norm_num [val,args,power,l.na])
  have hd : (add sideD (add (c (-8)) (mul (c (-80)) (power (Formula.x 4) 2)))).val
      (args e 1 Complex.I A 0 0) = 0 := by
    norm_num only [sideD,highParam,val,val_power,args]
    linear_combination l.D
  rw [val,val,hd,mul_zero,zero_add,val] at h₀
  have hh := (mul_eq_zero.mp h₀).resolve_left (by norm_num [val])
  norm_num only [linePart,lineE,val,val_power,tri,args] at hh
  dsimp only
  linear_combination hh

theorem pivots (l : Chart h v x p Y e 0 0 k⁻¹ A 0 nil nil b 1 1 0 0) :
    b.V = 2*b.X ∧ e 2*e 26 = (52*A^2+1)*b.X := by
  have hv : b.V = 2*b.X := by simpa [l.src.na,sub_eq_zero,one_add_one_eq_two] using l.ric
  have hfit : Model.Fit h x p Y lead (p₁ e A b) e (Rep v 0 0 k⁻¹) := by
    refine l.fit (by simp [val]) (by simp [val]) (by simp [val]) (by simp [val])
      rfl (by simp [val]) rfl rfl ?_ (params l.src)
    simp [Triple.atC,elim,val,p₁,point,one_add_one_eq_two,← hv]
  have hq := hfit.vanish I.q_bound l.src.q
  have he := Rule.check_ok q_one (p₁ e A b) l.src.inv (by simp)
  rw [val_subF,hq,zero_sub,neg_eq_zero,val_sc,val] at he
  norm_num [pivot,val_sc,val_sqF,val_subF,val,p₁,point,alpha,l.src.na,sub_eq_zero] at he
  exact ⟨hv,he⟩

theorem params_one (l : Base h v x p Y e A 0)
    (hb : e 2*e 26 = (52*A^2+1)*b.X) :
    Parameters e (p₁ e A b) parOne := by
  have hB : B.val (p₁ e A b) = e 26 := by
    norm_num [B,pivot,alpha,p₁,point,val_sqF,val_sc,val]
    rw [← hb,mul_left_comm,← mul_assoc,l.inv,one_mul]
  intro i hi
  unfold parOne
  split
  · subst i; exact hB
  split
  · subst i
    have hc := l.chief
    norm_num [chiefParam,val] at hc
    simp only [c03,val_subF,val_sc,val_sqF,val,hB,I.gap]
    norm_num [alpha,p₁,point,val]
    linear_combination -hc/4 + e 26*l.D/4
  split
  · subst i
    simp only [c30,val_subF,val_sc,val_sqF,val,hB,I.gap,tri,val_power]
    norm_num [alpha,p₁,point,val]
    linear_combination leadingM l/6
  exact params l i hi

theorem first_compat (hy : casesY (A^2))
    (l : Chart h v x p Y e 0 0 k⁻¹ A 0 nil nil b 1 1 0 0) :
    e 26 = 0 ∧ b.X = 0 ∧ b.V = 0 := by
  obtain ⟨hv,hb⟩ := pivots l
  let a := p₁ e A b
  have hfit : Model.Fit h x p Y one a e (Rep v 0 0 k⁻¹) := by
    refine l.fit (by simp [val]) (by simp [val]) (by simp [val]) (by simp [val])
      rfl (by simp [val]) rfl rfl ?_ (params_one l.src hb)
    simp [Triple.atC,elim,val,a,p₁,point,one_add_one_eq_two,← hv]
  have hm := hfit.vanish m_bound l.src.m
  have hn := hfit.vanish n_bound l.src.n
  have hz : b.X = 0 := by
    rcases hy with hy | hy
    · have hcheck {g : Formula} (hg : Rule.check (checks (-1) 9) g = true) :=
        Rule.check_ok hg a l.src.inv (by
          simp [checks,Rule.Good,a,p₁,point,hy]; norm_num)
      have m := hcheck m_left
      have n := hcheck n_left
      rw [val,val_sc,hm,mul_zero,zero_add] at m
      rw [val,hn,zero_add] at n
      norm_num only [factor,I.gap,val_sc,val_subF,val_power,val,a,p₁,point,alpha] at m n
      apply mul_left_cancel₀ (pow_ne_zero 6 l.src.na)
      linear_combination (2*n/48 - A^3*m)/52675
    · have hcheck {g : Formula} (hg : Rule.check (checks 5 583) g = true) :=
        Rule.check_ok hg a l.src.inv (by
          simp [checks,Rule.Good,a,p₁,point,hy]; norm_num)
      have m := hcheck m_right
      have n := hcheck n_right
      rw [val,val_sc,hm,mul_zero,zero_add] at m
      rw [val_subF,val_sc,hn,mul_zero,zero_sub,neg_eq_zero] at n
      norm_num only [factor,I.gap,val_sc,val_subF,val_power,val,a,p₁,point,alpha] at m n
      apply mul_left_cancel₀ (pow_ne_zero 6 l.src.na)
      linear_combination (A^3*m/9 - 106*n/7632)/8831969
  rw [hz,mul_zero] at hb hv
  exact ⟨(mul_eq_zero.mp hb).resolve_left l.src.motion.nn,hz,hv⟩

end
end QS.PressurePlace.LiftJet.Line.Bounded
