module

public import QS.Proofs.PlaceTiltLiftBothSecond
public import QS.Proofs.PlaceTiltLiftBothParams
import Mathlib.Tactic.IntervalCases

/-! Finish order two and instantiate the plan for all remaining orders. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Both

open Formula Cert Face Rows Taylor
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y f : F} {h : Curve F k} {a e : ℕ → ℂ}
  {A S d : ℂ} {m : ℕ} {r : ℚ} {t : Triple ℂ} {T : Plan}

theorem order_two (g : Ratio A S) (l : Base h v x p Y e A (A*S))
    (c : Candidate e (here e A S) A S atTwo)
    (j : Close v k x p Y (here e A S) atTwo 2) :
    gap₂.val (here e A S) = Δ e ∧ (current gap₂).val (here e A S) = e 36 := by
  let a := here e A S
  have hm := checked g l second_m
  have hn := checked g l second_n
  have mm := j.vanish g l c m_bound l.m
  have nn := j.vanish g l c n_bound l.n
  unfold atC at mm nn
  rw [val_subF,mm,zero_sub,neg_eq_zero,m₂,val_sc,val,val_sqF] at hm
  have ha : alpha.val a ≠ 0 := l.na
  have hb : balance.val a = 0 := by
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (by norm_num))).resolve_left
      (pow_ne_zero _ ha)
  have hc : (current D₀).val a = e 36 := by
    rw [balance,val,val_subF] at hb
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left (right_ne_zero_of_mul_eq_one l.inv))).symm
  rw [val_subF,nn,zero_sub,neg_eq_zero,n₂,val_sc,val,val_power,val,timesQ,val,hb,mul_zero,
    zero_add,timesQ,val,val,val_sqF,val_subF] at hn
  have hnum : (frac (-715198170247084832) 950251360062525).val a ≠ 0 := by
    norm_num [frac,val_sc,val,a,here,den]
  have hgap : gap₂.val a = D₀.val a := by
    have H₀ := (mul_eq_zero.mp hn).resolve_left (by norm_num)
    have H₁ := (mul_eq_zero.mp H₀).resolve_left (pow_ne_zero _ ha)
    have H₂ := (mul_eq_zero.mp H₁).resolve_left hnum
    exact (sub_eq_zero.mp ((mul_eq_zero.mp H₂).resolve_left (pow_ne_zero _ l.motion.nn))).symm
  refine ⟨hgap,?_⟩
  change (current gap₂).val a = _
  rw [← hc]
  simp only [current,val,timesQ,sqF,hgap]

def later (u : ℕ → Triple Formula) := plan gap₂ (current gap₂) u

theorem prepared (g : Ratio A S) (l : Base h v x p Y e A (A*S)) (hr : RealParams e)
    (u : ℕ → Triple Formula) :
    Candidate e (here e A S) A S (later u) ∧ Close v k x p Y (here e A S) (later u) 2 := by
  obtain ⟨c,j⟩ := start g hr l
  have c₂ : Candidate e (here e A S) A S atTwo := candidate g l c rfl rfl
  have j₁ := at_one c₂ j
  have j₂ := advance g l c₂ (solves g l second_motion) j₁
  obtain ⟨hd,hc⟩ := order_two g l c₂ j₂
  have hgap : D₀.val (here e A S) = gap₂.val (here e A S) := hd.symm
  refine ⟨candidate g l c hd hc, j₂.change ?_ ?_ ?_⟩
  all_goals
    intro i hi
    interval_cases i <;> first | rfl |
      simp only [atC,atTwo,later,plan,col,two,timesQ,val,hgap]

end
end QS.PressurePlace.LiftJet.Line.Both
