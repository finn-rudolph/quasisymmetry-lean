module

public import QS.Proofs.PlaceTiltLiftBothSeries
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Interpretation of the finite checks. The two arguments D and H of
a plan stand for the profile difference and the fourth current. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Both

open Formula Cert Face Rows Taylor
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y f : F} {h : Curve F k} {a e : ℕ → ℂ}
  {A S d : ℂ} {m : ℕ} {r : ℚ} {t : Triple ℂ} {T : Plan}
  {D H : Formula} {u : ℕ → Triple Formula}

theorem checked (g : Ratio A S) (l : Base h v x p Y e A (A*S))
    {P : Formula} (hp : Rule.check mods P = true) : P.val (here e A S) = 0 := by
  refine Rule.check_ok hp _ l.inv ?_
  simp [mods,Rule.Good,here,g.a,den]
  norm_num
  exact g.s

theorem solves (g : Ratio A S) (l : Base h v x p Y e A (A*S))
    (ok : verify T m = true) : Solves (here e A S) T m := by
  simp only [verify,Bool.and_eq_true] at ok
  exact ⟨checked g l ok.1.1,checked g l ok.1.2,checked g l ok.2⟩

theorem K_val (c : FirstProfile e) :
    K₁.val (here e A S) = e 25 - Δ e := by
  rw [c.K]
  norm_num [K₁,k₁,timesQ,frac,den,W,n,w,val_sc,val,here]; ring

theorem G_val (c : FirstProfile e) :
    G₁.val (here e A S) = profile e := by
  rw [c.G]
  norm_num [G₁,g₁,timesQ,frac,den,W,n,w,val_sc,val,here]; ring

theorem R_val (c : FirstProfile e) (hD : D.val (here e A S) = Δ e) :
    (R D).val (here e A S) = e 32 * e 3 := by
  rw [R,timesQ,val,val_subF,val_subF,val_subF,G_val c,val_sc,K_val c,
    val_sc,val_sqF,hD,val_sc]
  norm_num [profile,c.B,frac,den,here,val_sc,val]
  ring

theorem candidate (g : Ratio A S) (l : Base h v x p Y e A (A*S))
    (c : FirstProfile e) (hD : D.val (here e A S) = Δ e)
    (hH : H.val (here e A S) = e 36) :
    Candidate e (here e A S) A S (plan D H u) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  intro i hi
  change (params D H i).val (here e A S) = e i
  have hr := R_val c hD
  have hk := K_val (A := A) (S := S) c
  unfold params
  split
  · subst i; rw [val,hk,hD,sub_add_cancel]
  split
  · subst i; simp [c.B,val]
  split
  · subst i; rw [val,hk,val_sc,hD]; unfold Δ; push_cast; ring
  split
  · subst i
    have hu := m_value g l
    rw [c.B] at hu
    norm_num only [val,val_sc,timesQ,frac,val_sqF,hD,hr,here,den,↓reduceIte]
    unfold Δ
    linear_combination -hu/86856
  split
  · subst i
    have hc := l.chief
    norm_num [chiefParam,val,c.B] at hc
    change e 29 = e 31
    linear_combination -hc/4
  split
  · subst i; rw [val,hr]
    change e 2 * (e 32 * e 3) = _
    rw [mul_left_comm,l.inv,mul_one]
  split
  · subst i; rw [val,hr,l.slot]
    change e 3 * (e 32 * e 3) = _
    ring
  split
  · subst i; exact hH
  split
  · subst i
    rw [val_subF,val_sc,hk]
    norm_num [frac,val_sc,val,here,den,Δ]
    linear_combination l.D + 20*g.g
  change here e A S i = e i
  unfold here
  split_ifs <;> first | omega | rfl

theorem at_one (cand : Candidate e (here e A S) A S (plan D H u))
    (j : Chart h v x p Y e 0 0 k⁻¹ A (A*S) nil nil (firstJet e S) 1 1 0 0) :
    Close v k x p Y (here e A S) (plan D H u) 1 := by
  apply Close.first cand j <;>
    norm_num [atC,plan,col,one,firstJet,timesQ,frac,den,s,val_sc,val,here] <;> ring

end
end QS.PressurePlace.LiftJet.Line.Both
