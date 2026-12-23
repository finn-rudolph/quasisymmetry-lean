module

public import QS.Proofs.PlaceSpinLiftSpinFit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Recover the profile conditions from first projections, with the
order-two Riccati constraint used only at the unit speed. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t X P U : ℂ} {b : Case}

def coef (e : ℕ → ℂ) := 2 - 4*e 25 + 2*e 27 - e 37

theorem Data.unit (l : Data h v x p Y e j t .full) (hn : eval (jet h x p Y e) exactN = 0) :
    e 32 = 0 ∧ (coef e - 3*j*e 26 + 9*t^2)*(2*t^2 - 1) + t^2 = 0 := by
  obtain ⟨X,P,U,m⟩ := l.coeff
  have hx : X = 2 := by
    have ht := m.tilt_eq
    norm_num [Case.speed] at ht
    exact ht
  subst X
  have hp := m.resonance
  subst U
  have hf : Model.Fit h x p Y full (args e j t 1 P P) e (Proj h v k⁻¹) :=
    m.fit (by norm_num [val]) rfl rfl
  obtain ⟨hQ,hC,hM,hN,hZ⟩ := extracted l.rows hn hf rfl
  have hL := l.legal 1 P P
  have hH := hL.ok full_h
  simp only [val,val_sc,hQ,hC,hM,hN,hZ,mul_zero,zero_add,add_zero] at hH
  have hh : e 32 = 0 := by
    norm_num [H,val,args,l.ht,l.rows.motion.nn] at hH
    exact hH
  have hd := hL.ok full_d
  simp only [val_subF,val_sc,val,hQ,hC,hZ,mul_zero,zero_sub,sub_zero] at hd
  have hc : (d Case.full.r).val (args e j t 1 P P) = coef e := by
    simp only [coef,d,val_subF,val_sc,val,Spin.gap,val_sqF,hL.speed]
    norm_num [args,Case.speed]
    have hg := l.gap
    rw [Case.speed] at hg
    linear_combination -2 * hg
  refine ⟨hh,?_⟩
  have ht : target.val (args e j t 1 P P) = 0 := by
    norm_num [H,val_sqF,val,args,hh,l.ht,l.rows.motion.nn] at hd
    exact hd
  simp only [target,val,val_sc,val_subF,hc,G,val_sqF,JB] at ht
  norm_num [args] at ht
  linear_combination ht

theorem Data.two_thirds (l : Data h v x p Y e j t .slow) (hn : eval (jet h x p Y e) exactN = 0) :
    e 32 = 0 := by
  obtain ⟨X,P,U,m⟩ := l.coeff
  have hx : X = 3/2 := by
    have hh := m.tilt_eq
    rw [Case.speed] at hh
    linear_combination 3*hh/4
  subst X
  have hf : Model.Fit h x p Y slow (args e j t 1 P U) e (Proj h v k⁻¹) :=
    m.fit (by norm_num [val_sc,val,args]) rfl rfl
  obtain ⟨hQ,hC,hM,hN,hZ⟩ := extracted l.rows hn hf rfl
  have hH := (l.legal 1 P U).ok slow_h
  simp only [val,val_sc,hQ,hC,hM,hN,hZ,mul_zero,zero_add,add_zero] at hH
  norm_num [H,val,args,l.ht,l.rows.motion.nn] at hH
  exact hH

end
end QS.PressurePlace.LiftJet.Spin
