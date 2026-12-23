module

public import QS.Proofs.PlaceMixtureFirst
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The special b₂₀ value required for J's 5/2 projection. -/

public section

namespace QS.PressurePlace.LiftJet.Spin

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t : ℂ}

theorem Common.quarter (l : Common h v x p Y e j t .full) (hg : t^2 = -1/4) :
    Case.full.p₁ (t^2) e = 5/6 ∧ e 25 = 89/192-3*(e 35*e 2)/4 := by
  have he := l.unit_d rfl
  rw [hg] at he
  have hd : coef e = 25/12 := by linear_combination -2*he/3
  have hp : Case.full.p₁ (t^2) e = 5/6 := by norm_num [Case.p₁,hg,hd]
  have hD : 2*e 25 + e 37 = 5/12 := by rw [l.dval,hg,hd]; norm_num
  have hC := l.cubic
  rw [Case.shift,hg] at hC
  have m := l.initial
  rw [Case.u₁,hp,show Case.full.x₁ = 2 by norm_num [Case.x₁,Case.speed]] at m
  have hf : Model.Fit h x p Y full (args e j t 1 (5/6) (5/6)) e (Proj h v k⁻¹) :=
    m.fit (by norm_num [val]) rfl rfl
  have hm := hf.vanish m_bound l.rows.m
  have hL := l.legal 1 (5/6) (5/6)
  have hL' : Legal (args e j t 1 (5/6) (5/6)) 4 :=
    ⟨hL.hn,hL.hb,hL.hj,by norm_num [args,hg]⟩
  have hv := hL'.ok quarterM_check
  -- Rewrite the evaluation equations explicitly, keeping the large M row under hm.
  simp -implicitDefEqProofs only [val_subF,val_sc,M₁,val.eq_2,val.eq_4,hm,
    mul_zero,zero_sub,neg_eq_zero] at hv
  have h₀ : quarterMVal.val (args e j t 1 (5/6) (5/6)) = 0 := by
    norm_num -implicitDefEqProofs [ng,val.eq_2,val.eq_4,args,l.H0,l.ht,l.rows.motion.nn] at hv
    exact hv
  norm_num -implicitDefEqProofs [quarterMVal,shift0,D0,sqF,JB,W,val_subF,val_sc,
    val.eq_1,val.eq_2,val.eq_3,val.eq_4,args,l.B0,l.sine,hD,hC] at h₀
  exact ⟨hp,by linear_combination -h₀/144⟩

end QS.PressurePlace.LiftJet.Spin
