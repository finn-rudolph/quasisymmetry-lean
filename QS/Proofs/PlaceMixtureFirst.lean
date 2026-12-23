module

public import QS.Proofs.PlaceMixtureRank
public import QS.Proofs.PlaceMixtureFirstCheck
public import QS.Proofs.PlaceSpinLiftSpinApply
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Local data retained in both regular cases of J. We keep the
projected first coefficients even before ruling out fractional orders. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t X P U : ℂ} {b : Case}

def Case.shift (b : Case) (t : ℂ) : ℂ :=
  match b with
  | .full => (58*(t^2)^2+8*t^2+1)/6
  | .slow | .seven => 7/2

structure Common (h : Curve F k) (v : Valuation F ℤᵐ⁰) (x p Y : F)
    (e : ℕ → ℂ) (j t : ℂ) (b : Case) : Prop extends Data h v x p Y e j t b where
  allowed : b = .full ∨ b = .slow
  B0 : e 26 = 0
  H0 : e 32 = 0
  sine : e 31 = e 29
  cubic : e 28 = e 30 + b.shift t
  unit_d : b = .full → (coef e + 9*t^2)*(2*t^2-1)+t^2 = 0

def Case.x₁ (b : Case) : ℂ := 2/(2+b.speed)
def Case.p₁ (b : Case) (g : ℂ) (e : ℕ → ℂ) : ℂ :=
  match b with
  | .full => if 2*g+1 = 0 then
      (72*e 25 + 36*e 2*e 35 - 59/4)/12
    else (2*coef e + 19*g + 1)/(2*g+1)
  | .slow | .seven => (28*((28*e 2*e 35 + 35*coef e - 172)/56) - 63*coef e + 459)/126

def Case.u₁ (b : Case) (g : ℂ) (e : ℕ → ℂ) : ℂ :=
  match b with
  | .full => b.p₁ g e
  | .slow | .seven => (28*e 2*e 35 + 35*coef e - 172)/56

theorem Common.dval (l : Common h v x p Y e j t .full) :
    2*e 25 + e 37 = 1 - 6*t^2 - coef e := by
  have he := l.gap
  rw [Case.speed,l.B0] at he
  unfold coef
  linear_combination 2*he

theorem unit_first (l : Common h v x p Y e j t .full)
    (hq : (full.row 2 rowQ).val (args e j t 1 P P) = 0)
    (hm : (full.row 2 cleanM).val (args e j t 1 P P) = 0) :
    Case.full.p₁ (t^2) e = P := by
  have hn := l.rows.motion.nn
  have hL := l.legal 1 P P
  have hd := l.dval
  rw [Case.p₁]
  split
  · rename_i h
    have hg : t^2 = -1/2 := by linear_combination h/2
    have he := l.unit_d rfl
    rw [hg] at he hd
    have hD : 2*e 25 + e 37 = -1/4 := by linear_combination hd + he/2
    have hC := l.cubic
    rw [Case.shift,hg] at hC
    have hL' : Legal (args e j t 1 P P) 2 :=
      ⟨hL.hn,hL.hb,hL.hj,by norm_num [args]; linear_combination h⟩
    have hv := hL'.ok unitM_check
    simp only [val_subF,val_sc,M₁,val,hm,mul_zero,zero_sub,neg_eq_zero] at hv
    have h₀ : unitMVal.val (args e j t 1 P P) = 0 := by
      norm_num [ng,val,args,l.H0,l.ht,hn] at hv
      exact hv
    norm_num [unitMVal,shift0,D0,sqF,JB,W,val_subF,val_sc,val,args,l.B0,l.sine,hD,hC] at h₀
    linear_combination -h₀/6
  · rename_i h
    have hv := hL.ok firstQ_check
    simp only [val_subF,val_sc,Q₁,val,hq,mul_zero,zero_sub,neg_eq_zero] at hv
    have h₀ : unitQVal.val (args e j t 1 P P) = 0 := by
      norm_num [nng,ng,val,args,l.ht,hn] at hv
      exact hv
    norm_num [unitQVal,D0,JB,G,val_sqF,val_sc,val,args,l.B0,hd] at h₀
    rw [div_eq_iff h]
    linear_combination -h₀

theorem slow_first (l : Common h v x p Y e j t .slow)
    (hq : (slow.row 2 rowQ).val (args e j t 1 P U) = 0)
    (hc : (slow.row 3 rowC).val (args e j t 1 P U) = 0) :
    Case.slow.p₁ (t^2) e = P ∧ Case.slow.u₁ (t^2) e = U := by
  have hn := l.rows.motion.nn
  have hL := l.legal 1 P U
  have hg : t^2 = -1 := by simpa [Case.g] using l.hg (by decide)
  have he := l.gap
  rw [Case.speed,l.B0,hg] at he
  have hd : 2*e 25 + e 37 = 5-coef e := by unfold coef; linear_combination 2*he
  have hC := l.cubic
  rw [Case.shift] at hC
  have hu := hL.ok slowQ_check
  simp only [val_subF,val_sc,Q₁,val,hq,mul_zero,zero_sub,neg_eq_zero] at hu
  have hw := hL.ok slowC_check
  simp only [val_sc,C₁,val,hc,mul_zero,zero_add] at hw
  have h₀ : slowQVal.val (args e j t 1 P U) = 0 := by
    norm_num [nng,ng,val,args,l.ht,hn] at hu
    exact hu
  have h₁ : slowCVal.val (args e j t 1 P U) = 0 := by
    norm_num [ng,val,args,l.H0,l.ht,hn] at hw
    exact hw
  norm_num [slowQVal,slowCVal,shift0,D0,JB,W,val_subF,val_sc,val,args,l.B0,l.sine,hd,hC] at h₀ h₁
  have hU : (28*e 2*e 35 + 35*coef e - 172)/56 = U := by
    linear_combination -17*h₀/168 + h₁/24
  refine ⟨?_,hU⟩
  rw [Case.p₁,hU]
  linear_combination h₀/126

theorem Common.initial (l : Common h v x p Y e j t b) :
    Coeff h v x p Y e j t b b.x₁ (b.p₁ (t^2) e) (b.u₁ (t^2) e) := by
  obtain ⟨X,P,U,m⟩ := l.coeff
  have he := m.tilt_eq
  rcases l.allowed with rfl|rfl
  · have hx : X = 2 := by norm_num [Case.speed] at he; exact he
    subst X
    have hu := m.resonance
    subst U
    have hf : Model.Fit h x p Y full (args e j t 1 P P) e (Proj h v k⁻¹) :=
      m.fit (by norm_num [val]) rfl rfl
    have hQ := hf.vanish q_bound l.rows.q
    have hM := hf.vanish m_bound l.rows.m
    have hp : Case.full.p₁ (t^2) e = P := by
      exact unit_first l hQ hM
    norm_num [Case.x₁,Case.speed,Case.u₁,hp]
    exact m
  have hx : X = 3/2 := by rw [Case.speed] at he; linear_combination 3*he/4
  subst X
  have hf : Model.Fit h x p Y slow (args e j t 1 P U) e (Proj h v k⁻¹) :=
    m.fit (by norm_num [val_sc,val,args]) rfl rfl
  obtain ⟨hp,hu⟩ := slow_first l (hf.vanish q_bound l.rows.q) (hf.vanish c_bound l.rows.C)
  rw [hp,hu,show Case.slow.x₁ = 3/2 by norm_num [Case.x₁,Case.speed]]
  exact m

end
end QS.PressurePlace.LiftJet.Spin
