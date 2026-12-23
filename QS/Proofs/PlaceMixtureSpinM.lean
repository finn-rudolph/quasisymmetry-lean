module

public import QS.Proofs.PlaceMixtureSinusoid
public import QS.Proofs.PlaceMixtureCompare
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The two order-one M equations of J. These identify the scalar
profiles needed by the last sinusoid elimination. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

def fullMVal :=
  let v := add (sc (-6) (sqF D0)) (mul D0 (add (sc 418 G) (c 38)))
  let w := add (sc (-18) (add (sc 2 (x 25)) JB)) (sc (-144) shift0)
  let q := subF (add (sc 364 (sqF G)) (add (sc 172 G) (c 1)))
    (mul D0 (add (sc 6 G) (c 3)))
  let p := add (sc (-2776) (sqF G)) (add (sc (-842) G) (c (-38)))
  add (add (add v w) (sc (-36) (mul W (add G (c 1))))) (add (mul (x 10) q) p)

def slowMVal :=
  let v := add (sc (-81) (sqF D0)) (sc (-5111) D0)
  let w := add (sc (-280) (add (sc 2 (x 25)) JB)) (sc (-2268) shift0)
  let q := add (mul (x 11) (add (sc (-36) D0) (c (-2196))))
    (mul (x 10) (add (sc 162 D0) (c 11106)))
  add (add (add v w) (sc (-336) W)) (add q (c (-20268)))

theorem fullM_ok : check 0 (subF (M₁ full) (sc 6
    (mul ng (subF (mul (x 2) fullMVal) (sc 48 (x 32)))))) = true := by
  decide +kernel

theorem slowM_ok : check 1 (subF (sc 3 (M₁ slow))
    (mul ng (subF (mul (x 2) slowMVal) (sc 756 (x 32))))) = true := by
  decide +kernel

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t : ℂ}

theorem Common.full_B (l : Common h v x p Y e j t .full) :
    let P := Case.full.p₁ (t^2) e
    let g := t^2
    72*e 25 = -162*P*g^2-111*P*g-3*P-72*(e 35*e 2)*(g+1)+59*g^2+70*g+35 := by
  intro P g
  have m := l.initial
  rw [Case.u₁,show Case.full.x₁ = 2 by norm_num [Case.x₁,Case.speed]] at m
  have hf : Model.Fit h x p Y full (args e j t 1 P P) e (Proj h v k⁻¹) :=
    m.fit (by norm_num [val]) rfl rfl
  have hm := hf.vanish m_bound l.rows.m
  have he := (l.legal 1 P P).ok fullM_ok
  simp only [val_subF,val_sc,M₁,val,hm,mul_zero,zero_sub,neg_eq_zero] at he
  have hz : fullMVal.val (args e j t 1 P P) = 0 := by
    norm_num [ng,val,args,l.H0,l.ht,l.rows.motion.nn] at he
    exact he
  obtain ⟨hd,hp⟩ := l.full_law
  unfold Second.total at hd
  have hc := l.cubic
  rw [Case.shift] at hc
  norm_num [fullMVal,D0,shift0,JB,W,G,val_sc,val_subF,val_sqF,val,args,l.B0,l.sine,hd,hc] at hz
  change _ = 3/2+7*g/2-(g+1/2)*P at hd
  unfold P g at *
  linear_combination -2*hz+24*hp

theorem Common.slow_B (l : Common h v x p Y e j t .slow) :
    196*e 25 + 70*(e 35*e 2)+160*coef e-932 = 0 := by
  let P := Case.slow.p₁ (t^2) e
  let U := Case.slow.u₁ (t^2) e
  have m := l.initial
  rw [show Case.slow.x₁ = 3/2 by norm_num [Case.x₁,Case.speed]] at m
  have hf : Model.Fit h x p Y slow (args e j t 1 P U) e (Proj h v k⁻¹) :=
    m.fit (by norm_num -implicitDefEqProofs [val_sc,val.eq_2,args]) rfl rfl
  have hm := hf.vanish m_bound l.rows.m
  have he := (l.legal 1 P U).ok slowM_ok
  simp -implicitDefEqProofs only [val_subF,val_sc,M₁,val.eq_2,val.eq_4,hm,
    mul_zero,zero_sub,neg_eq_zero] at he
  have hz : slowMVal.val (args e j t 1 P U) = 0 := by
    norm_num -implicitDefEqProofs [ng,val.eq_2,val.eq_4,args,l.H0,l.ht,l.rows.motion.nn] at he
    exact he
  have hc := l.cubic
  rw [Case.shift] at hc
  have hg := l.hg (by decide)
  norm_num [Case.g] at hg
  have hd : 2*e 25+e 37 = 5-coef e := by
    have hg' := l.gap
    rw [Case.speed,l.B0,hg] at hg'
    unfold coef
    linear_combination 2*hg'
  norm_num -implicitDefEqProofs [slowMVal,D0,shift0,JB,W,val_sc,val_subF,val_sqF,
    val.eq_1,val.eq_2,val.eq_3,val.eq_4,args,l.B0,l.sine,hd,hc] at hz
  simp only [P,U,Case.p₁,Case.u₁] at hz
  linear_combination -7*hz/20

end
end QS.PressurePlace.LiftJet.Spin
