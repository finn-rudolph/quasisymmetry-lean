module

public import QS.Proofs.PlaceMixtureFastStep
public import QS.Proofs.ParticularPlaceHalf
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Interpretation of the C equation used to compare a fast pole with linear and bounded poles.
In particular the fast limit appearing here is never replaced by a
limit from linear tilt. -/

@[expose] public section

namespace QS.PressurePlace

open Pole Rows
open scoped LaurentSeries WithZero

noncomputable section

namespace Pole

def starCoef (p : PressureProfiles) : ℂ := 3*(p.b 2 0 : ℂ)+4*p.b 1 2

def FastFourth (d H W C : ℂ) : Prop :=
  180*(W+C)*(d+4)-38*d^3+455*d^2-612*d*H+2069*d-1296*H-74 = 0

end Pole

namespace LiftJet.I.Fourth

open Formula Cert Face

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {y A P t X V U H : ℂ}

variable (l : Chart h v x p Y e k⁻¹ (k⁻¹^2) (k⁻¹^3) y A P t 3 X V U 0 0 1)
include l

theorem fit (hb : e 26 = 0) (hd : coef e = 12*(e 27-e 25)+7) (hs : e 31 = e 29)
    (hu : Rep v k⁻¹ (k⁻¹^2) (k⁻¹^3) Y ⟨t,0,U,H⟩) :
    Low.Model.Fit h x p Y top (args e y A P t 3 U V H) e
      (Rep v k⁻¹ (k⁻¹^2) (k⁻¹^3)) := by
  let a := args e y A P t 3 U V H
  have hn := l.localData.motion.nn
  have hp (i : ℕ) (hi : i = 2 ∨ i = 3 ∨ 25 ≤ i) : (param i).val a = e i := by
    unfold param thirdParam I.param
    split_ifs
    · subst i; simp [val,hs,a,args]
    · subst i; simp [val,hb]
    · subst i
      simp only [val_subF,gap,val_sc,val]
      norm_num [a,args]
      unfold coef at hd
      linear_combination hd
    · subst i; simp [val,sqF,sq,a,args,l.localData.slot]
    exact arg_eq i hi
  have hx : X = -2*A*e 2^2 := by
    have hh := ric l
    unfold x₂ at hh
    apply mul_left_cancel₀ (y_ne l.ysq)
    linear_combination -hh/2
  refine ⟨l.localData.motion,Spec.action ?_ ?_,Spec.short l.localData.sz l.short,hp,?_,?_,?_⟩
  · simpa [top,val] using l.frame
  · simpa [top,J.atC,val] using l.z
  · simp only [top,pow_one,J.atC,val_sc,val_sqF,val]
    norm_num [args,mul_assoc,div_mul_cancel₀ _ hn]
    simpa [x₂,hx,mul_assoc] using l.tilt
  · simpa [top,J.atC,val,args] using l.speed
  simpa [top,J.atC,val,args] using hu

theorem row (ha : 2*(A/e 2)^2 = -1) (hb : e 26 = 0)
    (hd : coef e = 12*(e 27-e 25)+7) (hs : e 31 = e 29) :
    let E := e 27-e 25
    e 2*(128*E^2+138*E+(39-(6*e 25+8*e 30))) - 6*e 32 -
      e 2^2*(22*e 35+20*t+24*(E*(e 35+t))) = 0 := by
  obtain ⟨H,hH⟩ := extra l
  have hf := fit l hb hd hs hH
  let a := args e y A P t 3 U V H
  have hq : (top.row 4 rowQ).val a = 0 := hf.vanish q_bound l.localData.q
  have hc : (top.row 4 rowC).val a = 0 := hf.vanish c_bound l.localData.C
  have he := test_ok fourth a l.localData.inv (y_four l.ysq) (fun _ => ha)
  simp only [val_subF,val_sc,val,hq,hc,mul_zero,sub_zero,zero_add] at he
  have hn : A/e 2 ≠ 0 := by intro hh; rw [hh] at ha; norm_num at ha
  have hz : remaining.val a = 0 := (mul_eq_zero.mp
    ((mul_eq_zero.mp he).resolve_left (by norm_num))).resolve_left
    (mul_ne_zero (mul_ne_zero hn (mul_ne_zero l.localData.motion.nn l.localData.motion.nn)) (y_ne l.ysq))
  norm_num [remaining,gap,val_sqF,val_sc,val_subF,val,a,args] at hz
  exact hz

omit l in
theorem convert_row {n d H W t C : ℂ} (ht : n*t = C-17*H/5-19*d^2/90+649*d/180+37/180)
    (he : 128*((d-7)/12)^2+138*((d-7)/12)+39-2*C-6*H -
      (22*W+20*(n*t)+24*((d-7)/12)*(W+n*t)) = 0) :
    FastFourth d H W C := by
  unfold FastFourth
  linear_combination -90*he - 90*(2*d+6)*ht

omit l in
theorem eliminate {d : PressureData} {s : ℝ} (hn : (d.profiles.n : ℂ) ≠ 0)
    (ha : 2*(A/(d.profiles.n:ℂ))^2 = -1)
    (he : (delta d.profiles : ℂ) = (dCoef d.profiles-7)/12 + A/d.profiles.n*d.profiles.b 1 1)
    (hf : FastProfile (delta d.profiles) (dCoef d.profiles) (Hcoef d.profiles) (Ccoef d.profiles))
    (m : Chart h v x p Y (constants d s) k⁻¹ (k⁻¹^2) (k⁻¹^3) y A P t 3 X V U 0 0 1) :
    FastFourth (dCoef d.profiles) (Hcoef d.profiles) (Wcoef d.profiles) (starCoef d.profiles) := by
  obtain ⟨ht,hc⟩ := common hn ha he m
  have nz : A/d.profiles.n ≠ 0 := by intro hh; rw [hh] at ha; norm_num at ha
  have hs : (d.profiles.b 0 3:ℂ) = d.profiles.b 2 1 := by
    have hu := hf.2
    rw [hu] at hc
    have hh := (mul_eq_zero.mp (show A/d.profiles.n *
        (7*((d.profiles.b 0 3:ℂ)-d.profiles.b 2 1)/5) = 0 by linear_combination -hc)).resolve_left nz
    linear_combination 5*hh/7
  have hb : (d.profiles.b 1 1:ℂ) = 0 := by
    apply mul_left_cancel₀ nz
    linear_combination -he-hf.1/12
  have hd := hf.1
  unfold delta at hd
  rw [Complex.ofReal_sub] at hd
  have h₄ := row m ha hb (by exact hd) hs
  change (d.profiles.n:ℂ)*(128*((d.profiles.b 0 2:ℂ)-d.profiles.b 2 0)^2+
    138*((d.profiles.b 0 2:ℂ)-d.profiles.b 2 0)+(39-(6*d.profiles.b 2 0+8*d.profiles.b 1 2))) -
    6*d.profiles.j₂-(d.profiles.n:ℂ)^2*(22*d.profiles.I₂+20*t+
      24*(((d.profiles.b 0 2:ℂ)-d.profiles.b 2 0)*(d.profiles.I₂+t))) = 0 at h₄
  apply convert_row (n := d.profiles.n) (t := t)
  · rw [ht,Fast.spinConst,mul_div_cancel₀ _ hn]
    rfl
  rw [show (dCoef d.profiles-7)/12 = (d.profiles.b 0 2:ℂ)-d.profiles.b 2 0 by
    linear_combination hd/12]
  unfold Wcoef Hcoef starCoef
  apply mul_left_cancel₀ hn
  rw [mul_zero]
  convert h₄ using 1
  field_simp
  <;> ring

end LiftJet.I.Fourth

open LiftJet I

theorem Orbit.fast_fourth {d : PressureData} {S : Set ℝ} {s : ℝ} (a : Orbit d S s)
    {w : Valuation (d.germField s) ℤᵐ⁰}
    (hv : IsPlace w) (hk : 1 < w (d.coord s 0))
    (hf : Fst d.profiles w (d.coord s 0) (d.germX s)
      (d.coord s 2-d.germX s) (d.coord s 3)) :
    FastFourth (dCoef d.profiles) (Hcoef d.profiles) (Wcoef d.profiles) (starCoef d.profiles) := by
  obtain ⟨hp,hx,ht,y,hl,hy⟩ := hf
  rw [div_eq_inv_mul] at hl
  obtain ⟨A,V,t,m⟩ := levelOne (inputs a hv hk) hy hx ht hl
  obtain ⟨rfl,_⟩ := one m hx ht
  obtain ⟨X,P,U,m₂⟩ := levelTwo m
  obtain ⟨rfl,ha,rfl,he⟩ := two m₂ hx ht
  obtain ⟨X,V,U,m₃⟩ := levelThree m₂
  apply Fourth.eliminate a.motion.nn _ _ hp m₃
  · change 2*A^2 = -(d.profiles.n:ℂ)^2 at ha
    rw [div_pow,← mul_div_assoc,ha,neg_div,div_self (pow_ne_zero 2 a.motion.nn)]
  unfold delta
  rw [Complex.ofReal_sub]
  exact he

end
end QS.PressurePlace
