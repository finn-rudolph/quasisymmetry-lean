module

public import QS.Proofs.PlaceSpinLiftFastSteps
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Interpretation of the first three resonant equations. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.I

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y u w f : F} {h : Curve F k} {e : ℕ → ℂ}
  {y A P t r X V U ζ μ ν : ℂ}

def coef (e : ℕ → ℂ) : ℂ := 2 - 4*e 25 + 2*e 27 - e 37

theorem one (l : Chart h v x p Y e 0 0 k⁻¹ y 0 0 0 1 A V t 1 0 0)
    (hx : v x ≤ 1) (ht : v Y ≤ 1) :
    V = 0 ∧ HasLimit v x A := by
  let a := args e y 0 0 0 1 A V t
  have hc : Model.Fit h x p Y first a e (Rep v 0 0 k⁻¹) :=
    fit l (by simp [val]) (by simp [val]) (by simp [val]) (by simp [val]) rfl rfl (parameters l)
  have hz : v (k⁻¹^3) < v k⁻¹ := by
    rw [pow_succ,map_mul]
    exact mul_lt_of_lt_one_left l.frame.fp (sq_zero l.frame.sz)
  have hn := l.localData.fast_n hx ht (l.speed.limit l.frame) hc l.frame hz n_bound
  have he := test_ok n_one a l.localData.inv (y_four l.ysq) (by simp)
  rw [val_subF,hn,val_sc] at he
  constructor
  · norm_num [val,a,args] at he; exact he
  have he := (read l.frame.nz).mpr l.tilt
  simpa [base,mul_right_comm k⁻¹ x k,l.localData.motion.nk] using he

theorem two (l : Chart h v x p Y e k⁻¹ 0 (k⁻¹^2) y A 0 t 2 X P U 0 1 0)
    (hx : v x ≤ 1) (ht : v Y ≤ 1) :
    U = 0 ∧ 2*A^2 = -(e 2)^2 ∧ X = x₂ y (e 2) ∧
    e 27 - e 25 = (coef e - 7) / 12 + A / e 2 * e 26 := by
  have hy := y_ne l.ysq
  have hX : 4*y*(A^2 + e 2^2) = X := by
    have hh := ric l
    linear_combination -4*y*hh - 4*X*l.ysq
  let a := args e y A 0 t 2 X P U
  have hc : Model.Fit h x p Y second a e (Rep v k⁻¹ 0 (k⁻¹^2)) :=
    fit l (by norm_num [val]) (by simp [val]) (by simp [val]) (by simp [val])
      rfl (by norm_num [val,sc,sqF,args]; linear_combination hX) (parameters l)
  have hz : v (k⁻¹^3) < v (k⁻¹^2) := by
    rw [pow_succ,map_mul]
    exact mul_lt_of_lt_one_right l.frame.fp l.frame.sz
  have hn := l.localData.fast_n hx ht (l.speed.limit l.frame) hc l.frame hz n_bound
  have hq := hc.vanish q_bound l.localData.q
  have hC := hc.vanish c_bound l.localData.C
  have test2 {b : Formula} (hb : test 4 false b = true) :=
    test_ok hb a l.localData.inv (y_four l.ysq) (by simp)
  have h₁ := test2 c_two
  have h₂ := test2 q_two
  have h₃ := test2 n_two
  rw [val_subF,hC,val_sc] at h₁
  rw [val_subF,val_sc,hq,mul_zero,zero_sub,neg_eq_zero] at h₂
  rw [n₂,val,val_sc,hn,mul_zero,zero_add,val,val,val,val,h₂,mul_zero,zero_add] at h₃
  norm_num [sc,sqF,val,a,args,hy] at h₁ h₃
  have hs : 2*A^2 = -(e 2)^2 := by linear_combination h₃
  refine ⟨h₁,hs,?_,?_⟩
  · unfold x₂; linear_combination -hX + 2*y*hs
  have hn' := l.localData.motion.nn
  simp only [q₂,val_sc,val_sqF,D,gap,val_subF,val] at h₂
  norm_num [a,args] at h₂
  unfold coef
  field_simp
  apply mul_left_cancel₀ hn'
  linear_combination -h₂ + (2 - 4*e 25 + 2*e 27 - e 37 + 4)*hs

theorem three (l : Chart h v x p Y e k⁻¹ (k⁻¹^2) (k⁻¹^3) y A P t 3 X V U 0 0 1)
    (hs : 2 * (A / e 2)^2 = -1) (hb : e 26 = 0)
    (hd : coef e = 12*(e 27-e 25)+7) :
    let E := e 27 - e 25
    let B := A / e 2 * (e 31 - e 29)
    e 2 * (84 * B - (72*E^2+156*E+47) + 60*(e 30-e 28)) - 12*e 32 = 0 ∧
    e 2 * (24 * B + (32*E^2-78*E-49) - 6*e 25 + (16*e 30-24*e 28)) +
      2 * (e 32 + e 2^2 * t) = 0 := by
  let a := args e y A P t 3 X V U
  have hn := l.localData.motion.nn
  have hp (i : ℕ) (hi : i = 2 ∨ i = 3 ∨ 25 ≤ i) : (thirdParam i).val a = e i := by
    unfold thirdParam
    split
    · subst i; simp [val,hb]
    split
    · subst i
      simp only [val_subF,gap,val_sc,val]
      norm_num [a,args]
      unfold coef at hd
      linear_combination hd
    exact parameters l i hi
  have hc : Model.Fit h x p Y third a e (Rep v k⁻¹ (k⁻¹^2) (k⁻¹^3)) :=
    fit l (by norm_num [val]) (by simp [val]) (by simp [val]) (by simp [val])
      (by simp [val,args,hn]) rfl hp
  have hm := hc.vanish m_bound l.localData.m
  have hC := hc.vanish c_bound l.localData.C
  have h₁ := test_ok m_three a l.localData.inv (y_four l.ysq) (fun _ => hs)
  have h₂ := test_ok c_three a l.localData.inv (y_four l.ysq) (fun _ => hs)
  rw [val,val_sc,hm,mul_zero,zero_add] at h₁
  rw [val,val_sc,hC,mul_zero,zero_add] at h₂
  simp only [m₃,c₃,val_sc,val_sqF,val_subF,gap,val] at h₁ h₂
  norm_num [a,args,hn] at h₁ h₂
  dsimp only
  constructor
  · linear_combination h₁
  · linear_combination h₂

end
end QS.PressurePlace.LiftJet.I
