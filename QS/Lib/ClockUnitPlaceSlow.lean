module

public import QS.Lib.ClockUnitPlaceTop
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The slow chart. With a pole p but t p tending to zero, use the
bilinear part of C, then both Q and C at the boundary q = O(t).
This avoids the polar reduction and division by G. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock

noncomputable section

variable {u : Curve} {v : Place} {x y s r : Ser} {a b μ : ℂ}

open Face Form

namespace Sample

variable (w : Sample u v) (hc : Checks)
variable {j : ℂ} {m n : ℚ}

theorem weight (w : Sample u v) (x : Ser) : -v.o x = w.wt x*w.θ := by
  rw [Chart.wt,neg_mul,div_mul_cancel₀ _ w.pos.ne']

theorem interval {m : ℚ} (hm : -v.o x = m*w.θ)
    (h₁ : v.o x < 0) (h₂ : -v.o x < w.θ) : 0 < m ∧ m < 1 := by
  constructor
  · exact pos_of_mul_pos_left (hm ▸ neg_pos.mpr h₁ : 0 < m*w.θ) w.pos.le
  · apply lt_of_mul_lt_mul_right _ w.pos.le
    rw [← hm,one_mul]; exact h₂

theorem j_ne (hj : j^2 = -1) : j ≠ 0 := by
  rintro rfl
  norm_num at hj

include hc

theorem mid_false (hj : j^2 = -1)
    (hp : u.p ≠ 0) (hq : component u j ≠ 0)
    (h₁ : v.o u.p < 0) (h₂ : -v.o u.p < w.θ)
    (h₃ : v.o u.p < v.o (component u j)) (h₄ : v.o (component u j) < w.θ)
    (hx : u.x ∈ v.reg) (hm : -v.o u.p = m*w.θ) (hn : -v.o (component u j) = n*w.θ) :
    False := by
  let e := env w j 0 1 1 m n 1
  let l : Scales := ⟨w.t,u.p⁻¹,(component u j)⁻¹,w.nt,inv_ne_zero hp,inv_ne_zero hq⟩
  have hp' : v.o l.p = -v.o u.p := v.law.inv hp
  have hq' : v.o l.q = -v.o (component u j) := v.law.inv hq
  have ht : v.o l.t = w.θ := w.ot
  have h : Data w l j e mid := by
    refine ⟨fun _ => hj,by simp [allFaces],mid_ok ?_ ?_ ?_ ?_,base_eq _ _ _ _ _ _ _ _,
      ?_,?_,?_,?_,?_,?_⟩
    · rw [hp']; exact neg_pos.mpr h₁
    · rwa [hp',ht]
    · rw [ht,hq']; exact neg_lt_neg h₄
    · rw [hp',hq']; exact neg_lt_neg h₃
    · change At v (w.t/w.t) ((1:ℤ):ℂ)
      rw [Int.cast_one]; exact w.tt
    · intro _
      change (v.o (l.atG P):ℂ) = (m:ℂ)*w.θ
      rw [pscale,hp',hm,Rat.cast_mul]
    · intro _
      change (v.o (l.atG Y):ℂ) = (n:ℂ)*w.θ
      rw [yscale,hq',hn,Rat.cast_mul]
    · change At v (u.x*l.atG P) ((0:ℤ):ℂ)
      rw [pscale,Int.cast_zero]; exact reg_scale hx (v.small_inv h₁)
    · change At v (u.p*l.atG P) ((1:ℤ):ℂ)
      rw [pscale,Int.cast_one]; exact at_self _ hp
    · change At v (component u j*l.atG Y) ((1:ℤ):ℂ)
      rw [yscale,Int.cast_one]; exact at_self _ hq
  have hC := h.read hc.midC_ok (by simp) u.four_rows.1.c
  simp only [midC,prod,sum,Form.val,Face.one,L,Face.J] at hC
  push_cast at hC
  change 24*(j*(((m:ℂ)+ -1*n)*((m+(n+1))*(m+(n+2))))) = 0 at hC
  have hmp := (w.interval hm h₁ h₂).1
  have hn' : -1 < n := by
    apply lt_of_mul_lt_mul_right _ w.pos.le
    rw [← hn,neg_one_mul]; exact neg_lt_neg h₄
  have he : n < m := by
    apply lt_of_mul_lt_mul_right _ w.pos.le
    rw [← hn,← hm]; exact neg_lt_neg h₃
  have hJ := j_ne hj
  have h₅ : (m:ℂ) + -1*n ≠ 0 := by exact_mod_cast (show m + -1*n ≠ 0 by linarith)
  have h₆ : (m:ℂ)+(n+1) ≠ 0 := by exact_mod_cast (show m+(n+1) ≠ 0 by linarith)
  have h₇ : (m:ℂ)+(n+2) ≠ 0 := by exact_mod_cast (show m+(n+2) ≠ 0 by linarith)
  exact mul_ne_zero (by norm_num) (mul_ne_zero hJ
    (mul_ne_zero h₅ (mul_ne_zero h₆ h₇))) hC

theorem under_false (hj : j^2 = -1)
    (hp : u.p ≠ 0) (h₁ : v.o u.p < 0) (h₂ : -v.o u.p < w.θ)
    (hx : u.x ∈ v.reg) (hm : -v.o u.p = m*w.θ)
    (hy : At v (component u j/w.t) a) : False := by
  let e := env w j 0 1 a m (-1) 1
  let l : Scales := ⟨w.t,u.p⁻¹,1,w.nt,inv_ne_zero hp,one_ne_zero⟩
  have hp' : v.o l.p = -v.o u.p := v.law.inv hp
  have ht : v.o l.t = w.θ := w.ot
  have h : Data w l j e under := by
    refine ⟨fun _ => hj,by simp [allFaces],low_ok ?_ ?_,base_eq _ _ _ _ _ _ _ _,
      ?_,?_,?_,?_,?_,?_⟩
    · rw [hp']; exact neg_pos.mpr h₁
    · rwa [hp',ht]
    · change At v (w.t/w.t) ((1:ℤ):ℂ)
      rw [Int.cast_one]; exact w.tt
    · intro _
      change (v.o (l.atG P):ℂ) = (m:ℂ)*w.θ
      rw [pscale,hp',hm,Rat.cast_mul]
    · intro _
      change (v.o (l.atG (.plain (-1))):ℂ) = ((-1:ℤ):ℂ)*w.θ
      rw [rev,v.law.inv l.nt,ht,Rat.cast_neg,Int.cast_neg,Int.cast_one,neg_one_mul]
    · change At v (u.x*l.atG P) ((0:ℤ):ℂ)
      rw [pscale,Int.cast_zero]; exact reg_scale hx (v.small_inv h₁)
    · change At v (u.p*l.atG P) ((1:ℤ):ℂ)
      rw [pscale,Int.cast_one]; exact at_self _ hp
    · change At v (component u j*l.atG (.plain (-1))) a
      rw [rev,← div_eq_mul_inv]; exact hy
  have hq := h.read hc.underQ_ok (by simp) u.four_rows.1.q
  have hC := h.read hc.underC_ok (by simp) u.four_rows.1.c
  simp only [underQ,underC,prod,sum,Form.val,Form.sq,Face.one,L,Face.A,Face.K] at hq hC
  push_cast at hq hC
  change 2*((m:ℂ)*(4*(a*m)+(-4*a+w.k*w.k))) = 0 at hq
  change 6*(j*((m:ℂ)*((m+1)*(4*(a*m)+(4*a+w.k*w.k))))) = 0 at hC
  have hmp := (w.interval hm h₁ h₂).1
  have h₃ : (m:ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hmp.ne'
  have h₄ : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by linarith)
  have hq' := (mul_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left (by norm_num))).resolve_left h₃
  have hC' := (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp
    hC).resolve_left (by norm_num))).resolve_left (j_ne hj))).resolve_left h₃)).resolve_left h₄
  apply w.kn
  linear_combination ((m:ℂ)+1)*hq'/2 - ((m:ℂ)-1)*hC'/2

theorem no_slow (hj : j^2 = -1) (hx : u.x ∈ v.reg)
    (hp : u.p ∉ v.reg) (ht : v.small (u.p*w.t)) (hy : v.small (component u j/u.p)) : False := by
  obtain ⟨hn,ho⟩ := pole hp
  have ht' := ord_add hn w.nt ht
  rw [w.ot] at ht'
  have he : -v.o u.p < w.θ := by linarith
  by_cases h : component u j/w.t ∈ v.reg
  · obtain ⟨_,ha⟩ := w.toChart.residue (div_mem (component_mem u j) w.tE) h
    exact w.under_false hc hj hn ho he hx (w.weight _) ha
  obtain ⟨hd,h₀⟩ := pole h
  have hq := (div_ne_zero_iff.mp hd).1
  have h₁ := hy.resolve_left (div_ne_zero hq hn)
  rw [v.law.div hq hn] at h₁
  rw [v.law.div hq w.nt,w.ot] at h₀
  exact w.mid_false hc hj hn hq ho he (sub_pos.mp h₁) (sub_neg.mp h₀) hx
    (w.weight _) (w.weight _)

end Sample

end

end QS.ClockCurve.Curve.UnitPlace
