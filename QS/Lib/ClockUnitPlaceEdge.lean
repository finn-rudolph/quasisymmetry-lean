module

public import QS.Lib.ClockUnitPlaceSlow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The signed chart at x ~ 1/t. The leading Q equation bounds q/t.
At the boundary the four rows suffice for the profile restriction. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock

noncomputable section

variable {u : Curve} {v : Place} {x y s r : Ser} {a b μ : ℂ}

open Face Form

structure Edge (w : Sample u v) (j : ℂ) : Prop where
  js : j^2 = -1
  xt : At v (u.x*w.t) 1
  pt : At v (u.p*w.t) 1
  qt : v.small (component u j*w.t)

/-- The retained leading data before the fractional and integer lifts. -/
structure Tuned (w : Sample u v) (j : ℂ) : Prop extends Edge w j where
  low : v.small (component u j/w.t)
  d : u.d₀ = 3
  k : w.k^2 = 4*((u.d.profiles.I₂:ℂ)^2 - 3*j*u.B)
  cos : w.wave 19 = -4*j*u.n

namespace Edge

variable {j : ℂ} {w : Sample u v} (e : Edge w j) (hc : Checks)

include e hc

theorem bounded : component u j/w.t ∈ v.reg := by
  by_contra he
  obtain ⟨hn,ho⟩ := pole he
  have hn' := (div_ne_zero_iff.mp hn).1
  have h₀ := ord_add hn' w.nt e.qt
  rw [w.ot] at h₀
  rw [v.law.div hn' w.nt,w.ot] at ho
  let m := w.wt (component u j)
  let z := env w j 1 1 1 1 m 1
  let l : Scales := ⟨w.t,1,(component u j)⁻¹,w.nt,one_ne_zero,inv_ne_zero hn'⟩
  have hq : v.o l.q = -v.o (component u j) := v.law.inv hn'
  have ht : v.o l.t = w.θ := w.ot
  have hm : -v.o (component u j) = m*w.θ := w.weight _
  have h : Data w l j z near := by
    refine ⟨fun _ => e.js,by simp [allFaces],near_ok ?_ ?_,base_eq _ _ _ _ _ _ _ _,
      ?_,?_,?_,?_,?_,?_⟩
    · rw [ht,hq]; linarith
    · rw [ht,hq]; linarith
    · change At v (w.t/w.t) ((1:ℤ):ℂ)
      rw [Int.cast_one]; exact w.tt
    · intro _
      change (v.o (l.atG (.plain 1)):ℂ) = ((1:ℤ):ℂ)*w.θ
      rw [once,ht,Int.cast_one,one_mul]
    · intro _
      change (v.o (l.atG Y):ℂ) = (m:ℂ)*w.θ
      rw [yscale,hq,hm,Rat.cast_mul]
    · change At v (u.x*l.atG (.plain 1)) ((1:ℤ):ℂ)
      rw [once,Int.cast_one]; exact e.xt
    · change At v (u.p*l.atG (.plain 1)) ((1:ℤ):ℂ)
      rw [once,Int.cast_one]; exact e.pt
    · change At v (component u j*l.atG Y) ((1:ℤ):ℂ)
      rw [yscale,Int.cast_one]; exact at_self _ hn'
  have hq₀ := h.read hc.nearQ_ok (by simp) u.four_rows.1.q
  simp only [nearQ,prod,Form.val] at hq₀
  push_cast at hq₀
  change 4*(((m:ℂ)+ -1)*(2*m+3)) = 0 at hq₀
  have h₁ : -1 < m := lt_of_mul_lt_mul_right (by rw [← hm,neg_one_mul]; linarith) w.pos.le
  have h₂ : m < 1 := lt_of_mul_lt_mul_right (by rw [← hm,one_mul]; linarith) w.pos.le
  have h₃ : (m:ℂ)+ -1 ≠ 0 := by exact_mod_cast (show m+ -1 ≠ 0 by linarith)
  have h₄ : 2*(m:ℂ)+3 ≠ 0 := by exact_mod_cast (show 2*m+3 ≠ 0 by linarith)
  exact mul_ne_zero (by norm_num) (mul_ne_zero h₃ h₄) hq₀

omit hc in
theorem data (h : At v (component u j/w.t) a) :
    Data w (primary w.nt) j (env w j 1 1 a 1 (-1) 1) edge := by
  let l := primary w.nt
  have ht : v.o l.t = w.θ := w.ot
  refine ⟨fun _ => e.js,by simp [allFaces],pure_ok (ord_pos w.nt w.st),base_eq _ _ _ _ _ _ _ _,
    ?_,?_,?_,?_,?_,?_⟩
  · change At v (w.t/w.t) ((1:ℤ):ℂ)
    rw [Int.cast_one]; exact w.tt
  · intro _
    change (v.o (l.atG (.plain 1)):ℂ) = ((1:ℤ):ℂ)*w.θ
    rw [once,ht,Int.cast_one,one_mul]
  · intro _
    change (v.o (l.atG (.plain (-1))):ℂ) = ((-1:ℤ):ℂ)*w.θ
    rw [rev,v.law.inv l.nt,ht,Rat.cast_neg,Int.cast_neg,Int.cast_one,neg_one_mul]
  · change At v (u.x*l.atG (.plain 1)) ((1:ℤ):ℂ)
    rw [once,Int.cast_one]; exact e.xt
  · change At v (u.p*l.atG (.plain 1)) ((1:ℤ):ℂ)
    rw [once,Int.cast_one]; exact e.pt
  · change At v (component u j*l.atG (.plain (-1))) a
    rw [rev,← div_eq_mul_inv]; exact h

omit hc e in
theorem solve {K H V d W : ℂ} (hn : K ≠ 0)
    (Q : -8*V+4*H+(d-4)*K = 0)
    (C : 152*V+8*H+(7-3*d)*K = 0)
    (M : 3508*V+64*H+(260-80*d-9*W)*K = 0)
    (N : -17864*V-716*H+(1220-335*d-9*W)*K = 0) :
    V = 0 ∧ d = 3 ∧ K = 4*H ∧ W = 4 := by
  have h : V = 0 := by linear_combination (M-N-219*Q+12*C)/24948
  have hd : d = 3 := by
    apply mul_right_cancel₀ hn
    linear_combination (2*Q-C+168*h)/5
  subst d
  have hk : K = 4*H := by linear_combination -Q-8*h
  refine ⟨h,rfl,hk,?_⟩
  apply mul_right_cancel₀ hn
  linear_combination (-M+3508*h-16*hk)/9

theorem tuned : Tuned w j := by
  obtain ⟨a,ha⟩ := w.toChart.residue (div_mem (component_mem u j) w.tE) (e.bounded hc)
  let X := env w j 1 1 a 1 (-1) 1
  have hJ : Tilt.rj.Holds X := by
    apply Tilt.binary _ (Packed.const (-1)) 39 39
    change Packed.Gives _ _ (j*j)
    rw [← pow_two,e.js]
    simpa using Packed.num X (-1)
  have hK : Tilt.rk.Holds X := by
    apply Tilt.binary _ (Packed.const 1) 0 1
    change Packed.Gives _ _ (w.k*w.k⁻¹)
    rw [mul_inv_cancel₀ w.nk]
    simpa using Packed.num X 1
  have h := e.data ha
  have hq := h.read hc.edgeQ_ok (by simp) u.four_rows.1.q
  have hC := h.read hc.edgeC_ok (by simpa only [List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,forall_const,and_true] using hJ) u.four_rows.1.c
  have hM := h.read hc.edgeM_ok (by
    intro r hr
    have hr' : r = Tilt.rk := by simpa using hr
    exact hr'.symm ▸ hK) u.four_rows.1.m
  have hN := h.read hc.edgeN_ok (by simp) u.four_rows.2
  have hd : d0.val X = u.d₀ := by
    simp only [d0,sum,Form.val]
    push_cast
    change 2+(-4*(u.d.profiles.b 2 0:ℂ)+(2*u.d.profiles.b 0 2+ -1*u.d.profiles.pp)) = _
    rw [d₀]
    ring
  let B := (u.d.profiles.I₂:ℂ)^2-3*j*u.B
  let W := j*w.wave 19*u.n⁻¹
  have hb : profile.val X = B := by
    simp only [profile,prod,Form.val,Form.sq]
    push_cast
    change (u.d.profiles.I₂:ℂ)*u.d.profiles.I₂ + -3*(j*u.B) = _
    unfold B
    ring
  have hw : Face.wave.val X = W := by
    change j*(w.wave 19*u.n⁻¹) = _
    exact (mul_assoc _ _ _).symm
  have hk : Face.K.val X = w.k^2 := (pow_two _).symm
  change edgeQ.val X = 0 at hq
  change edgeC.val X = 0 at hC
  change edgeM.val X = 0 at hM
  change edgeN.val X = 0 at hN
  simp only [edgeQ,edgeC,edgeM,edgeN,prod,sum,Form.val,hd,hb,hw,hk] at hq hC hM hN
  push_cast at hq hC hM hN
  change -8*a+(4*B+(u.d₀+ -4)*w.k^2) = 0 at hq
  change 6*(j*(152*a+(8*((u.d.profiles.I₂:ℂ)*u.d.profiles.I₂)+
    (7+ -3*u.d₀)*w.k^2)))+144*u.B = 0 at hC
  change 2*(3508*a+(64*B+(260+(-80*u.d₀+ -9*W))*w.k^2)) = 0 at hM
  change 8*(-17864*a+(-716*B+(1220+(-335*u.d₀+ -9*W))*w.k^2)) = 0 at hN
  obtain ⟨ha',hd',hk',hw'⟩ := solve (V := a) (H := B) (d := u.d₀) (W := W) w.kn
    (by linear_combination hq) (by
      apply mul_left_cancel₀ (Sample.j_ne e.js)
      unfold B
      linear_combination hC/6-24*u.B*e.js)
    (by linear_combination hM/2) (by linear_combination hN/8)
  rw [ha',At.zero] at ha
  refine ⟨e,ha,hd',hk',?_⟩
  have h₁ : j*w.wave 19 = 4*u.n := by
    rw [← mul_inv_eq_iff_eq_mul₀ u.nn]
    exact hw'
  linear_combination -j*h₁ + w.wave 19*e.js

end Edge

end

end QS.ClockCurve.Curve.UnitPlace
