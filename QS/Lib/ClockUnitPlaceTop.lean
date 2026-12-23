module

public import QS.Lib.ClockUnitPlaceInput
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The four tests before passing to the signed chart. In particular C and N
already force Y/x to approach a square root of -1 at the tied weight. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock

noncomputable section

variable {u : Curve} {v : Place} {x y s r : Ser} {a b μ : ℂ}

open Face Form

def primary (hn : s ≠ 0) : Scales := ⟨s,1,1,hn,one_ne_zero,one_ne_zero⟩

theorem once (l : Scales) : l.atG (.plain 1) = l.t := by rw [l.plain,zpow_one]
theorem twice (l : Scales) : l.atG (.plain 2) = l.t^2 := by rw [l.plain,zpow_ofNat]
theorem rev (l : Scales) : l.atG (.plain (-1)) = l.t⁻¹ := by rw [l.plain,zpow_neg,zpow_one]
theorem pscale (l : Scales) : l.atG P = l.p := by simp [P,Scales.atG]
theorem yscale (l : Scales) : l.atG Y = l.q := by simp [Y,Scales.atG]

namespace Sample

variable (w : Sample u v) (hc : Checks)
include hc

theorem tilt {A μ : ℂ} (hn : s ≠ 0) (ho : 0 < v.o s)
    (ht : At v (s/w.t) μ) (hx : At v (u.x*s) 1) (hp : At v (u.p*s) 1)
    (hy : At v (u.Y*s^2) A) :
    4*A^2*(-3*A*u.n*(w.k⁻¹)^2 + 20*μ^2 - 10*μ - 1) = 0 ∧
    12*A^3*(-22*A*u.n*(w.k⁻¹)^2 + 80*μ^2 - 66*μ - 9) = 0 := by
  let e := env w 0 1 1 A 1 2 μ
  let l := primary hn
  have h : Data w l 0 e topTilt := by
    refine ⟨by simp [topTilt],List.mem_cons_self,pure_ok ho,base_eq _ _ _ _ _ _ _ _,ht,
      ?_,?_,?_,?_,?_⟩
    · change μ ≠ 0 → (v.o (l.atG (.plain 1)):ℂ) = ((1:ℤ):ℂ)*w.θ
      intro hm
      rw [once,show v.o l.t = _ from w.toChart.scale ht hn hm,Int.cast_one,one_mul]
    · change μ ≠ 0 → (v.o (l.atG (.plain 2)):ℂ) = ((2:ℤ):ℂ)*w.θ
      intro hm
      rw [twice,show l.t = s by rfl,v.law.pow hn,w.toChart.scale ht hn hm]
      push_cast
      rfl
    · change At v (u.x*l.atG (.plain 1)) ((1:ℤ):ℂ)
      rw [once,Int.cast_one]; exact hx
    · change At v (u.p*l.atG (.plain 1)) ((1:ℤ):ℂ)
      rw [once,Int.cast_one]; exact hp
    · change At v (u.Y*l.atG (.plain 2)) A
      rw [twice]; exact hy
  have hq := h.read hc.tiltQ_ok (by simp) u.four_rows.1.q
  have hC := h.read hc.tiltC_ok (by simp) u.four_rows.1.c
  simp only [tiltQ,tiltC,prod,sum,Form.val,Form.sq,cube,Face.A,N] at hq hC
  push_cast at hq hC
  change 4*(A*A*(-3*(A*(u.n*(w.k⁻¹*w.k⁻¹)))+
    (20*(μ*μ)+(-10*μ + -1)))) = 0 at hq
  change 12*(A*A*A*(-22*(A*(u.n*(w.k⁻¹*w.k⁻¹)))+
    (80*(μ*μ)+(-66*μ + -9)))) = 0 at hC
  constructor
  · linear_combination hq
  · linear_combination hC

theorem wide_spin {a : ℚ} (hn : u.Y ≠ 0)
    (h₁ : w.θ < -v.o u.Y) (h₂ : -v.o u.Y < 2*w.θ)
    (ha : -v.o u.Y = a*w.θ) (hx : At v (u.x*w.t) b) (hp : At v (u.p*w.t) b) :
    16*(a:ℂ)^2+8*a-20*a*b-4*b^2 = 0 := by
  let e := env w 0 b b 1 1 a 1
  let l : Scales := ⟨w.t,1,u.Y⁻¹,w.nt,one_ne_zero,inv_ne_zero hn⟩
  have hu : v.o l.q = -v.o u.Y := v.law.inv hn
  have hs : v.o l.t = w.θ := w.ot
  have h : Data w l 0 e wide := by
    refine ⟨by simp [wide],List.mem_cons_of_mem _ List.mem_cons_self,high_ok ?_ ?_,
      base_eq _ _ _ _ _ _ _ _,?_,?_,?_,?_,?_,?_⟩
    · rwa [hu,hs]
    · rwa [hu,hs]
    · change At v (w.t/w.t) ((1:ℤ):ℂ)
      rw [Int.cast_one]; exact w.tt
    · intro _
      change (v.o (l.atG (.plain 1)):ℂ) = ((1:ℤ):ℂ)*w.θ
      rw [once,hs,Int.cast_one,one_mul]
    · intro _
      change (v.o (l.atG Y):ℂ) = (a:ℂ)*w.θ
      rw [yscale,hu,ha,Rat.cast_mul]
    · change At v (u.x*l.atG (.plain 1)) b
      rw [once]; exact hx
    · change At v (u.p*l.atG (.plain 1)) b
      rw [once]; exact hp
    · change At v (u.Y*l.atG Y) ((1:ℤ):ℂ)
      rw [yscale,Int.cast_one]
      exact at_self _ hn
  have hq := h.read hc.wideQ_ok (by simp) u.four_rows.1.q
  simp only [wideQ,prod,sum,Form.val,Form.sq,X] at hq
  push_cast at hq
  change 16*((a:ℂ)*a)+(8*a+(-20*(a*b)+ -4*(b*b))) = 0 at hq
  linear_combination hq

theorem tied_spin (hx : At v (u.x*w.t) 1) (hp : At v (u.p*w.t) 1)
    (hy : At v (u.Y*w.t) a) : a^2 = -1 := by
  let e := env w 0 1 1 a 1 1 1
  let l := primary w.nt
  have hi : (v.o (l.atG (.plain 1)):ℂ) = ((1:ℤ):ℂ)*w.θ := by
    rw [once,show v.o l.t = w.θ from w.ot,Int.cast_one,one_mul]
  have h : Data w l 0 e tied := by
    refine ⟨by simp [tied],by simp [allFaces],pure_ok (ord_pos w.nt w.st),base_eq _ _ _ _ _ _ _ _,?_,
      fun _ => hi,fun _ => hi,?_,?_,?_⟩
    · change At v (w.t/w.t) ((1:ℤ):ℂ)
      rw [Int.cast_one]; exact w.tt
    · change At v (u.x*l.atG (.plain 1)) ((1:ℤ):ℂ)
      rw [once,Int.cast_one]; exact hx
    · change At v (u.p*l.atG (.plain 1)) ((1:ℤ):ℂ)
      rw [once,Int.cast_one]; exact hp
    · change At v (u.Y*l.atG (.plain 1)) a
      rw [once]; exact hy
  have hC := h.read hc.tiedC_ok (by simp) u.four_rows.1.c
  have hN := h.read hc.tiedN_ok (by simp) u.four_rows.2
  simp only [tiedC,tiedN,prod,Form.val,Form.sq,Face.A,Face.one] at hC hN
  push_cast at hC hN
  change -216*(a*(a*a+1)) = 0 at hC
  change -4320*((a*a+1)*(3*(a*a)+32)) = 0 at hN
  linear_combination a*hC/2304 - hN/138240

theorem small_spin {m : ℚ} (hr : r ≠ 0) (h₁ : 0 < v.o r) (h₂ : v.o r < w.θ)
    (hm : v.o r = m*w.θ) (hx : At v (u.x*r) 0)
    (hp : At v (u.p*r) a) (hy : At v (u.Y*r) b) : a^2+b^2 = 0 := by
  let e := env w 0 0 a b m m 1
  let l : Scales := ⟨w.t,r,1,w.nt,hr,one_ne_zero⟩
  have hi : (v.o (l.atG P):ℂ) = (m:ℂ)*w.θ := by
    rw [pscale,show v.o l.p = _ from hm,Rat.cast_mul]
  have h : Data w l 0 e Face.sub := by
    refine ⟨by simp [Face.sub],by simp [allFaces],low_ok h₁ (by rwa [show v.o l.t = _ from w.ot]),
      base_eq _ _ _ _ _ _ _ _,?_,fun _ => hi,fun _ => hi,?_,?_,?_⟩
    · change At v (w.t/w.t) ((1:ℤ):ℂ)
      rw [Int.cast_one]; exact w.tt
    · change At v (u.x*l.atG P) ((0:ℤ):ℂ)
      rw [pscale,Int.cast_zero]; exact hx
    · change At v (u.p*l.atG P) a
      rw [pscale]; exact hp
    · change At v (u.Y*l.atG P) b
      rw [pscale]; exact hy
  have hq := h.read hc.subQ_ok (by simp) u.four_rows.1.q
  simp only [subQ,prod,Form.val,Form.sq,Face.A,Face.one,L,Z] at hq
  push_cast at hq
  change 8*((m:ℂ)*((2*m+1)*(a*a+b*b))) = 0 at hq
  have hm' : 0 < m := pos_of_mul_pos_left (hm ▸ h₁) w.pos.le
  have h₃ : (m:ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hm'.ne'
  have h₄ : 2*(m:ℂ)+1 ≠ 0 := by exact_mod_cast (show 2*m+1 ≠ 0 by linarith)
  rw [pow_two,pow_two]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left
    (by norm_num))).resolve_left h₃)).resolve_left h₄

end Sample

end

end QS.ClockCurve.Curve.UnitPlace
