module

public import QS.Lib.ClockZeroPlaceSlowRegular
public import QS.Lib.ClockCurveExclusionCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The exceptional profile of a slow zero

After the first two equations remove I₂ and B, retain the first
oscillator in all three remaining equations. Its nonzero amplitude
forces activity, and the same elimination fixes d₀ = 33/16.
-/

public section

namespace QS.ClockCurve.Curve.ZeroPlace

open LaurentSeries TaylorField ActiveClock UnitPlace Code PressurePlace

namespace Code.Slow

variable {y : ℕ → ℂ} {m q j : ℂ}

theorem obstruction_eq (hn : y 2 ≠ 0) (hj : j^2 = -1)
    (eq : q0.val (params y j 0 m q 0 0 0) = 0)
    (er : r0.val (params y j 0 m q 0 0 0) = 0) :
    q = 0 ∧ y 35 ^ 2 - 3*j*y 26 = 0 := by
  norm_num [q0,r0,prod,sum,List.foldr,num,n,P,Q,Code.poly,Face.zeroF,Formula.val,params,hn] at eq er
  rw [eq] at er
  have hq : q = 0 := by simpa [hn] using er
  refine ⟨hq,?_⟩
  rw [hq] at eq
  norm_num [obstruction,sum,prod,List.foldr,num,Code.sq,Face.power,n,J,Q,Face.zeroF,Formula.val,
    params] at eq
  linear_combination -j*eq + (y 35)^2*hj

theorem solve (hn : y 2 ≠ 0) (hj : j^2 = -1)
    (eq : q1.val (params y j 0 m q 0 0 0) = 0)
    (er : r1.val (params y j 0 m q 0 0 0) = 0)
    (ee : e1.val (params y j 0 m q 0 0 0) = 0) :
    -4*y 25+2*y 27-y 37 = 1/16 ∧ y 39 ≠ 0 := by
  norm_num [q1,r1,e1,prod,sum,List.foldr,num,n,P,Q,J,Code.poly,Face.zeroF,Code.sq,Face.power,
    Formula.val,params,hn,sign_ne hj] at eq er ee
  rw [eq] at er ee
  let Y := params y j 0 m q 0 0 0
  have hf : osc.val Y + 2*D.val Y + 16*q + 3 = 0 := by
    simpa [L,prod,sum,List.foldr,num,Q,Formula.val,params,Face.zeroF,Y,add_assoc] using eq
  have hg : 12*D.val Y-144*q-3 = 0 := by linear_combination er
  have hr : 21*osc.val Y+48*D.val Y+168*q+60 = 0 := by linear_combination ee
  have hd : D.val Y = 1/16 := by linear_combination (7*hg-6*hr+126*hf)/48
  have ha : osc.val Y = -23/8 := by linear_combination hf + hg/9 - (10/3)*hd
  constructor
  · norm_num [D,Code.neg,sum,List.foldr,num,Formula.val,params,Face.zeroF,Y] at hd
    linear_combination hd
  intro h
  norm_num [osc,Code.neg,prod,List.foldr,num,J,ni,Formula.val,params,Y,h] at ha

end Code.Slow

namespace SlowRoot

variable {u : Curve} {v : Place} {w : Local u v} {j : ℂ} (h : SlowRoot w j)
include h

theorem cut (ch : Slow.Checks) (hp : u.shift j ∉ v.reg) :
    v.small (Slow.Z u j) ∧ u.B = 0 ∧ u.d.profiles.I₂ = 0 := by
  have ht := h.normalized ch hp
  obtain ⟨z,hz⟩ := w.residue (_root_.div_mem (mem_q u j) (mem_K u)) (h.regular ch)
  obtain ⟨y,f⟩ := signed_frame w.toChart j
  let Y := signProfile u y j
  have hn : Y 2*Y 3 = 1 := PhaseTest.profile_n u y
  have h19 : Y 19 = j := rfl
  let l := w.scales w.nt w.nt
  have hi := w.edge w.nt (by rw [w.ot]; exact w.pos) (by rw [← ord_K,w.ot]; exact h.slow)
  have hb : Rate w.toChart l 0 1 0 := by simp [Rate,Scales.order]
  have H : Slots l v Slow.reg (Slow.data u j)
      (points Y (Slow.normal (num 0)) (params Y j 0 w.m z 0 0 0)) := by
    have H' := (Slow.frame f).slots w.toChart rfl (w.dt_at w.nt) (w.base_rate (w.dt_at w.nt))
      hb (X := dt) (X₀ := 1) (P₀ := -(w.m:ℂ)) (Q₀ := z)
      (by rw [w.dt_eq]; exact ht.tilt) (by rw [w.dt_eq]; exact w.tP)
      (by rw [l.z,mul_one]; exact hz)
    simpa [points,Slow.normal,Code.P,Code.Q,Code.neg,num,params,Formula.val] using! H'
  obtain ⟨eQ,eR,_⟩ := Slow.rows u h.sign ch
  obtain ⟨he,hc⟩ := Slow.obstruction_eq (left_ne_zero_of_mul_eq_one hn) h.sign
    (test_ok ch.qc eQ hi hn h19 h.sign H) (test_ok ch.rc eR hi hn h19 h.sign H)
  exact ⟨At.zero.mp (he ▸ hz),kill_real h.sign hc⟩

theorem last_bound (ch : Slow.Checks) (hp : u.shift j ∉ v.reg) : Slow.Z u j/w.t ∈ v.reg := by
  by_contra hb
  obtain ⟨hn,hh⟩ := UnitPlace.pole hb
  have hq := (div_ne_zero_iff.mp hn).1
  obtain ⟨hz,hB,hI⟩ := h.cut ch hp
  have ho := ord_pos hq hz
  rw [v.law.div hq w.nt,w.ot] at hh
  let z := v.o (Slow.Z u j)⁻¹/w.θ
  have hl : -1 < z := (lt_div_iff₀ w.pos).mpr (by rw [v.law.inv hq]; linarith)
  have hu : z < 0 := div_neg_of_neg_of_pos (by rw [v.law.inv hq]; linarith) w.pos
  have he := (h.normalized ch hp).open_test ch hq (b := z)
    (by rw [w.ot]; exact div_mul_cancel₀ _ w.pos.ne') (Or.inr ⟨hl,hu,hB,hI⟩)
  have he' : (1:ℚ) = 3*(z*1) := by exact_mod_cast he
  linarith

theorem irregular (ch : Slow.Checks) (hp : u.shift j ∉ v.reg) : u.IrregularAt v := by
  have ht := h.normalized ch hp
  obtain ⟨_,hB,hI⟩ := h.cut ch hp
  obtain ⟨z,hz⟩ := w.residue (_root_.div_mem (_root_.div_mem (mem_q u j) (mem_K u)) w.tE)
    (h.last_bound ch hp)
  obtain ⟨y,f⟩ := signed_frame w.toChart j
  let Y := signProfile u y j
  have hn : Y 2*Y 3 = 1 := PhaseTest.profile_n u y
  have h19 : Y 19 = j := rfl
  let l := w.scales w.nt w.nt
  have hi := w.edge w.nt (by rw [w.ot]; exact w.pos) (by rw [← ord_K,w.ot]; exact h.slow)
  have hb : Rate w.toChart l (0,-1,0) 1 (-1) := by simp [Rate,l,Local.scales,Scales.order,w.ot]
  have hq : At v (Slow.Z u j*l.atW (0,-1,0)) z := by
    simpa [Slow.Z,l,Local.scales,Scales.atW,div_eq_mul_inv] using hz
  have H : Slots l v Slow.endW (Slow.data u j)
      (points Y (Slow.normal (num (-1))) (params Y j 0 w.m z 0 0 0)) := by
    have H' := (Slow.frame f).slots w.toChart rfl (w.dt_at w.nt) (w.base_rate (w.dt_at w.nt))
      hb (X := dt) (X₀ := 1) (P₀ := -(w.m:ℂ)) (by rw [w.dt_eq]; exact ht.tilt)
      (by rw [w.dt_eq]; exact w.tP) hq
    simpa [points,Slow.normal,Code.P,Code.Q,Code.neg,num,params,Formula.val] using! H'
  obtain ⟨eQ,eR,eE⟩ := Slow.rows u h.sign ch
  obtain ⟨he,ha⟩ := Slow.solve (left_ne_zero_of_mul_eq_one hn) h.sign
    (test_ok ch.qe (Slow.cut_eq hB hI eQ) hi hn h19 h.sign H)
    (test_ok ch.re (Slow.cut_eq hB hI eR) hi hn h19 h.sign H)
    (test_ok ch.ee (Slow.cut_eq hB hI eE) hi hn h19 h.sign H)
  refine ⟨?_,hB,Or.inl ⟨w.hk,?_,hI⟩⟩
  · by_contra hn
    have hx := (inactive_zero u.hr u.hs (j := 1) (m := 1) (by decide)
      (by unfold TransportPairs.slot; decide) hn).1
    have hy : At v (u.cosMode 1 1) (Y 39) := f.fixed 39 (by omega)
    exact ha (hy.eq (At.zero.mpr (Or.inl hx)))
  change -4*(u.d.profiles.b 2 0:ℂ) + 2*(u.d.profiles.b 0 2:ℂ) - (u.d.profiles.pp:ℂ) = _ at he
  unfold d₀
  linear_combination he

end SlowRoot

end QS.ClockCurve.Curve.ZeroPlace
