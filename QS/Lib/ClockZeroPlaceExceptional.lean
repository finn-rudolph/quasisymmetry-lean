module

public import QS.Lib.ClockZeroPlaceDisk
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Read the exceptional chart with the nonzero amplitude k/s.
Only the relative order of k and the earlier scale s is known. -/

public section

namespace QS.ClockCurve.Curve.ZeroPlace.Opposite

open LaurentSeries TaylorField ActiveClock UnitPlace Code PressurePlace PressurePlace.Face Cert

variable {u : Curve} {v : Place} {j q : ℂ} {s : Ser}
  (h : Opposite u v j) (w : Local u v) (e : Exceptional u v j s q)

include h w e

theorem three_equation (ho : w.θ ≤ v.o u.K) (ch : Small.Checks) (cc : Fast.Checks)
    {y : ℕ → ℂ}
    (f : Frame u v (PhaseTest.data u j) (signProfile u y j) u.x u.p (PhaseTest.q u j)) :
    Small.result.val (params (signProfile u y j) j 0 0 q 0 0 0) = 0 := by
  let l := w.scales e.nz w.nt
  let Y := signProfile u y j
  have hn : Y 2*Y 3 = 1 := PhaseTest.profile_n u y
  have h2 : Y 2 = u.n := rfl
  have h19 : Y 19 = j := rfl
  have hi := w.edge e.nz (by rw [e.ord]; exact w.hk) (by rw [e.ord]; linarith [w.hk])
  obtain ⟨ht,hd⟩ := h.speed w ho
  have hD : At v (l.atW kt/w.t) (2*(-(j*u.n))) := by rw [w.kt_eq]; exact hd
  have hp : Rate w.toChart l dt (2*(-(j*u.n))) (-(j*u.n)) := by
    rw [Rate,← l.ord,w.dt_eq,e.ord,← ht,ord_K]
    push_cast
    ring
  have hz : Rate w.toChart l (-4,0,0) (2*(-(j*u.n))) (4*(j*u.n)) := by
    rw [Rate,← ht,ord_K]
    simp [l,Local.scales,Scales.order]
    ring
  have hq : At v (PhaseTest.q u j*l.atW (-4,0,0)) (j*u.n*q) := by
    simpa [l,Local.scales,Scales.atW,div_eq_mul_inv] using e.spin
  have H : Slots l v Small.last (shifted u j (-1))
      (points Y Small.special (params Y j 0 0 q 0 0 0)) := by
    have H' := (shift_frame (e := -1) f).slots w.toChart rfl hD hp hz
      (X := dt) (X₀ := 4*(j*u.n)) (P₀ := j*u.n)
      (by rw [w.dt_eq]; simpa only [Int.cast_neg,Int.cast_one,neg_one_mul] using e.tilt)
      (by rw [w.dt_eq]; exact e.rate) hq
    simpa [points,Small.special,Small.jn,Small.two,Code.num,Code.n,Code.J,Code.Q,Code.neg,
      Formula.val,params,h2] using! H'
  exact checks_ok ch.three (h.three ch cc e.cut.1 e.cut.2) hi hn h19 h.sign H

theorem impossible_exception (ho : w.θ ≤ v.o u.K) (ch : Small.Checks) (cc : Fast.Checks)
    (cd : Small.Disk.check = true) (h42 : eval u.diskVars Quartic.row42 = 0) : False := by
  have hreg : u.k/s ∈ v.reg := UnitPlace.div_reg e.nz e.ord.le
  obtain ⟨x,hx⟩ := w.residue (_root_.div_mem u.state.1 e.mem) hreg
  have hx' := At.ne hx (div_ne_zero u.nk e.nz) (unit_div e.nz e.ord u.nk)
  obtain ⟨ht,hd⟩ := h.speed w ho
  obtain ⟨y,f⟩ := signed_frame w.toChart j
  have he := h.three_equation w e ho ch cc f
  let l := w.scales w.nt w.nt
  let Y := signProfile u y j
  have hn : Y 2*Y 3 = 1 := PhaseTest.profile_n u y
  have hn2 : Y 2 ≠ 0 := u.nn
  have hD : At v (l.atW kt/w.t) (2*(-(j*u.n))) := by rw [w.kt_eq]; exact hd
  have hp : Rate w.toChart l (1,0,0) (2*(-(j*u.n))) (-(j*u.n)) := by
    rw [Rate,← ht,ord_K]
    simp [l,Local.scales,Scales.order]
    ring
  have hz : Rate w.toChart l (-4,0,0) (2*(-(j*u.n))) (4*(j*u.n)) := by
    rw [Rate,← ht,ord_K]
    simp [l,Local.scales,Scales.order]
    ring
  have hq : At v (PhaseTest.q u j*l.atW (-4,0,0)) (j*u.n*q) := by
    simpa [l,Local.scales,Scales.atW,div_eq_mul_inv] using e.spin
  have hk : l.atW (1,0,0) = u.k := by simp [l,Local.scales,Scales.atW]
  have hr : At v (u.p*l.atW (1,0,0)) (x*(j*u.n)) := by
    rw [hk]
    convert hx.mul e.rate using 1
    have hs := e.nz
    field_simp
  have hS : At v (u.shift (-j)*l.atW (1,0,0)) (4*(x*(j*u.n))) := by
    rw [hk]
    convert hx.mul e.tilt using 1
    · have hs := e.nz
      field_simp
    ring
  have h7 : At v (Small.Disk.p7 u) (-135135*x*u.n^8) := by
    have hh := iter_scaled w.toChart hD hr (mem_p u) hp 7
    have hn' : l.atW ((1,0,0)+(7:ℕ) • kt) = u.k^15 := by
      change l.atW (15,0,0) = _
      simp [l,Local.scales,Scales.atW]
    rw [hn'] at hh
    unfold Small.Disk.p7
    convert hh using 1
    have hj : j^8 = 1 := by rw [show 8 = 2*4 from rfl,pow_mul,h.sign]; norm_num
    simp only [rise]
    linear_combination 135135*x*u.n^8*hj
  have g7 : At v (Small.Disk.q7 u j) 0 := by
    have hh := iter_scaled w.toChart hD hq (mem_q u j) hz 7
    have hn' : l.atW ((-4,0,0)+(7:ℕ) • kt) = u.k^10 := by
      change l.atW (10,0,0) = _
      simp [l,Local.scales,Scales.atW]
    rw [hn'] at hh
    unfold Small.Disk.q7
    convert hh using 1
    simp only [rise]
    ring
  obtain ⟨a,b,c,g⟩ := Small.Disk.frame w f h7 g7
  let V := Small.Disk.extra Y (-135135*x*u.n^8) 0 a b c
  have h19 : V 19 = j := rfl
  have h2 : Y 2 = u.n := rfl
  have hv : V 2*V 3 = 1 := hn
  have H : Slots l v Small.Disk.weight (Small.Disk.data u j)
      (points V Small.Disk.atK (params V j x 0 q 0 0 0)) := by
    have H' := g.slots w.toChart rfl hD hp hz hS hr hq
    simpa [points,Small.Disk.atK,Small.jn,Small.two,Code.num,Code.n,Code.J,Code.Q,Code.X,Code.neg,
      Code.prod,List.foldr,Formula.val,params,h2,V,Small.Disk.extra] using! H'
  obtain ⟨hv',hc⟩ := Bool.and_eq_true_iff.mp cd
  have hd' := test_ok hc (Small.Disk.equation hv' h.sign e.cut.1 e.cut.2 h42)
    w.axis_cone hv h19 h.sign H
  refine Small.final_contradiction hn2 hn he hd' hx' rfl rfl ?_
  intro i hi
  simp at hi
  simp [V,Small.Disk.extra,hi]

omit e in
theorem impossible (ho : w.θ ≤ v.o u.K) (ch : Small.Checks) (cc : Fast.Checks)
    (cd : Small.Disk.check = true) (h42 : eval u.diskVars Quartic.row42 = 0) : False := by
  obtain ⟨s,q,he⟩ := h.exception w ho ch cc
  exact h.impossible_exception w he ho ch cc cd h42

end QS.ClockCurve.Curve.ZeroPlace.Opposite
