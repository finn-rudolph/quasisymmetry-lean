module

public import QS.Lib.ClockZeroPlaceOpposite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The opposing sign after zero residue

First use the two rows at q = O(K). They imply B = I₂ = 0, so that
the bilinear test extends to q = O(K²). The four-row determinant forces
m = 1. The exceptional quartic comparison is then required only there.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace.Opposite

open LaurentSeries TaylorField ActiveClock UnitPlace Code PressurePlace Cert

noncomputable section

variable {u : Curve} {v : Place} {j x b z : ℂ} {s r : Ser} {y : ℕ → ℂ}
  {a : Vec} {d : ℚ} (h : Opposite u v j) (w : Local u v)
include h w

theorem limits (ho : w.θ ≤ v.o u.K) (hs : s ≠ 0) (hr : r ≠ 0) (he : v.o s = v.o u.p⁻¹)
    (f : Frame u v (PhaseTest.data u j) y u.x u.p (PhaseTest.q u j))
    (ht : At v (u.shift (-j)*s) x) (hp : At v (u.p*s) b)
    (hq : At v (PhaseTest.q u j*(w.scales hs hr).atW a) z)
    (hd : (w.scales hs hr).order v a = d*v.o u.k) :
    Slots (w.scales hs hr) v (weights dt dt a kt) (shifted u j (-1))
      (vals y x b z (2*(-(j*u.n))) (exponent u v*(-(j*u.n))) (d*(-(j*u.n)))) := by
  obtain ⟨hk,hD⟩ := h.speed w ho
  have hh : At v ((w.scales hs hr).atW kt/w.t) (2*(-(j*u.n))) := by rw [w.kt_eq]; exact hD
  have hm : (w.scales hs hr).order v dt = exponent u v*v.o u.k := by
    rw [← Scales.ord,w.dt_eq,he,exponent,div_mul_cancel₀ _ w.hk.ne']
  exact (shift_frame f).slots w.toChart rfl hh (w.K_rate hk hm _) (w.K_rate hk hd _)
    (X := dt) (by rw [w.dt_eq]; simpa only [Int.cast_neg,Int.cast_one,neg_one_mul] using ht)
    (by rw [w.dt_eq]; exact hp) hq

theorem remove (ho : w.θ ≤ v.o u.K) (ch : Small.Checks) :
    u.B = 0 ∧ u.d.profiles.I₂ = 0 := by
  have hn := mul_ne_zero (sign_ne h.sign) u.nn
  obtain ⟨s,hs,hE,he,hp,ht⟩ := h.normalized w ho hn
  obtain ⟨a,ha⟩ := w.residue (_root_.div_mem (mem_q u j) (mem_K u)) h.bound
  let l := w.scales hs w.nt
  let m := exponent u v
  let q := a/(j*u.n)
  let x := 4*(j*u.n)/(m:ℂ)
  have hq : At v (PhaseTest.q u j*l.atW (-2,0,0)) (j*u.n*q) := by
    rw [mul_div_cancel₀ _ hn]
    simpa [l,Local.scales,Scales.atW,div_eq_mul_inv,K] using ha
  have hd : l.order v (-2,0,0) = (-2:ℚ)*v.o u.k := by simp [l,Local.scales,Scales.order]
  obtain ⟨y,f⟩ := signed_frame w.toChart j
  let Y := signProfile u y j
  have hn' : Y 2*Y 3 = 1 := PhaseTest.profile_n u y
  have h2 : Y 2 = u.n := rfl
  have h19 : Y 19 = j := rfl
  have H : Slots l v Small.cap (shifted u j (-1))
      (points Y Small.small (params Y j x m q 0 0 0)) := by
    simpa [points,Small.small,Small.jn,Small.two,Code.num,Code.n,Code.J,Code.P,Code.Q,Code.X,
      Code.neg,Formula.val,params,h2,m,x] using! h.limits w ho hs w.nt he f ht hp hq hd
  have hi := w.edge hs (by rw [he]; exact h.pos) (by rw [he]; exact h.upper)
  obtain ⟨eQ,eC,_⟩ := PhaseTest.signed_rows u h.sign
  have hm : 0 < m := div_pos h.pos w.hk
  have hh : m < 2 := (div_lt_iff₀ w.hk).mpr h.upper
  exact kill_real h.sign (Small.real_obstruction (left_ne_zero_of_mul_eq_one hn') hm hh
    (test_ok ch.qb (shifted_row ch.oq h.sign eQ) hi hn' h19 h.sign H)
    (test_ok ch.cb (shifted_row ch.oc h.sign eC) hi hn' h19 h.sign H))

theorem improve (ho : w.θ ≤ v.o u.K) (ch : Small.Checks)
    (hB : u.B = 0) (hI : u.d.profiles.I₂ = 0) : PhaseTest.q u j/u.k^4 ∈ v.reg := by
  by_contra hb
  obtain ⟨hn,hh⟩ := UnitPlace.pole hb
  have nq := (div_ne_zero_iff.mp hn).1
  rw [v.law.div nq (pow_ne_zero _ u.nk),v.law.pow u.nk] at hh
  norm_num at hh
  have hq := h.bound.resolve_left (div_ne_zero nq u.nK)
  rw [v.law.div nq u.nK,ord_K] at hq
  let r := (PhaseTest.q u j)⁻¹
  have hr := inv_ne_zero nq
  have hl : -4*v.o u.k < v.o r := by rw [v.law.inv nq]; linarith
  have hu : v.o r < 0 := by rw [v.law.inv nq]; linarith [w.hk]
  have hs := inv_ne_zero h.np
  obtain ⟨x,ht⟩ := w.residue (mul_mem (mem_shift u _) (inv_mem (mem_p u))) (h.shifted_reg w ho)
  let m := exponent u v
  let z := v.o r/v.o u.k
  let l := w.scales hs hr
  have hq' : At v (PhaseTest.q u j*l.atW rt) 1 := by rw [w.rt_eq]; exact at_self _ nq
  have hd : l.order v rt = z*v.o u.k := by rw [← l.ord,w.rt_eq,div_mul_cancel₀ _ w.hk.ne']
  obtain ⟨y,f⟩ := signed_frame w.toChart j
  let Y := signProfile u y j
  have hn' : Y 2*Y 3 = 1 := PhaseTest.profile_n u y
  have h2 : Y 2 = u.n := rfl
  have h19 : Y 19 = j := rfl
  have H : Slots l v Small.extend (shifted u j (-1))
      (points Y Small.reverse (params Y j x m 0 0 0 z)) := by
    simpa [points,Small.reverse,Small.jn,Small.two,Code.num,Code.n,Code.J,Code.P,Code.B,Code.X,
      Code.neg,Formula.val,params,h2,m] using!
      h.limits w ho hs hr rfl f ht (at_self v h.np) hq' hd
  obtain ⟨eQ,eC,_⟩ := PhaseTest.signed_rows u h.sign
  have hi := w.box hs hr h.pos h.upper hl hu
  have hz : z < 0 := div_neg_of_neg_of_pos hu w.hk
  exact Small.bad_reverse (left_ne_zero_of_mul_eq_one hn') hz
    (test_ok ch.qc (shifted_row ch.mq h.sign (cut_row hB hI eQ)) hi hn' h19 h.sign H)
    (test_ok ch.cc (shifted_row ch.mc h.sign (cut_row hB hI eC)) hi hn' h19 h.sign H)

omit w in
theorem rows (ch : Small.Checks) (cc : Fast.Checks)
    (hB : u.B = 0) (hI : u.d.profiles.I₂ = 0) :
    ∀ t ∈ Small.rows, eval (shifted u j (-1)) t.row = 0 := by
  obtain ⟨hQ,hC,hM,hN⟩ := all_rows u cc h.sign
  simp only [Small.rows,List.forall_mem_cons,List.not_mem_nil,false_implies,and_true,implies_true]
  exact ⟨shifted_row ch.mq h.sign (cut_row hB hI hQ),
    shifted_row ch.mc h.sign (cut_row hB hI hC),
    shifted_row ch.mm h.sign (cut_row hB hI hM),
    shifted_row ch.mn h.sign (cut_row hB hI hN)⟩

omit w in
theorem three (ch : Small.Checks) (cc : Fast.Checks)
    (hB : u.B = 0) (hI : u.d.profiles.I₂ = 0) :
    ∀ t ∈ Small.lastThree, eval (shifted u j (-1)) t.row = 0 := by
  obtain ⟨hQ,hC,hM,hN⟩ := all_rows u cc h.sign
  simp only [Small.lastThree,List.forall_mem_cons,List.not_mem_nil,false_implies,and_true,implies_true]
  exact ⟨shifted_row ch.mq h.sign (cut_row hB hI hQ),
    shifted_row ch.mc h.sign (cut_row hB hI hC),
    shifted_row ch.mn h.sign (cut_row hB hI hN)⟩

structure Exceptional (u : Curve) (v : Place) (j : ℂ) (s : Ser) (q : ℂ) : Prop where
  sign : j^2 = -1
  nz : s ≠ 0
  mem : s ∈ u.E
  ord : v.o s = v.o u.k
  tilt : At v (u.shift (-j)*s) (4*(j*u.n))
  rate : At v (u.p*s) (j*u.n)
  spin : At v (PhaseTest.q u j/u.k^4) (j*u.n*q)
  cut : u.B = 0 ∧ u.d.profiles.I₂ = 0

theorem exception (ho : w.θ ≤ v.o u.K) (ch : Small.Checks) (cc : Fast.Checks) :
    ∃ s q, Exceptional u v j s q := by
  obtain ⟨hB,hI⟩ := h.remove w ho ch
  obtain ⟨a,ha⟩ := w.residue (_root_.div_mem (mem_q u j) (pow_mem u.state.1 4))
    (h.improve w ho ch hB hI)
  let m := exponent u v
  have hm : 0 < m := div_pos h.pos w.hk
  have hh : m < 2 := (div_lt_iff₀ w.hk).mpr h.upper
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn := mul_ne_zero (sign_ne h.sign) u.nn
  obtain ⟨s,hs,hE,he,hp,ht⟩ := h.normalized w ho (mul_ne_zero hm' hn)
  have hx : At v (u.shift (-j)*s) (4*(j*u.n)) := by
    convert ht using 1
    change _ = _ / (m:ℂ)
    field_simp
  let l := w.scales hs w.nt
  let q := a/(j*u.n)
  have ha' : At v (PhaseTest.q u j/u.k^4) (j*u.n*q) := by rw [mul_div_cancel₀ _ hn]; exact ha
  have hq : At v (PhaseTest.q u j*l.atW (-4,0,0)) (j*u.n*q) := by
    simpa [l,Local.scales,Scales.atW,div_eq_mul_inv] using ha'
  have hd : l.order v (-4,0,0) = (-4:ℚ)*v.o u.k := by simp [l,Local.scales,Scales.order]
  obtain ⟨y,f⟩ := signed_frame w.toChart j
  let Y := signProfile u y j
  have hn' : Y 2*Y 3 = 1 := PhaseTest.profile_n u y
  have h2 : Y 2 = u.n := rfl
  have h19 : Y 19 = j := rfl
  have H : Slots l v Small.last (shifted u j (-1))
      (points Y Small.finalData (params Y j 0 m q 0 0 0)) := by
    simpa [points,Small.finalData,Small.jn,Small.two,Code.num,Code.n,Code.J,Code.P,Code.Q,
      Code.neg,Formula.val,params,h2,m] using! h.limits w ho hs w.nt he f hx hp hq hd
  have hi := w.edge hs (by rw [he]; exact h.pos) (by rw [he]; exact h.upper)
  have heq := checks_ok ch.lastRows (h.rows ch cc hB hI) hi hn' h19 h.sign H
  have hm1 := Small.exponent_one (left_ne_zero_of_mul_eq_one hn') hm hh heq
  refine ⟨s,q,h.sign,hs,hE,?_,hx,?_,ha',hB,hI⟩
  · rw [he]
    exact (div_eq_one_iff_eq w.hk.ne').mp hm1
  simpa only [hm1,Rat.cast_one,one_mul] using hp

end

end QS.ClockCurve.Curve.ZeroPlace.Opposite
