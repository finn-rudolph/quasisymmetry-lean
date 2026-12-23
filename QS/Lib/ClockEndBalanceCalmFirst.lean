module

public import QS.Lib.ClockEndBalanceCalmSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A first harmonic at speed 3/4 would produce a term before 1/K.
M already excludes it. No degree-four input is required. -/

public section

namespace QS.ClockCurve.Curve.Calm

open ActiveClock Slice.Lift Envelope Rates MomentField LaurentSeries IntermediateField

variable {u : Curve} {w : EndPlace u} {t : ℂ}

theorem b_residue : ∃ z, AtValue w (Full.b.val (X u w)) z :=
  (show ∃ z, AtValue w (Full.b.val (Full.X u)) z from by
    refine ⟨18*(u.d.profiles.b 0 2 : ℂ)+9*(u.d.profiles.pp : ℂ),?_⟩
    have he : Full.X u 27 = c (u.d.profiles.b 0 2 : ℂ) := by
      rw [Full.raw u (by decide) rfl]; exact taylor_const _ _
    have hh : Full.X u 37 = c (u.d.profiles.pp : ℂ) := by
      rw [Full.raw u (by decide) rfl]; exact taylor_const _ _
    simpa only [Full.b,Form.sum,Form.prod,Form.val,he,hh,Int.cast_ofNat,map_add,map_mul,map_ofNat]
      using AtValue.fixed w (18*(u.d.profiles.b 0 2 : ℂ)+9*(u.d.profiles.pp : ℂ)))

theorem m_val : m.val (X u w) =
    c (Complex.I*u.n)*((Full.b.val (X u w) +
      c (12*(w.index u.k:ℂ)^2 - 54*w.index u.k + 66))*X u w 19 +
      (-2*Full.b.val (X u w)-12)*deviation u w) := by
  have hs : speed.val (X u w) = c (Complex.I*u.n) := by
    rw [speed,Form.val,Slice.Lift.J,Slice.Lift.n,Form.val,Form.val,j_val,n_val,map_mul]
  have hr : R.val (X u w) = c (w.index u.k:ℂ) := rfl
  have hz : Z.val (X u w) = deviation u w := rfl
  simp only [m,Form.val,Form.sum,Form.sq,hs,hr,hz,Int.cast_neg,Int.cast_ofNat,
    map_add,map_sub,map_pow,map_mul,map_ofNat]
  ring

namespace Data

variable (h : Data w t)
include h

theorem m_bound (hl : w.index u.k < 1) {d : ℚ} (hd : 0 ≤ d) (hk : d ≤ -w.o u.k)
    (ha : OrdGe w.o (X u w 19) d) : OrdGe w.o (m.val (X u w)) (2*d) := by
  have hp := h.rate_bound (by linarith) ha
  apply h.inputs.checked hd hk _ (rules_ok u w h.sig) leadingM u.four_rows.1.m
  intro i hi
  unfold pilot
  split
  · subst i
    rw [first u w (by decide) rfl]
    change OrdGe _ (u.cosMode 2 2/u.K) _
    left
    rw [cosMode,(inactive_zero u.hr u.hs (by decide)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) (h.second_gone hl)).1,zero_div]
  split
  · rename_i hs
    rw [Int.cast_one,one_mul]
    rcases hs with he|rfl|rfl
    · exact jets hp he.1 he.2
    · exact hp
    exact ha
  exact h.common hk i hi

theorem first_missing (hr : w.index u.k = 3/4) : ¬u.present 1 1 := by
  intro hp
  have hm : TransportPairs.slot 1 1 := by unfold TransportPairs.slot; decide
  obtain ⟨hn,ho⟩ := (w.phase_exact (by decide) hm hp).1
  let e := X u w 19
  have he : e ≠ 0 := by rw [show e = _ from first_eq]; exact div_ne_zero hn u.nK
  have hf : e ∈ u.E := by
    rw [show e = _ from first_eq]
    exact div_mem (u.modes (by decide) hm).1 (pow_mem u.state.1 2)
  have hh : w.o e = w.o u.z - 2*w.o u.k := by
    rw [show e = _ from first_eq,w.law.div hn u.nK,ho,Nat.cast_one,one_mul,K,
      w.law.pow u.nk,Nat.cast_ofNat]
  have hk := hr
  rw [EndPlace.index,div_eq_iff w.pole.ne] at hk
  have hi : w.index e = -1/2 := by rw [EndPlace.index,div_eq_iff w.pole.ne]; linarith [w.pole]
  have hl : 0 < w.o e := by linarith [w.pole]
  have ht : w.o e < -2*w.o u.k := by linarith [w.pole]
  have ha : OrdGe w.o (X u w 19) (w.o e) := OrdGe.of_eq rfl
  have hv := w.law.ge_div (h.rate_bound ht.le ha) he
  rw [sub_self] at hv
  obtain ⟨r,hp⟩ := w.regular_value (div_mem alg hf) hv
  have hq := h.q_read he hf ht hp (unit he)
  rw [hr,hi] at hq
  push_cast at hq
  have hp' : r = 1/2 := by linear_combination 2*hq/5
  have hm := h.m_bound (by linarith) hl.le (by linarith [w.pole]) ha
  have h₀ := Full.ratio_zero he hm (by linarith)
  obtain ⟨z,hz⟩ := b_residue (w := w)
  let d : ℂ := 12*(w.index u.k:ℂ)^2-54*w.index u.k+66
  have h₁ := (AtValue.fixed w (Complex.I*u.n)).mul (((hz.add (AtValue.fixed w d)).mul
    (unit he)).add ((((AtValue.fixed w (-2)).mul hz).sub (AtValue.fixed w 12)).mul hp))
  rw [m_val,mul_div_assoc,add_div,mul_div_assoc,mul_div_assoc (_-12)] at h₀
  rw [map_neg,map_ofNat,map_ofNat] at h₁
  have hb := (mul_eq_zero.mp (h₁.unique h₀)).resolve_left (mul_ne_zero Complex.I_ne_zero u.nn)
  unfold d at hb
  rw [hp',hr] at hb
  push_cast at hb
  have : (105:ℂ) = 0 := by linear_combination 4*hb
  norm_num at this

end Data

end QS.ClockCurve.Curve.Calm
