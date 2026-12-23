module

public import QS.Lib.IndependentClockExclusionEliminate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.CharP.IntermediateField

/-! End of the independent-tilt fast-spin exclusion. The forced
quadratic F cannot vanish together with the leading minor R. -/

public section

namespace QS.ClockExclusion.Window

open ActiveClock LaurentSeries MomentField TaylorField

variable {w : Window}

theorem Good.small_both (h : w.Good) :
    Higher w.u.o (F w.u.p w.u.h) (-(2*w.s)) ∧
      Higher w.u.o (R w.u.p w.u.h) (-(7*w.s)) := by
  obtain ⟨r,z,e,ht⟩ := h.det
  have hb : w.Small (Window.binary 7 qR w.u.p w.u.h*z) ((↑(7:ℕ):ℚ)*w.s+r) := by
    push_cast; exact ht
  have hn : qR 7 ≠ 0 := by norm_num [qR]
  exact ⟨h.descend e hn hb,(shift w.u.ho e.ne ht.higher).mono (by rw [e.order]; linarith)⟩

theorem Good.h_max (h : w.Good) : w.u.h ≠ 0 ∧ w.u.o w.u.h = -w.s := by
  have hh : ¬ Higher w.u.o w.u.h (-w.s) := by
    intro hh
    have he := h.top.resolve_left h.strict.ne
    have pm := ((h.derivatives.1.num 2).sub (h.derivatives.2.num 4)).ge
    have hf := h.small_both.1
    have ht : Higher w.u.o (w.u.p^2) (-(2*w.s)) := by
      convert hf.add w.u.ho ((hh.mul_ge w.u.ho pm).mono (by linarith)) using 1
      unfold F
      ring
    exact he ⟨Higher.root w.u.ho (by decide : 0 < 2)
      (ht.mono (by push_cast; linarith)),hh⟩
  have hn := mt Or.inl hh
  exact ⟨hn,le_antisymm (le_of_not_gt (mt Or.inr hh)) (h.h.resolve_left hn)⟩

theorem Good.linear (h : w.Good) : Higher w.u.o (L w.u.p w.u.h) (-w.s) := by
  have hq := h.binary 4 qQuot
  unfold Partial at hq
  obtain ⟨hf,hr⟩ := h.small_both
  have hs := hr.sub w.u.ho ((hf.mul_ge w.u.ho hq.bound.ge).mono (by push_cast; linarith))
  rw [remainder] at hs
  obtain ⟨hn,he⟩ := h.h_max
  exact (shift w.u.ho (pow_ne_zero _ hn) hs).mono
    (by rw [w.u.ho.pow hn,he]; push_cast; linarith)

theorem Good.impossible (h : w.Good) : False := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  let t : Ser := (141882:Ser)^2-2*141882*189813+4*189813^2
  have ht : t ≠ 0 := by unfold t; norm_num
  have htm : t ∈ w.u.F := by
    unfold t
    exact add_mem (sub_mem (pow_mem (ofNat_mem _ _) _)
      (mul_mem (mul_mem (ofNat_mem _ _) (ofNat_mem _ _)) (ofNat_mem _ _)))
      (mul_mem (ofNat_mem _ _) (pow_mem (ofNat_mem _ _) _))
  have hx := ((h.derivatives.1.num 189813).neg.add (h.derivatives.2.num 237744)).ge
  have hf := h.small_both.1.mul_ge w.u.ho (w.u.bounded (pow_mem (ofNat_mem _ 189813) 2))
  have hl := h.linear.mul_ge w.u.ho hx
  have hs : Higher w.u.o (t*w.u.h^2) (-(2*w.s)) := by
    convert (hf.mono (show -(2*w.s) ≤ -(2*w.s)+0 by linarith)).sub w.u.ho (hl.mono (by linarith)) using 1
    unfold L F t
    ring
  obtain ⟨hn,he⟩ := h.h_max
  have hg := (Higher.cancel w.u.ho ht (w.u.unit htm ht) hs).resolve_left (pow_ne_zero _ hn)
  rw [w.u.ho.pow hn,he] at hg
  push_cast at hg
  linarith

end QS.ClockExclusion.Window

theorem QS.ClockExclusion.Site.FastSpin.impossible {u : QS.ClockExclusion.Site} {m : ℚ}
    (h : u.FastSpin m) : False := by
  obtain ⟨w,_,hw⟩ := QS.ClockExclusion.Window.make h
  exact hw.impossible
