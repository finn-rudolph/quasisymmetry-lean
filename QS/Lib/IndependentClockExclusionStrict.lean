module

public import QS.Lib.IndependentClockExclusionSharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.IntermediateField

/-! Strictness of the improved rate and its two leading evolutions. -/

@[expose] public section

namespace QS.ClockExclusion.Window

open ActiveClock LaurentSeries MomentField TaylorField

noncomputable section

variable {w : Window}

theorem Good.strict (h : w.Good) : w.m < 2*w.s := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  refine w.twice.lt_of_ne ?_
  intro he
  have hg := (h.wg.mul h.tail).small (show -2*(2+w.m)+4*w.s < w.m by linarith [w.pos])
  have hf := h.errors.2.2.sub hg
  change Small w (_ + w.u.w * Window.tail w.u - _) w.m at hf
  rw [add_sub_cancel_right] at hf
  have hh := h.derivatives.2.ge
  have hx := h.fast.tilt
  have hp := (Higher.of_ge
    (w.u.ho.ge_mul (w.u.bounded (ofNat_mem _ 13)) (w.u.ho.ge_mul hx hh))
    (show -w.m < 0+(0+ -w.s) by linarith [w.pos]))
  have hq := Higher.of_ge (w.u.ho.ge_mul (w.u.bounded (ofNat_mem _ 5)) (w.u.ho.ge_pow hx 2))
    (show -w.m < 0+(↑(2:ℕ):ℚ)*0 by linarith [w.pos])
  have hs := (hf.higher.add w.u.ho hp).add w.u.ho hq
  rw [sub_add_cancel,sub_add_cancel] at hs
  have hn : (-10:Ser) ≠ 0 := by norm_num
  have hz := Higher.cancel w.u.ho hn (w.u.unit (neg_mem (ofNat_mem _ 10)) hn) hs
  exact h.Wo.not_gt (hz.resolve_left (w.u.w_ne h.fast.ne))

theorem Good.xsmall (h : w.Good) : w.Small w.u.x w.s := h.tilt.small (by linarith [h.strict])

theorem Good.Wsmall (h : w.Good) : w.Small w.u.W (2*w.s) := h.W.small h.strict

def H (p b : Ser) := 2*p*b - 2*b^2
def P (p b : Ser) := 4*p^2 - 6*p*b + 8*b^2

theorem Good.Dh (h : w.Good) :
    w.Small (derivative ℂ w.u.h - H w.u.p w.u.h) (2*w.s) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hx := (h.xsmall.mul (h.derivatives.1.add h.derivatives.2)).mono
    (show w.s+w.s ≤ 2*w.s by linarith)
  have hg := (h.errors.1.add (hx.num 4)).add (h.Wsmall.num 12)
  convert hg.scalar (inv_mem (ofNat_mem _ 8)) using 1
  unfold H Site.eQ Site.qMain
  ring

theorem Good.Dp (h : w.Good) :
    w.Small (derivative ℂ w.u.p - P w.u.p w.u.h) (2*w.s) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have ht : w.s+w.s ≤ 2*w.s := by linarith
  have hx := (h.xsmall.mul h.growth.1).mono ht
  rw [← sq] at hx
  have hp := (h.xsmall.mul h.derivatives.1).mono ht
  have hh := (h.xsmall.mul h.derivatives.2).mono ht
  have hg := ((((h.errors.2.1.add (hx.num 21)).add (hp.num 82)).add
    (hh.num 88)).add (h.Wsmall.num 186)).sub (h.Dh.num 124)
  convert hg.neg.scalar (inv_mem (ofNat_mem _ 8)) using 1
  unfold P H Site.eM Site.mMain
  ring

end
end QS.ClockExclusion.Window
