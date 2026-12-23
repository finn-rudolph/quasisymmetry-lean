module

public import QS.Lib.ClockEndBalanceRatesPoint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Relate the chart-dependent denominators to the endpoint weights. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates

open ActiveClock Envelope Cap Slice

noncomputable section

namespace Point

variable {z : Point} {w : EndPlace z.u} (h : z.Fits w)

include h in
theorem bounded (hd : z.d = .bounded) : Slots w low.wt z.env z.d.src z.jets := by
  intro i hi
  have he := slots h i hi
  have hv : z.H = 1 := by rw [H,hd]
  have heq (x : Ser) : scale z.u (low.wt i) x = z.divide i x := by
    unfold Level.wt divide
    rw [hv]
    split_ifs <;> simp [scale,low,K,zpow_neg,div_eq_mul_inv]
  rw [scaled,heq]
  exact he

include h in
theorem fast (hd : z.d = .fast) : Slots w mid.wt z.env z.d.src z.jets := by
  intro i hi
  have he := slots h i hi
  have hv : z.H = z.u.k := by rw [H,hd]
  have heq (x : Ser) : scale z.u (mid.wt i) x = z.divide i x := by
    unfold Level.wt divide
    rw [hv]
    split_ifs <;> simp [scale,mid,K,zpow_neg,div_eq_mul_inv] <;>
      first | rfl | ring | field_simp [z.u.nk]
    all_goals simp
  rw [scaled,heq]
  exact he

structure Between {z : Point} (w : EndPlace z.u) : Prop where
  chart : z.d = .inner
  ny : z.u.Y ≠ 0
  lo : w.o z.u.Y < 0
  hi : w.o z.u.k < w.o z.u.Y

namespace Between

variable (e : Between (z := z) w)

def scales : Cone.Scales w where
  a := z.u.Y/z.u.k
  b := z.u.Y⁻¹
  na := div_ne_zero e.ny z.u.nk
  nb := inv_ne_zero e.ny
  sa := Or.inr (by rw [w.law.div e.ny z.u.nk]; exact sub_pos.mpr e.hi)
  sb := w.small_inv e.lo

include h in
theorem inner : Cone.Slots e.scales weights z.env z.d.src z.jets := by
  intro i hi
  have he := slots h i hi
  have hv : z.H = z.u.Y := by rw [H,e.chart]
  have heq (x : Ser) : Cone.norm e.scales (low.wt i) (mid.wt i) x = z.divide i x := by
    unfold Level.wt divide
    rw [hv]
    have hk := z.u.nk
    have hn := e.ny
    split_ifs <;> simp [Cone.norm,scales,mid,low,K,zpow_neg] <;> field_simp
  change AtValue w (Cone.norm _ (low.wt i) (mid.wt i) _) _
  rw [heq]
  exact he

end Between

end Point

end

end QS.ClockCurve.Curve.Rates
