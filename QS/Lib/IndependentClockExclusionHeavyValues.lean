module

public import QS.Lib.IndependentClockExclusionHeavyFace
public import QS.Lib.IndependentClockExclusionBoost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.IntermediateField

/-! Relate the retained faces to the logarithmic spin equation and
the momentum equation already used at a pole of the tilt velocity. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open ActiveClock LaurentSeries MomentField PressurePlace PressurePlace.Face Formula Edge

noncomputable section

structure Heavy (u : Site) (b : ℚ) : Prop extends u.Slow where
  heavy : 1 < b
  upper : b ≤ 2
  spinNe : u.Y ≠ 0
  spinOrd : u.o u.Y = -b

variable {u : Site} {b : ℚ}

namespace Heavy

variable (h : u.Heavy b)
include h

theorem q_val : heavyQ.val u.jets = (u.eQ+2*u.n^2)*u.Y^2 := by
  rw [u.eq_val h.spinNe,Weight.highQ_val]
  simp only [heavyQ,sqI,sqN,y2,prod,sum,Formula.val,val_power,u.jet1,u.jet2,u.jet13,u.jet14,
    show u.jets 12 = u.Y from rfl,show u.jets 4 = u.x from rfl,show u.jets 5 = u.p from rfl,
    Weight.q]
  push_cast
  field_simp [h.spinNe,u.kn]
  ring

theorem m_val : heavyM.val u.jets = 12*(u.eM+29*u.n^2)*(u.Y^4*u.k⁻¹^2) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  rw [u.em_val h.spinNe,Weight.highM_val]
  simp only [heavyM,sqI,sqN,y2,sqX,p2,prod,sum,Formula.val,val_power,u.jet1,u.jet2,
    u.jet13,u.jet14,u.jet6,show u.jets 12 = u.Y from rfl,show u.jets 4 = u.x from rfl,
    show u.jets 5 = u.p from rfl,Weight.mPoly]
  push_cast
  field_simp [h.spinNe,u.kn]
  ring

theorem c_val : heavyC.val u.jets - 12*u.Y*heavyQ.val u.jets =
    -12*(10*u.W+5*u.x^2+13*u.h*u.x+u.n^2)*u.Y^3 := by
  simp only [heavyC,sqI,sqN,sqX,y2,prod,sum,Formula.val,val_power,u.jet1,u.jet2,u.jet13,
    show u.jets 12 = u.Y from rfl,show u.jets 4 = u.x from rfl]
  unfold W Site.h
  push_cast
  field_simp [h.spinNe,u.kn]
  ring

theorem q_raw : Higher u.o (heavyQ.val u.jets) (-(2*b)) := by
  have hh := heavy_row h.toSlow h.heavy h.upper (.of_eq h.spinOrd) heavy_q u.data.four_rows.1.q
  exact hh.mono (by push_cast; linarith)

theorem q : Higher u.o (u.eQ+2*u.n^2) 0 := by
  have hh := h.q_raw
  rw [h.q_val] at hh
  exact (shift u.ho (pow_ne_zero 2 h.spinNe) hh).mono
    (by rw [u.ho.pow h.spinNe,h.spinOrd]; push_cast; linarith)

theorem m : Higher u.o (u.eM+29*u.n^2) 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hh := heavy_row h.toSlow h.heavy h.upper (.of_eq h.spinOrd) heavy_m u.data.four_rows.1.m
  rw [h.m_val,mul_assoc] at hh
  have ht := kill (ofNat_mem _ 12) (by norm_num) hh
  have hy := pow_ne_zero 4 h.spinNe
  have hk := pow_ne_zero 2 (inv_ne_zero u.kn)
  exact (shift u.ho (mul_ne_zero hy hk) ht).mono (by
    rw [u.ho.mul _ _ hy hk,u.ho.pow h.spinNe,h.spinOrd,u.ho.pow (inv_ne_zero u.kn),
      u.ho.inv u.kn,u.ok]
    push_cast
    linarith)

theorem curl : Higher u.o (10*u.W+5*u.x^2+13*u.h*u.x+u.n^2) 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hc := heavy_row h.toSlow h.heavy h.upper (.of_eq h.spinOrd) heavy_c u.data.four_rows.1.c
  have he : Higher u.o (12*u.Y*heavyQ.val u.jets) (-(3*b)) := by
    rw [mul_comm]
    exact (h.q_raw.mul_ge u.ho
      (u.ho.ge_mul (u.bounded (ofNat_mem _ 12)) (.of_eq h.spinOrd))).mono (by linarith)
  have hs := (hc.mono (show -(3*b) ≤ _ by push_cast; linarith)).sub u.ho he
  rw [h.c_val,mul_assoc] at hs
  have ht := kill (neg_mem (ofNat_mem _ 12)) (by norm_num) hs
  exact (shift u.ho (pow_ne_zero 3 h.spinNe) ht).mono
    (by rw [u.ho.pow h.spinNe,h.spinOrd]; push_cast; linarith)

end Heavy
end
end QS.ClockExclusion.Site
