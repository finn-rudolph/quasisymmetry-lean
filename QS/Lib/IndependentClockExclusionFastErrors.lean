module

public import QS.Lib.IndependentClockExclusionFastC
public import QS.Lib.IndependentClockExclusionGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.IntermediateField

/-! The three normalized comparisons with derivative-stable errors. -/

@[expose] public section

namespace QS.ClockExclusion

open ActiveClock LaurentSeries MomentField TaylorField Weight

noncomputable section

namespace Site

variable (u : Site)

def pp := derivative ℂ u.p
def ppp := derivative ℂ u.pp
def pppp := derivative ℂ u.ppp
def l := derivative ℂ (derivative ℂ (derivative ℂ u.Y)) / u.Y
def w := (u.Y⁻¹)^2

def eF := (-10*u.W - 5*u.x^2 - 13*(u.x*u.h)) + u.w *
  (-5*(u.x^2*u.p^2) - 5*(u.x^2*u.p*u.h) + 5*(u.x^2*u.pp)
    - 7*(u.x*u.p^2*u.h) - 6*(u.x*u.p*u.pp) - 5*(u.x*u.p*u.j) + 5*(u.x*u.ppp)
    - 4*(u.p^2*u.j) - 4*(u.p*u.pp*u.h) + 4*(u.p*u.ppp) - 2*(u.p*u.l)
    + 4*u.pp^2 - 2*(u.pp*u.j) + 2*(u.ppp*u.h) + 2*u.pppp)

theorem dl (hy : u.Y ≠ 0) : u.l = derivative ℂ u.j + u.h*u.j := by
  unfold j l h
  rw [div_eq_mul_inv (derivative ℂ (derivative ℂ u.Y)) u.Y,derivative_mul,derivative_inv hy]
  ring

private theorem taylor_third {f : ℝ → ℝ} (s : ℝ) :
    Pressure.taylorAt (deriv^[3] f) s =
      derivative ℂ (derivative ℂ (derivative ℂ (Pressure.taylorAt f s))) := by
  rw [Function.iterate_succ_apply',taylor_deriv,taylor_second]

theorem ef_val (hy : u.Y ≠ 0) :
    u.eF = (12:Ser)⁻¹ * (highF.val u.jets * (u.Y⁻¹)^3) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have h₇ : u.jets 7 = u.ppp := taylor_second _
  have h₈ : u.jets 8 = u.pppp := taylor_third _
  have h₁₅ : u.jets 15 = derivative ℂ (derivative ℂ (derivative ℂ u.Y)) := taylor_third _
  rw [highF_val,lowC_val,u.jet1,u.jet2,u.jet6,u.jet13,u.jet14,h₇,h₈,h₁₅,eF]
  change _ = _ * ((diff _ _ u.x u.Y _ + lowPoly u.x u.p u.pp _ _ u.Y _ _ _) * _)
  unfold diff lowPoly j h l w W
  field_simp [u.kn]
  ring

end Site

namespace Window

variable {w : Window}

theorem Good.errors (h : w.Good) :
    w.Small w.u.eQ (2*w.s) ∧ w.Small w.u.eM (2*w.s) ∧ w.Small w.u.eF w.m := by
  have hr := w.u.data.four_rows
  refine ⟨⟨_,w.saving_pos,squeeze (B := 2*w.m-w.saving) ?_⟩,
    ⟨_,w.saving_pos,squeeze (B := 2*w.m-w.saving) ?_⟩,
    ⟨_,w.saving_pos,squeeze (B := w.m-w.saving) ?_⟩⟩
  · intro i n
    have hl := mul_nonneg (Nat.cast_nonneg (α := ℚ) i) w.saving_pos.le
    have ha := h.gain h.improve i
    have hf := ha.face (n := n) hl (by decide) fastQ hr.1.q
    rw [w.u.eq_val h.fast.ne]
    convert Cap.mul hl hf (Cap.pow hl (ha n).yi 2) using 1 <;>
      unfold level <;> push_cast <;> ring
  · intro i n
    have hl := mul_nonneg (Nat.cast_nonneg (α := ℚ) i) w.saving_pos.le
    have ha := h.gain h.improve i
    have hf := ha.face (n := n) hl (by decide) fastM hr.1.m
    have hc : (12:Ser)⁻¹ ∈ w.u.d.pairClockField w.u.s := inv_mem (ofNat_mem _ _)
    have hm := Cap.mul hl (Cap.mul hl hf (Cap.pow hl (ha n).k 2)) (Cap.pow hl (ha n).yi 4)
    rw [w.u.em_val h.fast.ne]
    convert Cap.scalar hl hc hm using 1 <;> unfold level <;> push_cast <;> ring
  · intro i n
    have hl := mul_nonneg (Nat.cast_nonneg (α := ℚ) i) w.saving_pos.le
    have ha := h.gain h.improve i
    have hf := ha.face (n := n) hl (by decide) fastC (rowF_zero hr.1)
    have hc : (12:Ser)⁻¹ ∈ w.u.d.pairClockField w.u.s := inv_mem (ofNat_mem _ _)
    rw [w.u.ef_val h.fast.ne]
    convert Cap.scalar hl hc (Cap.mul hl hf (Cap.pow hl (ha n).yi 3)) using 1 <;>
      unfold level <;> push_cast <;> ring

end Window
end
end QS.ClockExclusion
