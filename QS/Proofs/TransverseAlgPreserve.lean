module

public import QS.Proofs.TransverseAlgDivisor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The derivation D/W preserves the order on the algebraic orbit over K,X,p. For independent X
use the three-coordinate estimate with X kept as a second unit. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

namespace Boundary

open QS.MixedArc QS.RankMixed.MixedArc Specialize Tilt Equal

universe u
variable {F : Type u} [Field F] [CharZero F] [Algebra ℝ F]
variable {R : Type u} [Field R] [CharZero R] [Algebra ℝ R]
open QS.MomentField.Puiseux
variable {v : QS.MixedArc.Place F} {z : Jet F} {J W : F} {m : ℚ}


namespace BasePole

variable (a : BasePole v z J W m)
include a

theorem dk : v.Bound (v.D z.K) 0 := by
  rw [a.cd,ratio,a.state.dK]
  exact ((((v.num 2).mul a.k).bound.mul a.diff).div a.big).mono (by norm_num)

theorem dx : v.Bound (z.D z.X-W*W*(z.X/W)^2) (-1) := by
  have t := ((v.num 2).bound.mul (a.bound a.mr)).mul a.temp.bound
  have r := (a.bound a.mr).pow 2
  rw [a.state.dX,show W*W*(z.X/W)^2 = z.X^2 by field_simp [a.big.ne]]
  suffices z.X^2+2*z.r*z.T-z.r^2-z.X^2 = 2*z.r*z.T-z.r^2 by
    rw [this]; exact (t.mono (by linarith [a.le])).sub (r.mono (by norm_num))
  ring

theorem dx_reg (h : v.Bound z.X 0) : v.Bound (v.D z.X) 0 := by
  rw [a.cd,ratio,a.state.dX]
  have t := ((v.num 2).bound.mul (a.bound a.mr)).mul a.temp.bound
  have r := (a.bound a.mr).pow 2
  have q : v.Bound (z.X^2+2*z.r*z.T-z.r^2) (-1) :=
    (((h.pow 2).mono (by norm_num)).add (t.mono (by linarith [a.le]))).sub
      (r.mono (by norm_num))
  exact (q.div a.big).mono (by norm_num)

theorem dw : v.Bound (v.D W) (-1) := by
  rcases a.chart with ⟨e,_⟩|⟨e,_⟩
  · rw [e]
    exact a.bp e
  rw [a.cd,ratio]
  have t := a.dx
  rw [show W*W*(z.X/W)^2 = z.X^2 by field_simp [a.big.ne]] at t
  have b := (t.mono (by norm_num : (-2:ℚ) ≤ -1)).add ((a.tilt.pow 2).mono (by norm_num))
  rw [sub_add_cancel,← e] at b
  exact (b.div a.big).mono (by norm_num)

theorem rate {c : F} {n : ℚ} (mc : c ∈ ambient z J) (b : v.Bound c n) :
    v.Bound (v.D c) n := by
  have pair {w : F} (e : W = w) (q : PairPlace v J z.K w)
      (l : ambient z J ≤ closure (pairBase J z.K w)) : v.Bound (v.D c) n := by
    have dw := a.dw
    rw [e] at dw
    have f : v.Bound (v.D w/w) 0 := (dw.div q.pole).mono (by norm_num)
    simpa only [add_zero] using q.rate (in_closure.mp (l mc))
      (div_mul_cancel₀ _ q.pole.ne).symm a.dk f b
  rcases a.chart with ⟨e,⟨q,l⟩|⟨t,u⟩⟩|⟨e,_,q,l⟩
  · exact pair e q l
  · have r := a.big
    rw [e] at r
    have bx : v.Bound z.X 0 := by
      by_cases nx : z.X = 0
      · exact Or.inl nx
      exact Or.inr (u _ (IntermediateField.subset_adjoin ℝ _ (by simp)) nx).ge
    have f : v.Bound (v.D z.p) (0-1) := by simpa using a.bp e
    simpa only [add_zero] using coordinate_rate (ratio_constants a.cc a.big.ne a.cd)
      t u r a.dk (a.dx_reg bx) f (in_closure.mp mc) b
  exact pair e q l

def germ (h : BasePole v z J W m) : QS.MixedArc.Germ F :=
  ⟨v,ambient z J,v.D,v.hd,h.closed,h.rate⟩

theorem fw : a.germ.Van W⁻¹ :=
  ⟨inv_mem a.mw,a.big.inv.bound.small (by norm_num)⟩

theorem fp : a.germ.Van z.p⁻¹ :=
  ⟨inv_mem a.mp,a.pole.inv.bound.small (by linarith [a.pos])⟩

theorem deriv (c : F) : a.germ.D c = z.D c/W := by
  change v.D c = _
  rw [a.cd,ratio]

theorem reg_log {c : F} (mc : c ∈ ambient z J) (nc : c ≠ 0) :
    a.germ.Reg (z.D c/c/W) := by
  rw [div_right_comm,← a.deriv]
  exact ⟨div_mem (a.closed _ mc) mc,((a.rate mc (v.exact_ord nc).bound).div
    (v.exact_ord nc)).mono (by simp)⟩

theorem ux : Specialize.Units a.germ (z.base J) := ⟨fun _ hu => sub (le_closure _ hu),a.units⟩

theorem uc : Specialize.Units a.germ (curve J z.K) :=
  ⟨sub,fun _ hu n => (a.unit hu n).ord_eq⟩

end BasePole

end Boundary

end

end QS.RankTransverse.V
