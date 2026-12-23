module

public import QS.Proofs.TransverseAlgPreserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! When p is smaller than X, compare Q on two successive scales. The coefficient of X² vanishes
identically. Its Euler derivatives then give the two rate identities. -/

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

theorem dp : v.Bound (z.D z.p) (-m-1) := by
  have t := (a.rate a.mp a.pole.bound).mul a.big.bound
  rwa [a.cd,ratio,div_mul_cancel₀ _ a.big.ne,← sub_eq_add_neg] at t

theorem spin : v.Bound (area z) (-1) := by
  have b := ((((a.pole.bound.mul (a.bound a.mU)).mul a.diff).div (v.num 2)).sub
    ((a.g.bound.mul a.dp).mono (by linarith))).div a.temp
  rw [← a.polar,mul_div_cancel_left₀ _ a.temp.ne] at b
  exact b.mono (by linarith)

/-- The terms lost in dividing Q by pX. -/
theorem compare (l : m < 1) :
    v.Small (A z*z.D z.p+gamma z*z.X^2-slope z*z.p*z.X+
      4*algebraMap ℝ F z.c.j*z.T*z.X) (-m-1) := by
  have q := a.bound (sub_mem (mul_mem (ofNat_mem _ 4) a.mV) (mul_mem (ofNat_mem _ 8) a.mU))
  have t := ((((v.num 4).bound.mul (a.bound a.mr)).mul a.spin).small
    (by linarith [a.pos] : -m-1 < 0+0 + -1)).sub (a.linear.small (by linarith))
  convert t.sub ((q.mul (a.pole.bound.pow 2)).small (by push_cast; linarith)) using 1
  have e := a.row
  unfold rest at e
  linear_combination e

theorem degenerate (l : m < 1) : gamma z = 0 := by
  have x : v.Exact z.X (-1) := by
    rcases a.chart with ⟨e,_⟩|⟨e,_⟩
    · have f := a.big
      rw [e] at f
      linarith [a.pole.eq f]
    rw [← e]; exact a.big
  have t := ((a.compare l).bound.sub
    (((((v.num 4).bound.mul (v.real z.c.j)).mul a.temp.bound).mul a.tilt).mono
      (by linarith))).add ((((a.bound a.mS).mul a.pole.bound).mul a.tilt).mono (by linarith))
  have b := t.sub (((a.bound a.mA).mul a.dp).mono (by linarith))
  rw [add_sub_cancel_right,sub_add_cancel,add_sub_cancel_left] at b
  by_contra n
  have e := ((a.unit a.mG n).mul (x.pow 2)).le b
  push_cast at e
  linarith

theorem eqA (l : m < 1) :
    z.euler (A z) = A z/2+(3-d z)*z.K := by
  have h := a.state.euler
  have g := a.degenerate l
  unfold gamma V₂ at g
  rw [A,h.add,h.mul,h.mul (2:F),h.ofNat,h.ofNat,a.state.eulerK a.moving]
  linear_combination g

theorem eqS (l : m < 1) :
    z.euler (slope z-3*A z/2-(3-d z)*z.K) = 0 := by
  have h := a.state.euler
  have g := a.degenerate l
  unfold gamma V₂ at g
  have s : slope z-3*A z/2-(3-d z)*z.K =
      -8*U z+4*z.G-4*(algebraMap ℝ F z.c.I)^2-d z*z.K := by
    unfold slope A V₂
    linear_combination 2*g
  have t : z.euler (d z) = 0 := by rw [d,h.sub,h.ofNat,h.const,sub_zero]
  rw [s]
  simp only [h.sub,h.add,h.mul,h.neg,h.ofNat,h.sq,h.const,a.state.eulerK a.moving,t]
  rw [show z.euler z.G = U z from rfl]
  linear_combination -2*g

end BasePole

end Boundary

end

end QS.RankTransverse.V
