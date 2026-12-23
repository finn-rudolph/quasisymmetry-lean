module

public import QS.Proofs.TransverseEndTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Derivative recurrences for the trial jet and the linearized curvature equation. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}

variable {z : Jet F} {s : Scale o z.K E} {J : F}
variable {j : ℚ} {Y U V W : E} {d : Trial}
namespace TestJet

variable (f : TestJet z s J Y d j U V W)
include f

theorem xg : f.win.Scaled z.X 1 (.pure 1) 0 := by
  unfold Window.Scaled
  rw [zpow_one,inv_mul_cancel₀ f.xn]
  simpa only [map_one] using f.win.constant 1

theorem rg : f.win.Scaled z.r (-2) d.recip (-s.real d.y*(U*s.real d.y)) := by
  have k : f.win.Fits (z.X⁻¹^(2:ℤ)*z.K) d.curv U := f.kg
  have p := k.mul (f.win.exactVal d.recip)
  unfold Window.Fits at p
  rw [d.prod f.inv] at p
  rw [show (Series4.pure 1).val z.X⁻¹ = 1 by simp [Series4.val,Series4.pure],mul_zero,add_zero] at p
  have r := f.normalizedR.neg.times p
  have e : -(z.X⁻¹^(-2:ℤ)*z.r) * (z.X⁻¹^(2:ℤ)*z.K*d.recip.val z.X⁻¹ - 1) =
      z.X⁻¹^(-2:ℤ)*z.r-d.recip.val z.X⁻¹ := by
    have a : z.X⁻¹^(-2:ℤ)*z.r*(z.X⁻¹^(2:ℤ)*z.K) = 1 := by
      rw [mul_mul_mul_comm,← zpow_add₀ f.win.tn,neg_add_cancel,zpow_zero,one_mul,mul_comm]
      exact f.data.flow.unit
    linear_combination -d.recip.val z.X⁻¹*a
  rw [e] at r
  exact r

theorem xinv : z.D z.X⁻¹ = -(z.X^2+2*z.r*z.T-z.r^2)*z.X⁻¹^2 := by
  rw [f.data.flow.der.inv f.xn,f.data.flow.dX]

set_option maxHeartbeats 1300000 in -- only the fourth coefficient of the parameter derivative changes
theorem drift : f.win.Fits (z.D z.X⁻¹) d.drift 0 := by
  have a := f.xg.square
  have b := (((f.win.number 2).mul f.rg).mul f.tg).higher.higher.higher
  have c := f.rg.square.higher.higher.higher.higher.higher.higher
  have g := ((a.add b).add c.neg).neg
  change f.win.Scaled (-(z.X^2+2*z.r*z.T+ -(z.r^2))) 2 _ _ at g
  unfold Window.Scaled at g
  rw [zpow_ofNat,← sub_eq_add_neg,mul_comm,← f.xinv] at g
  apply g.trans
  · simp only [Trial.drift,Series4.prod,Series4.plus,Series4.var,Series4.neg,Series4.pure,
      Trial.recip,Trial.spin,Series4.mk.injEq]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> ring
  simp

theorem diff {x : F} {n : ℕ} {q : Series4} {A : E} (a : f.win.Scaled x (n:ℤ) q A)
    (b : x ∈ z.curve J) :
    f.win.Scaled (z.D x) ((n:ℤ)+1) (q.step d.drift n) (((n:E)-(j:E))*A) :=
  Window.Scaled.diff f.data a b (inv_mem f.data.X) (inv_mul_cancel₀ f.nz) f.drift rfl

set_option maxHeartbeats 1200000 in -- compare actual and trial curvature drifts through degree four
theorem curvature : (j:E)*U+2*s.real d.B*V=0 := by
  have k := f.diff (n := 2) f.kg (IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states]))
  have p := ((f.win.number 2).mul f.kg).mul (f.pg.add f.xg.neg)
  rw [← sub_eq_add_neg,← f.data.flow.dK] at p
  have e : d.curv.step d.drift 2 =
      ((Series4.pure 2).prod d.curv).prod (d.velo.plus (Series4.pure 1).neg) := by
    simp only [Series4.step,Series4.euler,Series4.pure,Series4.prod,Series4.neg,Series4.plus,
      Trial.curv,Trial.drift,Trial.velo,Series4.mk.injEq]
    push_cast
    refine ⟨?_,?_,?_,?_,?_⟩ <;> ring
  rw [e] at k
  unfold Window.Scaled at k p
  have a := k.compare p rfl
  simp only [Series4.prod,Series4.plus,Series4.neg,Series4.pure,Trial.curv,Trial.velo,
    map_add,map_mul,map_neg,map_ofNat,map_one,Nat.cast_ofNat] at a
  linear_combination -a

end TestJet

end

end QS.RankTransverse.V
