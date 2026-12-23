module

public import QS.Proofs.TransverseEndMix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The mixed reciprocal drift first receives a correction at order three. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J : F}
variable {l : ℚ} {Y U V W : E} {d : Mix}
namespace MixJet

variable (f : MixJet z s J Y d l U V W)
include f

theorem xg : f.win.Scaled z.X 1 (.pure 1) 0 := by
  unfold CWindow.Scaled
  rw [zpow_one,inv_mul_cancel₀ f.base.xn]
  simpa only [map_one] using f.win.constant 1

theorem rg : f.win.Scaled z.r (-2) d.recip (-(-3711/57904)*(U*(-3711/57904))) := by
  have k : f.win.Fits (z.X⁻¹^(2:ℤ)*z.K) d.curv U := f.kg
  have p := k.mul (f.win.exactVal d.recip)
  unfold CWindow.Fits at p
  rw [d.prod] at p
  rw [show (Cube.pure 1).val f.win.cc.coef z.X⁻¹ = 1 by simp [Cube.val,Cube.pure],mul_zero,add_zero] at p
  have r := f.base.normalizedR.neg.times p
  have e : -(z.X⁻¹^(-2:ℤ)*z.r) * (z.X⁻¹^(2:ℤ)*z.K*d.recip.val f.win.cc.coef z.X⁻¹ - 1) =
      z.X⁻¹^(-2:ℤ)*z.r-d.recip.val f.win.cc.coef z.X⁻¹ := by
    have a : z.X⁻¹^(-2:ℤ)*z.r*(z.X⁻¹^(2:ℤ)*z.K) = 1 := by
      rw [mul_mul_mul_comm,← zpow_add₀ f.win.tn,neg_add_cancel,zpow_zero,one_mul,mul_comm]
      exact f.base.data.flow.unit
    linear_combination -d.recip.val f.win.cc.coef z.X⁻¹*a
  rw [e] at r
  simp only [Mix.recip,map_div₀,map_ofNat,map_neg] at r
  exact r

theorem xinv : z.D z.X⁻¹ = -(z.X^2+2*z.r*z.T-z.r^2)*z.X⁻¹^2 := by
  rw [f.base.data.flow.der.inv f.base.xn,f.base.data.flow.dX]

set_option maxHeartbeats 1300000 in -- only the third coefficient of the parameter derivative changes
theorem drift : f.win.Fits (z.D z.X⁻¹) d.drift 0 := by
  have a := f.xg.square
  have b := (((f.win.number 2).mul f.rg).mul f.tg).higher.higher.higher
  have c := f.rg.square.higher.higher.higher.higher.higher.higher
  have g := ((a.add b).add c.neg).neg
  change f.win.Scaled (-(z.X^2+2*z.r*z.T+ -(z.r^2))) 2 _ _ at g
  unfold CWindow.Scaled at g
  rw [zpow_ofNat,← sub_eq_add_neg,mul_comm,← f.xinv] at g
  apply g.trans
  · simp only [Mix.drift,Cube.prod,Cube.plus,Cube.var,Cube.neg,Cube.pure,
      Mix.recip,Mix.spin,Cube.mk.injEq]
    refine ⟨?_,?_,?_,?_⟩ <;> ring
  simp

theorem diff {x : F} {n : ℕ} {q : Cube} {A : E} (a : f.win.Scaled x (n:ℤ) q A)
    (b : x ∈ z.curve J) :
    f.win.Scaled (z.D x) ((n:ℤ)+1) (q.step d.drift n) (((n:E)-(l:E))*A) :=
  CWindow.Scaled.diff f.base.data a b (inv_mem f.base.data.X) (inv_mul_cancel₀ f.base.nz) f.drift rfl

set_option maxHeartbeats 1200000 in -- compare actual and trial curvature drifts through degree three
theorem curvature : (l:E)*U+2*(-57904/3711)*V=0 := by
  have k := f.diff (n := 2) f.kg (IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states]))
  have p := ((f.win.number 2).mul f.kg).mul (f.pg.add f.xg.neg)
  rw [← sub_eq_add_neg,← f.base.data.flow.dK] at p
  have e : d.curv.step d.drift 2 =
      ((Cube.pure 2).prod d.curv).prod (d.velo.plus (Cube.pure 1).neg) := by
    simp only [Cube.step,Cube.euler,Cube.pure,Cube.prod,Cube.neg,Cube.plus,
      Mix.curv,Mix.drift,Mix.velo,Cube.mk.injEq]
    push_cast
    refine ⟨?_,?_,?_,?_⟩ <;> ring
  rw [e] at k
  unfold CWindow.Scaled at k p
  have a := k.compare p rfl
  simp only [Cube.prod,Cube.plus,Cube.neg,Cube.pure,Mix.curv,Mix.velo,
    map_add,map_mul,map_neg,map_div₀,map_ofNat,map_one,Nat.cast_ofNat] at a
  linear_combination -a

end MixJet

end

end QS.RankTransverse.V
