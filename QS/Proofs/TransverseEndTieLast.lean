module

public import QS.Data.TransverseEndTieCoefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Differentiate the leading M combination. Its drift disagrees with the first forced correction in Q and N. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

theorem Flow.tieC (h : Flow z) :
    z.D z.tieC = 2*(z.p-z.X)*z.tieC +
        37056*z.r*(4*z.X*z.p^2*z.T^4+2*z.p*z.tieA*z.T^4+4*z.p^2*z.T^3*z.tieB) := by
  simp only [Jet.tieC,h.der.add,h.der.mul,h.der.ofNat,h.der.const,h.der.pow,h.dK,h.dr,
    h.tieDp,h.tieDt]
  ring

theorem EndJet.tie_mem (w : EndJet z s J b Y) : z.tieC ∈ z.curve J := by
  have a : z.K ∈ z.curve J := IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states])
  have m : z.r ∈ z.curve J := by
    rw [show z.r = z.K⁻¹ from mul_left_cancel₀ (left_ne_zero_of_mul_eq_one w.flow.unit)
      (w.flow.unit.trans (mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one w.flow.unit)).symm)]
    exact inv_mem a
  rw [Jet.tieC]
  exact add_mem (mul_mem (mul_mem (mul_mem (ofNat_mem _ 37056) m) (pow_mem w.p 2)) (pow_mem w.T 4))
    (mul_mem (mul_mem (ofNat_mem _ 3528) a) ((z.curve J).algebraMap_mem _))

theorem TieStep.rate (w : TieStep z s J X Y T (-2/7) A B) {Z : E}
    (z0 : s.Top z.tieC (12/7) Z) :
    3528*s.real (z.c.higher 4 0)+37056*T^4*Y^2=0 ∧
    12/7*Y*Z-2*Y*Z-37056*(4*X*Y^2*T^4+2*Y*A*T^4+4*Y^2*T^3*B)=0 := by
  constructor
  · have l := (((s.num 37056).times w.pair.r).mul (w.p.pow 2) |>.mul (w.spin.pow 4)).change
      (b := 2) (by norm_num)
    have u := ((s.num 3528).times w.K).trailing (s.const (z.c.higher 4 0))
    have m := (l.add u).eq_of_eq (z0.raise (b := 2) (by norm_num)) rfl
    linear_combination m
  have a := ((((s.num 4).times w.tilt).mul (w.p.pow 2)).mul (w.spin.pow 4)).change
    (b := 24/7) (by norm_num)
  have b := ((((s.num 2).times w.p).mul w.a).mul (w.spin.pow 4)).change
    (b := 24/7) (by norm_num)
  have m := ((((s.num 4).times (w.p.pow 2)).mul (w.spin.pow 3)).mul w.b).change
    (b := 24/7) (by norm_num)
  have t := (((s.num 37056).times w.pair.r).mul ((a.add b).add m)).change
    (b := 10/7) (by norm_num)
  have r := (((s.num 2).times (w.data.speedInf w.K)).mul z0).change (b := 10/7) (by norm_num)
  have d := (w.data.diff w.data.tie_mem z0).change (b := 10/7) (by norm_num)
  have i := d.eq_of_eq (r.add t) w.data.flow.tieC
  push_cast at i
  linear_combination i

theorem TieStep.early (w : TieStep z s J X Y T c A B) (h : Correct z)
    (l : -2/7 < c) (u : c < 0) : A = 0 ∧ B = 0 := by
  have q := (mul_eq_zero.mp ((div_eq_zero_iff.mp (tieFirstQ h w l u)).resolve_right
    (by norm_num))).resolve_left (mul_ne_zero (by norm_num) w.nz)
  have n := (mul_eq_zero.mp ((div_eq_zero_iff.mp (tieFirstN h w l u)).resolve_right
    (by norm_num))).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ w.nz)) w.speed)
  have e : B*Y*(c:E)*(7*(c:E)+4)=0 := by
    linear_combination (8*n-(4802*(c:E)+1592)*q)/294
  have v := (mul_eq_zero.mp e).resolve_right (by exact_mod_cast (show 7*c+4 ≠ 0 by linarith))
  have b := (mul_eq_zero.mp ((mul_eq_zero.mp v).resolve_right (Rat.cast_ne_zero.mpr u.ne))).resolve_right w.speed
  rw [b] at q
  exact ⟨(mul_eq_zero.mp (show A*T = 0 by linear_combination q/8)).resolve_right w.nz,b⟩

set_option maxHeartbeats 1300000 in -- combine Q, N and the differentiated M coefficient
theorem TieStep.last (w : TieStep z s J X Y T (-2/7) A B) (h : Correct z) : False := by
  obtain ⟨a,m⟩ := w.rate (tieLastM h w)
  have q := tieLastQ h w
  have n := tieLastN h w
  apply mul_ne_zero (pow_ne_zero 5 w.nz) w.speed
  linear_combination 1175*T^2*Y*q/36588 + 175*n/1170816 + 25*m/4097856 +
    25*X*a/1365952 - 15475*T^4*Y*w.first/42686 + 494*T^2*Y*w.second/149401

theorem SpinTie.impossible (w : SpinTie z s J X Y T) (h : Correct z) : False := by
  rcases w.next with ⟨A,B,t⟩|⟨c,A,B,l,u,n,t⟩
  · exact t.last h
  obtain ⟨a,b⟩ := t.early h l u
  exact n.elim (· a) (· b)

end

end QS.RankTransverse.V
