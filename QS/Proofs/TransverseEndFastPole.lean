module

public import QS.Data.TransverseEndFastDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Two leading losses at a fast pole. Q allows one positive resonance for the defect. N eliminates it and the residue of the tilt. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

private theorem FastData.noPole (f : FastData z s J X Y T a A B)
    (h : Correct z) (p : 0 < a) (u : a < 2) : A = 0 ∧ B = 0 := by
  have q := fastOpenQ h f p u
  have e := f.toFastPoint.relation f.first f.second
  have r : A*(a:E)*((a:E)-1) = 0 := by
    linear_combination -e/4 - ((a:E)-2)*q/2
  by_cases n : A = 0
  · exact ⟨n,by rw [n] at q;linear_combination -2*q⟩
  have l := sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left
    (mul_ne_zero n (Rat.cast_ne_zero.mpr p.ne')))
  have v := (mul_eq_zero.mp ((div_eq_zero_iff.mp (fastOpenN h f p u)).resolve_right
    (by norm_num))).resolve_left (neg_ne_zero.mpr f.nz)
  rw [l] at q v
  have i : A = 0 := by linear_combination -(v+2*(168*s.real z.c.e+1320)*q)/1440
  exact (n i).elim

theorem FastPoint.noPole (w : FastPoint z s J X Y T) (h : Correct z) :
    ∃ A B, FastData z s J X Y T 0 A B := by
  rcases Scale.max_below w.defectA w.defectB 0 with ⟨A,B,r,t⟩|⟨a,A,B,p,u,r,t,n⟩
  · exact ⟨A,B,w,r,t⟩
  obtain ⟨l,k⟩ := (show FastData z s J X Y T a A B from ⟨w,r,t⟩).noPole h p u
  exact (n.elim (· l) (· k)).elim

theorem FastPoint.vanish (w : FastPoint z s J X Y T) (h : Correct z) : X = 0 := by
  obtain ⟨A,B,f⟩ := w.noPole h
  have q := fastBaseQ h f
  have r := w.relation f.first f.second
  rw [Rat.cast_zero] at r
  have v := (mul_eq_zero.mp ((div_eq_zero_iff.mp (fastBaseN h f)).resolve_right
    (by norm_num))).resolve_left (neg_ne_zero.mpr w.nz)
  by_contra m
  have g : X^2*(s.real z.c.e-6) = 0 := by linear_combination -q+r/4
  have e := sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left (pow_ne_zero _ m))
  rw [e] at v
  apply pow_ne_zero 2 m
  linear_combination (v+582*r)/288

theorem FastPoint.vanish_ord (w : FastPoint z s J X Y T) (h : Correct z) : Higher o z.X 0 := by
  simpa using w.tilt.better (w.vanish h)

end

end QS.RankTransverse.V
