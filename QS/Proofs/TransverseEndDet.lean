module

public import QS.Proofs.TransverseEndSmall
public import QS.Data.TransverseEndOuter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The determinant of the three affine rows in the normalized norm and the profile parameter. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

private theorem cubic_nonzero (a : ℚ) (h : 1 < a ∨ a < -2) :
    -18*a^3*(a+2)*(185*a^3+378*a^2+216*a+32) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ?_)) ?_) ?_
  · rcases h with v|v <;> linarith
  · rcases h with v|v <;> linarith
  rcases h with v|v
  · nlinarith [pow_pos (show 0 < a by linarith) 3]
  nlinarith [pow_pos (show 0 < -a-2 by linarith) 3,sq_nonneg (-a-2)]

set_option maxHeartbeats 1200000 in -- expand the determinant
private theorem det_cancel (B Z D : E)
    (q : 8*Z*B^2+40*Z*B+32*Z+B*D+2*B+4=0)
    (c : 152*Z*B^3+216*Z*B^2-64*Z+3*B^2*D+B^2-4*B-8=0)
    (m : 1754*Z*B^4+4864*Z*B^3+3728*Z*B^2-96*Z*B-768*Z+
      40*B^3*D+50*B^3+45*B^2*D+85*B^2-60*B-96=0) :
    -18*B^3*(B+2)*(185*B^3+378*B^2+216*B+32) = 0 := by
  linear_combination 2*B^2*(409*B^4+444*B^3-732*B^2-1136*B-288)*q +
    6*B*(239*B^4+484*B^3+108*B^2-256*B-128)*c -
    32*B*(B+1)*(4*B^2-B-2)*m

theorem LargeSign.noZer (w : LargeSign z s J I L (-2) b Y) (h : Correct z)
    (pb : 2 < b) : False := by
  obtain ⟨i,j,T,v⟩ := w.lastZer h pb
  have a : (b:E)-1 ≠ 0 := by exact_mod_cast (show b-1 ≠ 0 by linarith)
  have n : (b:E) ≠ 0 := Rat.cast_ne_zero.mpr (by linarith)
  have q := (mul_eq_zero.mp (edge_ZerLastSQ pb i j h.Q (w.atZer v) w.data.flow w.top w.sq)).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ w.nz)) n)
  have c := (mul_eq_zero.mp (edge_ZerLastSC pb i j h.C (w.atZer v) w.data.flow w.top w.sq)).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) w.toSignAt.ne) (pow_ne_zero _ w.nz)) a)
  have m := (mul_eq_zero.mp (edge_OuterZeroSM pb i j h.M (w.atZer v) w.data.flow w.top w.sq)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ w.nz)) a)
  have d := det_cancel (-(b:E)) (-(T*Y)) (s.real z.c.e)
    (by linear_combination -q) (by linear_combination c) (by linear_combination -m)
  apply cubic_nonzero (-b) (Or.inr (by linarith))
  exact_mod_cast d

set_option maxHeartbeats 1000000 in -- compare the two M formulas across the exceptional exponent
theorem LargeSign.onlyTwo (w : LargeSign z s J I L 2 b Y) (h : Correct z)
    (pb : 1 < b) : b = 2 := by
  by_contra r
  obtain ⟨T,v⟩ := w.lastInf h pb
  have a : (b:E)+1 ≠ 0 := by exact_mod_cast (show b+1 ≠ 0 by linarith)
  have n : (b:E) ≠ 0 := Rat.cast_ne_zero.mpr (by linarith)
  have q := (mul_eq_zero.mp (edge_InfLastSQ pb h.Q (w.atInf v) w.data.flow w.top w.sq)).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ w.nz)) n)
  have c := (mul_eq_zero.mp (edge_InfLastSC pb h.C (w.atInf v) w.data.flow w.top w.sq)).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) w.toSignAt.ne) (pow_ne_zero _ w.nz)) a)
  apply cubic_nonzero b (Or.inl pb)
  suffices d : -18*(b:E)^3*((b:E)+2)*(185*(b:E)^3+378*(b:E)^2+216*(b:E)+32)=0 by
    exact_mod_cast d
  refine det_cancel (b:E) (T*Y) (s.real z.c.e) (by linear_combination q) (by linear_combination c) ?_
  rcases lt_or_gt_of_ne r with l|l
  · have t := (mul_eq_zero.mp (edge_PiBigSM pb l h.M (w.atInf v) w.data.flow w.top w.sq)).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ w.nz)) (pow_ne_zero _ n))
    have pi : z.c.higher 1 3 = z.c.e*z.c.j/4 := by
      apply s.real.injective
      rw [map_div₀,map_mul,map_ofNat]
      linear_combination t/4
    have m := (mul_eq_zero.mp (edge_OuterMiddleSM pb l pi h.M (w.atInf v) w.data.flow w.top w.sq)).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ w.nz)) a)
    linear_combination m
  have m := (mul_eq_zero.mp (edge_OuterLargeSM l h.M (w.atInf v) w.data.flow w.top w.sq)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ w.nz)) a)
  linear_combination m

end

end QS.RankTransverse.V
