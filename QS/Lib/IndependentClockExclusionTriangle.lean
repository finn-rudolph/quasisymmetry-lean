module

public import QS.Lib.IndependentClockExclusionEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Three vertices for the signed component between 2-a and a. -/

@[expose] public section

namespace QS.ClockExclusion.Edge

open Cert ActiveClock MomentField PressurePlace PressurePlace.Face Weight

noncomputable section

structure Triangle (v w t : Vertex) (l r s a b : ℚ) : Prop where
  first : 0 < l
  second : 0 < r
  third : 0 < s
  k : l*v.k+r*w.k+s*t.k = 1
  p : l*v.p+r*w.p+s*t.p = a
  y : l*v.y+r*w.y+s*t.y = b

variable {u : Site} {a b l r s : ℚ} {v w t : Vertex} {x y : ℕ → Ser}
  {L R S : ℤ} {p : CPoly}

def allThree (v w t : Vertex) (L R S : ℤ) (p : CPoly) :=
  p.all fun e => decide (deg v.w e.2 ≤ L ∧ deg w.w e.2 ≤ R ∧ deg t.w e.2 ≤ S)

def faceThree (v w t : Vertex) (L R S : ℤ) (p : CPoly) :=
  p.filter fun e => decide (deg v.w e.2 = L ∧ deg w.w e.2 = R ∧ deg t.w e.2 = S)

theorem Triangle.cost_eq (h : Triangle v w t l r s a b) (i : ℕ) :
    cost a b i = l*v.w i+r*w.w i+s*t.w i := by
  unfold cost Vertex.w
  push_cast
  rw [← h.p,← h.y]
  linear_combination -(Weight.curvature i:ℚ)*h.k

theorem Triangle.mono (h : Triangle v w t l r s a b)
    (he : ∀ i, u.Lead (x i) (y i) (cost a b i)) (m : ℕ) :
    u.Lead (mono x m) (mono y m) (l*deg v.w m + r*deg w.w m + s*deg t.w m) := by
  have aux (n : ℕ) :
      u.Lead (∏ i ∈ Finset.range n, x i^digit m i) (∏ i ∈ Finset.range n, y i^digit m i)
        (l*degN v.w m n + r*degN w.w m n + s*degN t.w m n) := by
    induction n with
    | zero =>
      simp only [degN,Int.cast_zero,mul_zero,zero_add,Finset.range_zero,Finset.prod_empty]
      exact Site.Lead.refl (by rw [neg_zero]; exact .of_eq u.ho.one)
    | succ n ih =>
      rw [Finset.prod_range_succ,Finset.prod_range_succ,degN,degN,degN]
      convert ih.mul ((he n).pow (digit m n)) using 1
      rw [h.cost_eq]
      push_cast
      ring
  have hf (v : Vertex) (i : ℕ) (hi : 19 ≤ i) : v.w i = 0 := by
    unfold Vertex.w Weight.curvature rate Weight.spin
    split_ifs <;> omega
  rw [mono_eq_prod _ (le_max_left m 19),mono_eq_prod _ (le_max_left m 19)]
  have ht := aux (max m 19)
  rw [deg_large _ (hf v) _ _ (le_max_right m 19),deg_large _ (hf w) _ _ (le_max_right m 19),
    deg_large _ (hf t) _ _ (le_max_right m 19)] at ht
  exact ht

theorem Triangle.face (h : Triangle v w t l r s a b)
    (he : ∀ i, u.Lead (x i) (y i) (cost a b i)) (hg : allThree v w t L R S p = true) :
    u.Lead (eval x p) (eval y (faceThree v w t L R S p)) (l*L+r*R+s*S) := by
  induction p with
  | nil =>
    simp only [faceThree,List.filter_nil,eval_nil]
    exact Site.Lead.refl (.zero _)
  | cons e p ih =>
    have ht : (deg v.w e.2 ≤ L ∧ deg w.w e.2 ≤ R ∧ deg t.w e.2 ≤ S) ∧
        allThree v w t L R S p = true := by simpa [allThree] using hg
    have hh := (h.mono he e.2).scalar (intCast_mem u.F e.1)
    have hp := ih ht.2
    rw [eval_cons,faceThree,List.filter_cons]
    simp only [decide_eq_true_eq]
    split
    next hq =>
      rw [eval_cons]
      rw [hq.1,hq.2.1,hq.2.2] at hh
      exact hh.add hp
    next hq =>
      have hu : (l*deg v.w e.2+r*deg w.w e.2+s*deg t.w e.2:ℚ) < l*L+r*R+s*S := by
        obtain ⟨ha,hb,hc⟩ := ht.1
        have ha' : (l*deg v.w e.2:ℚ) ≤ l*L :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast ha) h.first.le
        have hb' : (r*deg w.w e.2:ℚ) ≤ r*R :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hb) h.second.le
        have hc' : (s*deg t.w e.2:ℚ) ≤ s*S :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hc) h.third.le
        by_contra! hd
        apply hq
        exact ⟨by exact_mod_cast (mul_left_cancel₀ h.first.ne' (show l*(deg v.w e.2:ℚ) = l*L
          by linarith)),by exact_mod_cast (mul_left_cancel₀ h.second.ne'
          (show r*(deg w.w e.2:ℚ) = r*R by linarith)),by exact_mod_cast
          (mul_left_cancel₀ h.third.ne' (show s*(deg t.w e.2:ℚ) = s*S by linarith))⟩
      simpa only [zero_add,faceThree] using (hh.of_lt hu).add hp

end
end QS.ClockExclusion.Edge
