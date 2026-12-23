module

public import QS.Lib.IndependentClockExclusionLead
public import QS.Lib.ParticularPlaceSubstitute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Read a face of a row on leading germs, with two integer weight
vectors. No residue map to ℂ is assumed. Agreement of a checked
integer polynomial is transferred directly to the Laurent field. -/

@[expose] public section

namespace QS.ClockExclusion.Edge

open Cert ActiveClock MomentField PressurePlace PressurePlace.Face Weight

noncomputable section

structure Vertex where
  k : ℤ
  p : ℤ
  y : ℤ

def Vertex.w (v : Vertex) (i : ℕ) := v.k*curvature i + v.p*rate i + v.y*spin i

structure Between (v w : Vertex) (l r a b : ℚ) : Prop where
  left : 0 < l
  right : 0 < r
  curvature : l*v.k+r*w.k = 1
  speed : l*v.p+r*w.p = a
  spin : l*v.y+r*w.y = b

variable {u : Site} {a b l r : ℚ} {v w : Vertex} {x y : ℕ → Ser}
  {L R : ℤ} {p : CPoly}

theorem Between.cost_eq (h : Between v w l r a b) (i : ℕ) :
    cost a b i = l*v.w i+r*w.w i := by
  unfold cost Vertex.w
  push_cast
  rw [← h.speed,← h.spin]
  linear_combination -(Weight.curvature i:ℚ)*h.curvature

theorem Between.mono (h : Between v w l r a b)
    (he : ∀ i, u.Lead (x i) (y i) (cost a b i)) (m : ℕ) :
    u.Lead (mono x m) (mono y m) (l*deg v.w m + r*deg w.w m) := by
  have aux (n : ℕ) :
      u.Lead (∏ i ∈ Finset.range n, x i^digit m i)
        (∏ i ∈ Finset.range n, y i^digit m i) (l*degN v.w m n + r*degN w.w m n) := by
    induction n with
    | zero =>
      simp only [degN,Int.cast_zero,mul_zero,zero_add,Finset.range_zero,Finset.prod_empty]
      exact Site.Lead.refl (by rw [neg_zero]; exact .of_eq u.ho.one)
    | succ n ih =>
      rw [Finset.prod_range_succ,Finset.prod_range_succ,degN,degN]
      convert ih.mul ((he n).pow (digit m n)) using 1
      rw [h.cost_eq]
      push_cast
      ring
  have hf (v : Vertex) (i : ℕ) (hi : 19 ≤ i) : v.w i = 0 := by
    unfold Vertex.w Weight.curvature rate Weight.spin
    split_ifs <;> omega
  rw [mono_eq_prod _ (le_max_left m 19),mono_eq_prod _ (le_max_left m 19)]
  have ht := aux (max m 19)
  rw [deg_large _ (hf v) _ _ (le_max_right m 19),deg_large _ (hf w) _ _ (le_max_right m 19)] at ht
  exact ht

theorem Between.face (h : Between v w l r a b)
    (he : ∀ i, u.Lead (x i) (y i) (cost a b i)) (hg : good v.w w.w L R p = true) :
    u.Lead (eval x p) (eval y (top v.w w.w L R p)) (l*L+r*R) := by
  induction p with
  | nil =>
    simp only [top,List.filter_nil,eval_nil]
    exact Site.Lead.refl (.zero _)
  | cons e p ih =>
    have ht : (deg v.w e.2 ≤ L ∧ deg w.w e.2 ≤ R) ∧ good v.w w.w L R p = true :=
      by simpa [good] using hg
    have hh := (h.mono he e.2).scalar (intCast_mem u.F e.1)
    have hp := ih ht.2
    rw [eval_cons,top,List.filter_cons]
    simp only [decide_eq_true_eq]
    split
    next hq =>
      rw [eval_cons]
      rw [hq.1,hq.2] at hh
      exact hh.add hp
    next hq =>
      have hu : (l*deg v.w e.2 + r*deg w.w e.2:ℚ) < l*L+r*R := by
        have h₁ := ht.1.1
        have h₂ := ht.1.2
        rcases h₁.eq_or_lt with e₁|e₁
        · have hh := h₂.lt_of_ne (fun h₂ => hq ⟨e₁,h₂⟩)
          rw [e₁]
          exact add_lt_add_right (mul_lt_mul_of_pos_left (by exact_mod_cast hh) h.right) _
        exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (by exact_mod_cast e₁) h.left)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast h₂) h.right.le)
      simpa only [zero_add,top] using (hh.of_lt hu).add hp

theorem Between.compare (h : Between v w l r a b)
    (he : ∀ i, u.Lead (x i) (y i) (cost a b i)) (hg : good v.w w.w L R p = true)
    (hz : eval x p = 0) : Higher u.o (eval y (top v.w w.w L R p)) (-(l*L+r*R)) := by
  have hh := (h.face he hg).small.neg u.ho
  rwa [hz,zero_sub,neg_neg] at hh

theorem formula {σ : ℕ → Formula} {N : ℕ} {f : Formula}
    (h : PressurePlace.Face.check σ N p f = true) (z : ℕ → Ser) :
    eval (fun i => (σ i).val z) p = f.val z := by
  simp only [PressurePlace.Face.check,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← val_substitute z σ h.1.1.1,← Formula.eval_poly _ h.1.1.2,
    ← Formula.eval_poly _ h.1.2,h.2]

end
end QS.ClockExclusion.Edge
