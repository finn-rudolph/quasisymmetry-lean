module

public import QS.Proofs.TransverseAlgSmallP
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The stationary projective cases. The seventh weight of N excludes the two spurious directions
with b zero. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Projective

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {R : Type} [Field R] [CharZero R] [Algebra ℝ R]
variable {v : QS.MixedArc.Place F} {z : Jet F} {J : F}

variable {E : R → R} {ψ : regular (passive v) →ₐ[ℝ] R} {σ : Reduction ψ E}

variable {x t a b s m : R}

namespace Equilibrium

theorem fixed_zero (p : Equilibrium x 1 t a 0 s m) (n : Fixed.test x t m = 0) :
    x = 0 ∧ a = 0 ∧ s = 0 ∧ t^2 = 1 := by
  have g : a = m := by linear_combination p.P
  have r : s = 0 := by rw [p.B,mul_zero]
  subst m
  subst s
  have h := p.Q
  unfold quartic at h
  unfold Fixed.test at n
  have e : x = 0 ∧ a = 0 := by
    rcases p.fixedX with f|f
    · subst x
      have u : a*(3*a-2)=0 := by linear_combination -p.A/2
      rcases mul_eq_zero.mp u with i|i
      · exact ⟨rfl,i⟩
      rw [show a = 2/3 by linear_combination i/3] at h n
      have t₁ : t^2 = -1 := by linear_combination -243*n/4096
      have t₂ : 117*t^2+145 = 0 := by linear_combination 81*h/32
      have : (28:R) = 0 := by linear_combination t₂ - 117*t₁
      norm_num at this
    subst x
    have u : a*(a-1)=0 := by linear_combination -p.A/5
    rcases mul_eq_zero.mp u with i|i
    · exact ⟨i,i⟩
    rw [sub_eq_zero.mp i] at h n
    have f : t^2 = 0 := by linear_combination -h/54
    have : (384:R) = 0 := by linear_combination -n-(36*t^2+420)*f
    norm_num at this
  rw [e.1,e.2] at h
  exact ⟨e.1,e.2,rfl,by linear_combination h/64⟩

theorem fixed_nonzero (p : Equilibrium x 1 t a b s m) (n : b ≠ 0) :
    t^2 = -1 ∧ b = -t*(a+2) ∧ 4*a+a*x+x = 0 ∧
    2*s = -t*(x*(1+a)+4*a-4*a^2-8) := by
  have f : b = t*(m-a) := by linear_combination p.T
  have g : s = m*b := p.B
  have e : t^2 = -1 := by
    apply mul_left_cancel₀ n
    linear_combination -t*p.P + p.T
  have z : Equilibrium x 1 t a (t*(m-a)) (m*(t*(m-a))) m := by
    rw [← f,← g]; exact p
  obtain ⟨u,v⟩ := reduce_iso e z
  have h : m = -2 ∧ 4*a+a*x+x = 0 := by
    rcases p.fixedX with h|h
    · subst x
      have r : a*(m-2+2*a)=0 := by linear_combination -p.A/2
      rcases mul_eq_zero.mp r with w|w
      · subst a
        exact ⟨by linear_combination case0 u v,by ring⟩
      rw [show m = 2-2*a by linear_combination w] at u v
      exact (one_ne_zero (case1 u v)).elim
    subst x
    have r : (a-1)*(m+4*a)=0 := by linear_combination -p.A
    rcases mul_eq_zero.mp r with w|w
    · rw [sub_eq_zero.mp w] at u v ⊢
      exact ⟨by linear_combination case2 u v,by linear_combination 2*case2 u v⟩
    rw [show m = -4*a by linear_combination w] at u v
    exact (one_ne_zero (case3 u v)).elim
  refine ⟨e,by rw [f,h.1]; ring,h.2,?_⟩
  have r := p.A
  rw [h.1] at r
  rw [g,f,h.1]
  linear_combination t*r

end Equilibrium

theorem listed (q : Generic z J v) (hj : J^2 = -1) (hn : z.N = 0)
    (st : Stationary z v) : Listed z J v := by
  obtain ⟨R,iR,cR,aR,E,ψ,σ,x,t,a,b,s,m,h⟩ := st
  rcases h with ⟨pn,po,p,h,K,r,j⟩|⟨W,mw,n,o,p,h⟩
  · refine .inr ⟨⟨pn,po,p.bounded⟩,?_⟩
    by_cases e : b = 0
    · subst b
      obtain ⟨f,g,k,i⟩ := h.fixed_zero (j.required hn)
      exact .inl (p.angle f g (by rw [k]; ring) (by linear_combination 2*i))
    obtain ⟨i,f,g,k⟩ := h.fixed_nonzero e
    have pj := Image.value σ (x := J) ⟨by simp [passive],
      Evaluation.bounded v _ q.unit (IntermediateField.subset_adjoin ℝ _ (by simp))⟩
    have sj := pj.sq.eq (Image.one σ).neg hj
    right
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (i.trans sj.symm) with e|e
    · refine ⟨-J,.inr rfl,p.isotropic pj.neg (by rw [neg_neg,e]) ?_ g ?_⟩
      · rw [← e,f]
      rw [← e,k]
    refine ⟨J,.inl rfl,p.isotropic pj e ?_ g ?_⟩
    · rw [f,e,neg_neg]
    rw [k,e,neg_neg]
  exact .inl ⟨W,mw,n,o,p.bounded,h.smaller p⟩

end Fast.Projective

end

end QS.RankTransverse.V
