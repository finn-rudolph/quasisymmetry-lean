module

public import QS.Proofs.TransverseAlgMotion
public import Mathlib.RingTheory.PowerSeries.Derivative
import QS.Proofs.TransverseMotion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Separate the homogeneous degree problem from passage to the compact chart. Formal motion uses
the principal field before subtracting the rate of the scale. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField PowerSeries

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Projective

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {R : Type} [Field R] [CharZero R] [Algebra ℝ R]
variable {v : QS.MixedArc.Place F} {z : Jet F} {J : F}

variable {E : R → R} {ψ : regular (passive v) →ₐ[ℝ] R} {σ : Reduction ψ E}

def Family (x u t a b s : R) :=
  (x = 0 ∧ u = 0 ∧ t = 0 ∧ s^2+4*a^4 = 0) ∨
  (x = 0 ∧ a = 0 ∧ s+2*u*b = 0 ∧ (b+2*t)^2 = 2*(u^2+t^2)) ∨
  (∃ j : R, j^2 = -1 ∧ t = -j*u ∧ b = j*(a+2*u) ∧ 4*a*u+a*x+u*x = 0 ∧
    2*s = j*(x*(u+a)+4*u*a-4*a^2-8*u^2))

open Motion.Weight

variable {x u t a b s m : R}

/-- Degree bound for the homogeneous system. The three known families account for all
nonstationary projective directions. -/
theorem curves (d : Motion R) (e : Initial d x u t a b s) :
    Family x u t a b s ∨ ∃ m, Equilibrium x u t a b s m := by
  rcases d.classify e with (h | h | ⟨j, hj, ht, hb, hr, hs⟩) | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · simp only [QS.IndependentClock.Shell.Direction.slots] at ht hb hr hs
    refine .inl (.inr (.inr ⟨j, eq_neg_of_add_eq_zero_left hj, ?_, sub_eq_zero.mp hb, ?_, ?_⟩))
    · linear_combination ht
    · linear_combination hr
    · linear_combination hs
  exact .inr h

variable {W : F}

theorem Family.small (h : Family x 0 t a b s) (p : Point σ z W x 0 t a b s) :
    (chart z W).exceptional v := by
  refine ⟨vanish p.pu rfl,?_⟩
  rcases h with ⟨e,_,f,g⟩|⟨e,f,g,l⟩|⟨j,hj,ht,hb,r,k⟩
  · have f₄ : Image σ ((chart z W).a^4) (a^4) := by simpa only [← pow_mul] using p.pa.sq.sq
    exact .inr (.inl ⟨vanish p.px e,vanish p.pt f,
      vanish (p.ps.sq.add ((Image.num σ 4).mul f₄)) g⟩)
  · exact .inl (p.angle e f g l)
  simp only [mul_zero,zero_mul,add_zero,zero_add,zero_pow (by decide : (2:ℕ) ≠ 0),
    sub_zero] at ht hb r k
  right
  rcases mul_eq_zero.mp r with g|g
  · rw [g] at k hb
    exact .inr (.inl ⟨vanish p.pt ht,vanish p.pa g,vanish p.pb (by rw [hb,mul_zero]),
      vanish p.ps (by linear_combination k/2)⟩)
  have e : s = -2*j*a^2 := by rw [g] at k; linear_combination k/2
  have f₄ : Image σ ((chart z W).a^4) (a^4) := by simpa only [← pow_mul] using p.pa.sq.sq
  exact .inl ⟨vanish p.px g,vanish p.pt ht,
    vanish (p.ps.sq.add ((Image.num σ 4).mul f₄)) (by rw [e]; linear_combination 4*a^4*hj)⟩

theorem Family.large (h : Family x 1 t a b s) (p : Point σ z z.p x 1 t a b s)
    (d : Dominant z v) (q : Generic z J v) (hj : J^2 = -1) : Listed z J v := by
  refine .inr ⟨d,?_⟩
  rcases h with ⟨_,e,_⟩|⟨e,f,g,l⟩|⟨j,sj,ht,hb,r,k⟩
  · exact (one_ne_zero e).elim
  · exact .inl (p.angle e f g l)
  simp only [mul_one,one_mul,one_pow] at ht hb r k
  have pj := Image.value σ (x := J) ⟨by simp [passive],
    Evaluation.bounded v _ q.unit (IntermediateField.subset_adjoin ℝ _ (by simp))⟩
  have g := pj.sq.eq (Image.one σ).neg hj
  right
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sj.trans g.symm) with l|l
  · exact ⟨J,.inl rfl,p.isotropic (pj.replace rfl l.symm) ht hb r k⟩
  exact ⟨-J,.inr rfl,p.isotropic (pj.neg.replace rfl l.symm) ht hb r k⟩

/-- The limits of homogeneous derivatives are read before taking
residues. Only the first five component derivatives are needed. -/
def Reads (σ : Reduction ψ E) (z : Jet F) (d : Motion R) : Prop :=
  ∀ n : ℕ, n ≤ 5 →
    Top σ z.p (n+1) (z.D^[n] z.p) (constantCoeff (derivative^[n] d.u)) ∧
    Top σ z.p (n+1) (z.D^[n] z.T) (constantCoeff (derivative^[n] d.t))

theorem Reads.fixed {d : Motion R} (h : Reads σ z d)
    (e : Initial d x 1 t a b s) (p : Equilibrium x 1 t a b s m)
    (q : Generic z J v) (d₁ : Dominant z v) (d₂ : Point σ z z.p x 1 t a b s)
    (f : Flow z) : ∃ K r, Fixed σ z x t m K r := by
  have k := Image.value σ (x := z.K) ⟨by simp [passive],Evaluation.bounded v _ q.unit
    (IntermediateField.subset_adjoin ℝ _ (by simp))⟩
  have r := Image.value σ (x := z.r) ⟨by simp [passive],Evaluation.bounded v _ q.unit
    (by rw [← Tilt.base_eq]; exact Tilt.memr f)⟩
  have hp (n : ℕ) (i : n ≤ 5) :
      Top σ z.p (n+1) (z.D^[n] z.p) ((n.factorial:R)*m^n) := by
    have w := (h n i).1
    rw [component e p Motion.Weight.u,e.2.1,mul_one] at w
    exact w
  have ht (n : ℕ) (i : n ≤ 5) :
      Top σ z.p (n+1) (z.D^[n] z.T) ((n.factorial:R)*m^n*t) := by
    have w := (h n i).2
    rw [component e p Motion.Weight.t,e.2.2.1] at w
    exact w
  refine ⟨_,_,Image.small σ ⟨by simp [passive],by rw [one_div]; exact d₁.inverse⟩,
    Top.const _ k, Top.const _ r, ⟨by rw [pow_one]; exact d₂.px⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [pow_zero,mul_one,one_mul,pow_one,Function.iterate_succ_apply',Function.iterate_zero_apply,
      show ((0:ℕ).factorial : R) = 1 by norm_num [Nat.factorial]] using hp 0 (by decide)
  · simpa only [pow_zero,mul_one,one_mul,pow_one,Function.iterate_succ_apply',Function.iterate_zero_apply,
      show ((0:ℕ).factorial : R) = 1 by norm_num [Nat.factorial]] using ht 0 (by decide)
  · simpa only [pow_zero,mul_one,one_mul,pow_one,Function.iterate_succ_apply',Function.iterate_zero_apply,
      show ((1:ℕ).factorial : R) = 1 by norm_num [Nat.factorial]] using hp 1 (by decide)
  · simpa only [pow_zero,mul_one,one_mul,pow_one,Function.iterate_succ_apply',Function.iterate_zero_apply,
      show ((1:ℕ).factorial : R) = 1 by norm_num [Nat.factorial]] using ht 1 (by decide)
  · simpa only [pow_zero,mul_one,one_mul,pow_one,Function.iterate_succ_apply',Function.iterate_zero_apply,
      show ((2:ℕ).factorial : R) = 2 by norm_num [Nat.factorial]] using hp 2 (by decide)
  · simpa only [pow_zero,mul_one,one_mul,pow_one,Function.iterate_succ_apply',Function.iterate_zero_apply,
      show ((2:ℕ).factorial : R) = 2 by norm_num [Nat.factorial]] using ht 2 (by decide)
  · simpa only [pow_zero,mul_one,one_mul,pow_one,Function.iterate_succ_apply',Function.iterate_zero_apply,
      show ((3:ℕ).factorial : R) = 6 by norm_num [Nat.factorial]] using hp 3 (by decide)
  · simpa only [pow_zero,mul_one,one_mul,pow_one,Function.iterate_succ_apply',Function.iterate_zero_apply,
      show ((3:ℕ).factorial : R) = 6 by norm_num [Nat.factorial]] using ht 3 (by decide)
  · simpa only [pow_zero,mul_one,one_mul,pow_one,Function.iterate_succ_apply',Function.iterate_zero_apply,
      show ((4:ℕ).factorial : R) = 24 by norm_num [Nat.factorial]] using hp 4 (by decide)
  · simpa only [pow_zero,mul_one,one_mul,pow_one,Function.iterate_succ_apply',Function.iterate_zero_apply,
      show ((4:ℕ).factorial : R) = 24 by norm_num [Nat.factorial]] using ht 4 (by decide)
  · simpa only [pow_zero,mul_one,one_mul,pow_one,Function.iterate_succ_apply',Function.iterate_zero_apply,
      show ((5:ℕ).factorial : R) = 120 by norm_num [Nat.factorial]] using hp 5 (by decide)
  · simpa only [pow_zero,mul_one,one_mul,pow_one,Function.iterate_succ_apply',Function.iterate_zero_apply,
      show ((5:ℕ).factorial : R) = 120 by norm_num [Nat.factorial]] using ht 5 (by decide)

def Compact (z : Jet F) (v : QS.MixedArc.Place F) : Prop :=
  ∃ (R : Type) (_ : Field R) (_ : CharZero R) (_ : Algebra ℝ R) (E : R → R)
    (ψ : regular (passive v) →ₐ[ℝ] R) (σ : Reduction ψ E)
    (x u t a b s : R) (d : Motion R), Initial d x u t a b s ∧
    ((u = 1 ∧ z.p ≠ 0 ∧ v.ord z.p < 0 ∧ Point σ z z.p x u t a b s ∧ Reads σ z d) ∨
    (u = 0 ∧ ∃ W ∈ ({z.X,z.T,z.D z.G/(2*z.G),(z.p*z.D z.T-z.T*z.D z.p)/z.G} : Set F),
      W ≠ 0 ∧ v.ord W < 0 ∧ Point σ z W x u t a b s))

theorem Compact.list (c : Compact z v) (h : Correct z) (q : Generic z J v) (hj : J^2 = -1) :
    Listed z J v := by
  obtain ⟨R,iR,cR,aR,E,ψ,σ,x,u,t,a,b,s,d,e,g⟩ := c
  rcases g with ⟨rfl,n,o,p,f⟩|⟨rfl,W,mw,n,o,p⟩
  · have dom : Dominant z v := ⟨n,o,p.bounded⟩
    rcases curves d e with c|⟨m,k⟩
    · exact c.large p dom q hj
    exact listed q hj h.N ⟨R,iR,cR,aR,E,ψ,σ,x,t,a,b,s,m,.inl
      ⟨n,o,p,k,f.fixed e k q dom p h.toFlow⟩⟩
  rcases curves d e with c|⟨m,k⟩
  · exact .inl ⟨W,mw,n,o,p.bounded,c.small p⟩
  exact listed q hj h.N ⟨R,iR,cR,aR,E,ψ,σ,x,t,a,b,s,m,.inr ⟨W,mw,n,o,p,k⟩⟩

end Fast.Projective

end

end QS.RankTransverse.V
