module

public import QS.Proofs.TransverseEndResidue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ComputeDegree
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! The rationality of the pole exponent excludes the cubic factor of the determinant. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

private theorem no_minor_cubic (a : ℚ) (p : 0 < a) (u : a < 2) :
    a^3+15*a^2+21*a-18 ≠ 0 := by
  intro f
  let q : Polynomial ℤ := Polynomial.X^3+15*Polynomial.X^2+21*Polynomial.X-18
  have m : q.Monic := by dsimp [q]; monicity!
  have r : Polynomial.aeval a q = 0 := by simpa only [q,map_sub,map_add,map_mul,map_pow,map_ofNat,Polynomial.aeval_X] using f
  obtain ⟨v,h,_⟩ := exists_integer_of_is_root_of_monic m r
  have e : a = v := by simpa using h
  rw [e] at p u f
  have x : 0 < v := by exact_mod_cast p
  have y : v < 2 := by exact_mod_cast u
  rw [show v=1 by omega] at f
  norm_num at f

private theorem only_one (a : ℚ) (p : 0 < a) (u : a < 2)
    (v : -24*a*(a-4)*(a-1)*(a+2)*(a^3+15*a^2+21*a-18)=0) : a=1 := by
  by_contra n
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by norm_num) p.ne') (by linarith)) (sub_ne_zero.mpr n)) (by linarith)) (no_minor_cubic a p u)) v

set_option maxHeartbeats 1500000 in -- expand the three cofactors
private theorem minor_det (L T B D : E) (n : L ≠ 0)
    (q : L*B^2-9*L*B+8*L+T*(4*B^3-28*B^2+24*B)+D*(2*L*B-4*L)=0)
    (r : 3*L*B^3-26*L*B^2+69*L*B-40*L+T*(12*B^4+112*B^3+212*B^2+168*B)+
      D*(18*L*B^2+2*L*B+20*L)=0)
    (m : 48*L*B^3+347*L*B^2-699*L*B+280*L+T*(96*B^4+476*B^3-836*B^2-1752*B)+
      D*(-12*L*B^3-120*L*B^2+118*L*B-140*L)=0) :
    -24*B*(B-4)*(B-1)*(B+2)*(B^3+15*B^2+21*B-18)=0 := by
  apply mul_left_cancel₀ n
  linear_combination -(3*B^6+94*B^5+486*B^4+78*B^3-268*B^2-216*B-240)*q +
    (B^5+7*B^4-62*B^3+66*B^2-144*B+216)*r+(B^4-14*B^3+10*B^2+24)*m

theorem minor_exception (a : ℚ) (p : 0 < a) (u : a < 2) (T D : E) (n : L ≠ 0)
    (q : L*(a:E)^2-9*L*(a:E)+8*L+T*(4*(a:E)^3-28*(a:E)^2+24*(a:E))+D*(2*L*(a:E)-4*L)=0)
    (r : 3*L*(a:E)^3-26*L*(a:E)^2+69*L*(a:E)-40*L+T*(12*(a:E)^4+112*(a:E)^3+212*(a:E)^2+168*(a:E))+
      D*(18*L*(a:E)^2+2*L*(a:E)+20*L)=0)
    (m : 48*L*(a:E)^3+347*L*(a:E)^2-699*L*(a:E)+280*L+T*(96*(a:E)^4+476*(a:E)^3-836*(a:E)^2-1752*(a:E))+
      D*(-12*L*(a:E)^3-120*L*(a:E)^2+118*L*(a:E)-140*L)=0) : a=1 ∧ D=0 := by
  have e := minor_det _ T _ D n q r m
  have v := only_one a p u (by exact_mod_cast e)
  refine ⟨v,?_⟩
  rw [v,Rat.cast_one] at q
  apply mul_left_cancel₀ n
  linear_combination -q/2

end

end QS.RankTransverse.V
