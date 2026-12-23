module

public import QS.Data.TransverseEndExcess
public import QS.Proofs.TransverseEndRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! An excess spin at a bounded end must have pole exponent 8/7. Use a weaker tilt weight before subtracting three halves TQ from C. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

structure SpinTie (z : Jet F) (s : Scale o z.K E) (J : F) (X Y T : E) : Prop where
  data : EndJet z s J (-2/7) Y
  K : s.Top z.K 2 1
  tilt : s.Top z.X (-4/7) X
  spin : s.Top z.T (8/7) T
  speed : Y ≠ 0
  nz : T ≠ 0
  first : X*Y = -7*T/2
  second : 100*Y^2+1029*T^3 = 0

namespace DecayRange

variable (w : DecayRange z s J b X Y)
include w

private theorem high (h : Correct z) (l : -(1/2:ℚ) < b) (t : s.Top z.T c T) (n : T ≠ 0)
    (p : 1 < c) (u : c < 2*b+2) : X = 0 ∧ b = 2-2*c ∧ Y ≠ 0 := by
  have f := w.nonpos
  obtain ⟨m,r⟩ := w.base h l
  rcases r with e|e
  · subst X
    have d := w.pair t
    rw [zero_add] at d
    have q := (mul_eq_zero.mp (edge_LargeSpinZeroQ l f p u h.Q d)).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ n)) (pow_ne_zero _ m))
        (Rat.cast_ne_zero.mpr (by linarith)))
    have e : b+2*c-2=0 := by exact_mod_cast q
    exact ⟨rfl,by linarith,m⟩
  rw [mul_comm] at e
  subst X
  have q := edge_LargeSpinMatchQ l f p u h.Q (w.pair t)
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by norm_num) (pow_ne_zero _ n)) (pow_ne_zero _ m))
    (by exact_mod_cast (show b+4*c ≠ 0 by linarith)))
    (by exact_mod_cast (show b-c+1 ≠ 0 by linarith)) q).elim

omit w
private theorem smaller (w : DecayRange z s J (2-2*c) 0 Y) (p : 1 < c) (u : c < 6/5)
    (t : s.Top z.T c T) (m : Y ≠ 0) :
    ∃ W, s.Top z.X (3*c-4) W ∧ 2*T = (3*(c:E)-4)*Y*W := by
  rcases w.tilt.strict_or (3*c-4) with ⟨Z,v⟩|⟨a,Z,l,r,n,v⟩
  · have q := w.data.spinTop w.K v (by linarith) (by linarith)
    rw [if_neg (by linarith : 3*c-4 ≠ 2-2*c),sub_zero] at q
    have e := (q.change (show 3*c-4+(2-2*c)+2=c by ring)).unique t
    push_cast at e
    exact ⟨Z,v,by linear_combination -2*e⟩
  have q := w.data.spinTop w.K v r.le (by linarith)
  rw [if_neg r.ne,sub_zero] at q
  have f := q.le t (div_ne_zero (mul_ne_zero
    n (mul_ne_zero (Rat.cast_ne_zero.mpr (by linarith)) m)) two_ne_zero)
  exfalso
  linarith

private theorem critical (w : DecayRange z s J (2-2*c) 0 Y) (h : Correct z)
    (p : 1 < c) (u : c < 6/5) (t : s.Top z.T c T) (m : Y ≠ 0) (n : T ≠ 0) :
    ∃ Z, SpinTie z s J Z Y T := by
  obtain ⟨Z,v,e⟩ := w.smaller p u t m
  have a := w.data.plusInf w.K w.tilt
  rw [zero_add] at a
  have d := w.data.pair w.K v a t
  have r : z.C-3*z.T*z.Q/2=0 := by rw [h.C,h.Q];ring
  rcases lt_trichotomy c (8/7) with l|l|l
  · have f := edge_LargeSpinBeforeR p l r d
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) n) (pow_ne_zero _ m))
      (pow_ne_zero _ (by exact_mod_cast (show c-4 ≠ 0 by linarith))) f).elim
  · subst c
    have data : EndJet z s J (-2/7) Y := by
      rw [show (-2/7:ℚ) = 2-2*(8/7) by norm_num]
      exact w.data
    have y := v.change (show (3:ℚ)*(8/7)-4= -4/7 by norm_num)
    have b := a.change (show (2:ℚ)-2*(8/7)= -2/7 by norm_num)
    push_cast at e
    have i : Z*Y= -7*T/2 := by linear_combination 7*e/4
    have f := edge_LargeSpinTieR r (data.pair w.K y b t)
    have g := (mul_eq_zero.mp ((div_eq_zero_iff.mp f).resolve_right (by norm_num))).resolve_left
      (mul_ne_zero (by norm_num) n)
    exact ⟨Z,data,w.K,y,t,m,n,i,by linear_combination -g+364*T^2*i⟩
  have f := (mul_eq_zero.mp (edge_LargeSpinAfterR l u r d)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ n))
  have k : Y*Z ≠ 0 := by
    intro a
    rw [mul_assoc _ Y Z,a,mul_zero] at e
    exact mul_ne_zero two_ne_zero n e
  have i : (7*(c:E)-5)*(Y*Z)=0 := by linear_combination (f-5*e)/4
  exact (mul_ne_zero (by exact_mod_cast (show 7*c-5 ≠ 0 by linarith)) k i).elim

include w
theorem tie (h : Correct z) (l : -(1/2:ℚ) < b) : ∃ Z T, SpinTie z s J Z Y T := by
  have q := (w.data.matched h w.K (Or.inl ⟨rfl,l⟩) w.tilt).1
  rcases q.strict_or 1 with ⟨T,t⟩|⟨c,T,p,u,n,t⟩
  · exact (w.warm h l t).elim
  obtain ⟨rfl,rfl,m⟩ := w.high h l t n p u
  obtain ⟨Z,f⟩ := w.critical h p (by linarith) t m n
  exact ⟨Z,T,f⟩

end DecayRange

end

end QS.RankTransverse.V
