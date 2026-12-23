module

public import QS.Proofs.TransverseEndZero
public import QS.Data.TransverseEndMinor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Both components are small. The first two rows alone determine the possible exponents of their product. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

private theorem two_values (a c : ℚ) (f :
    (a:E)^2+2*(a:E)*(c:E)+2*(a:E)+(c:E)^2+(c:E)-2 = 0)
    (g : 3*(a:E)^3+3*(a:E)^2*(c:E)+11*(a:E)^2-3*(a:E)*(c:E)^2-23*(a:E)*(c:E)-
      56*(a:E)-3*(c:E)^3-40*(c:E)^2-193*(c:E)-250 = 0) :
    a+c=0 ∨ a+c= -2 := by
  have h : -6*((a:E)+(c:E))*((a:E)+(c:E)+2)*
      (2*((a:E)+(c:E))^2+9*((a:E)+(c:E))+16) = 0 := by
    linear_combination g - (57*(a:E)+63*(c:E)+12*((a:E)+(c:E))^2+125)*f
  have e : -6*(a+c)*(a+c+2)*(2*(a+c)^2+9*(a+c)+16) = 0 := by exact_mod_cast h
  have n : 2*(a+c)^2+9*(a+c)+16 ≠ 0 := by nlinarith [sq_nonneg (4*(a+c)+9)]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right n) with v|v
  · exact Or.inl ((mul_eq_zero.mp v).resolve_left (by norm_num))
  exact Or.inr (by linarith)

private theorem opposite_values (a c : ℚ) (v : 0 < a)
    (f : (a:E)^2+2*(a:E)*(c:E)+(a:E)+(c:E)^2+2*(c:E)-2 = 0)
    (g : 3*(a:E)^3+3*(a:E)^2*(c:E)+40*(a:E)^2-3*(a:E)*(c:E)^2+23*(a:E)*(c:E)+
      193*(a:E)-3*(c:E)^3-11*(c:E)^2+56*(c:E)+250 = 0) : False := by
  have h := two_values (E := E) c a (by linear_combination f) (by linear_combination -g)
  have e : a^2+2*a*c+a+c^2+2*c-2=0 := by exact_mod_cast f
  rcases h with l|l
  · rw [show c= -a by linarith] at e
    nlinarith
  rw [show c= -2-a by linarith] at e
  nlinarith


structure Minor (z : Jet F) (s : Scale o z.K E) (J I : F) (L : E)
    (a : ℚ) (R : E) : Prop extends ZeroFace z s J I L L L 0 where
  pos : 0 < a
  lt : a < 2
  nz : R ≠ 0
  big : s.Top (z.plus I) a R

theorem minus_from_plus : z.minus (-I) = z.plus I := by
  simp [Jet.plus,Jet.minus,sub_eq_add_neg]

theorem plus_from_minus : z.plus (-I) = z.minus I := by
  simp [Jet.plus,Jet.minus,sub_eq_add_neg]

theorem top_p {R : E} (v : s.Top (z.plus I) a R) (q : s.Top (z.minus I) a T) :
    s.Top z.p a ((R+T)/2) := by
  have w := (v.add q).divNum 2
  rw [show (z.plus I+z.minus I)/2=z.p by unfold Jet.plus Jet.minus;ring] at w
  simpa using w

theorem ZeroFace.paired (w : ZeroFace z s J I L L L 0) {R : E}
    (v : s.Top (z.plus I) a R) (q : s.Top (z.minus I) c T) (l : c < a) :
    PairTop z s z.X z.p (z.minus I) (-2) 2 2 a c L L (R/2) T := by
  have p := (top_p v (q.raise l)).trans (show (R+0)/2=R/2 by ring)
  exact w.data.signed_pair w.K w.mem w.tilt p q

theorem Minor.good (w : Minor z s J I L a A) (h : Correct z)
    (t : s.Top (z.minus I) a T) : RegularZero z o := by
  have pa := w.pos
  have la := w.lt
  have p := top_p w.big t
  have d := w.data.signed_pair w.K w.mem w.tilt p t
  have e := edge_MinorTieSC pa la h.C d w.data.flow w.top w.sq w.image
  have nz : 2*((A+T)/2)-T ≠ 0 := by rw [show 2*((A+T)/2)-T=A by ring]; exact w.nz
  have zt : T = 0 := by
    by_contra n
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) n) nz)
      (by exact_mod_cast (show 52*a^2+249*a+250 ≠ 0 by positivity))) e
  rcases (t.trans zt).strict_or (-a) with ⟨Z,q⟩|⟨c,Z,l,u,n,v⟩
  · have g := (w.big.mul q).change (show a+ -a=0 by ring)
    rw [z.split_G w.sq] at g
    exact w.regular g.zero_ge (w.bounded_shift rfl w.toSignAt.ne (q.raise (by linarith)))
  have b := w.paired w.big v u
  have g := (mul_eq_zero.mp (edge_MinorBelowSQ pa la l u h.Q b w.data.flow w.top w.sq w.image)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero w.nz two_ne_zero)) n)
  have r := (mul_eq_zero.mp (edge_MinorBelowSC pa la l u h.C b w.data.flow w.top w.sq w.image)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero w.nz two_ne_zero)) n)
  exfalso
  rcases two_values a c g r with j|j <;> linarith

structure Opposite (z : Jet F) (s : Scale o z.K E) (J I : F) (L : E)
    (a : ℚ) (R : E) : Prop extends ZeroFace z s J I L (-L) (-L) 0 where
  pos : 0 < a
  lt : a < 2
  nz : R ≠ 0
  big : s.Top (z.plus I) a R
  low : s.Top (z.minus I) a 0

namespace Opposite

variable (w : Opposite z s J I L a A)
include w

theorem paired (v : s.Top (z.minus I) c T) (l : c < a) :
    PairTop z s z.X z.p (z.minus I) (-2) 2 2 a c (-L) (-L) (A/2) T := by
  have p := (top_p w.big (v.raise l)).trans (show (A+0)/2=A/2 by ring)
  exact w.data.signed_pair w.K w.mem w.tilt p v

theorem first (h : Correct z) : ∃ Z, s.Top (z.minus I) (-2) Z := by
  rcases w.low.strict_or (-2) with f|⟨c,Z,l,u,n,v⟩
  · exact f
  have b := w.paired v u
  have g := (mul_eq_zero.mp (edge_MinorOppSQ w.pos w.lt l u h.Q b w.data.flow w.top w.sq w.image)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero w.nz two_ne_zero)) n)
  have r := (mul_eq_zero.mp (edge_MinorOppSC w.pos w.lt l u h.C b w.data.flow w.top w.sq w.image)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero w.nz two_ne_zero)) n)
  exact (opposite_values a c w.pos g r).elim

theorem real (h : Correct z) :
    z.c.I = 0 ∧ z.c.j = 0 ∧ s.Top (z.minus I) (-2) 0 := by
  obtain ⟨T,v⟩ := w.first h
  have b := w.paired v (by linarith [w.pos])
  have g := (mul_eq_zero.mp (edge_MinorRealSQ w.pos w.lt h.Q b w.data.flow w.top w.sq w.image)).resolve_left
    (mul_ne_zero (by norm_num) (div_ne_zero w.nz two_ne_zero))
  have r := (mul_eq_zero.mp (edge_MinorRealSC w.pos w.lt h.C b w.data.flow w.top w.sq w.image)).resolve_left
    (mul_ne_zero (by norm_num) (div_ne_zero w.nz two_ne_zero))
  have e : -6*((a:E)+2)*((a:E)^2-10*(a:E)-12)*T=0 := by
    linear_combination r-(9*(a:E)+13)*g
  have nt := (mul_eq_zero.mp e).resolve_left (mul_ne_zero
    (mul_ne_zero (by norm_num) (by exact_mod_cast (show a+2 ≠ 0 by linarith [w.pos])))
    (by exact_mod_cast (show a^2-10*a-12 ≠ 0 by nlinarith [w.pos,w.lt])))
  rw [nt] at g
  have k : s.real z.c.j + L*s.real (z.c.I^2) = 0 := by
    rw [map_pow]
    linear_combination g
  obtain ⟨j,i⟩ := s.real_sign w.image k
  exact ⟨by nlinarith,j,v.trans nt⟩

theorem second (h : Correct z) (x : s.Top (z.K*z.X^2+z.r) a X) :
    z.c.I = 0 ∧ z.c.j = 0 ∧ ∃ Z, s.Top (z.minus I) (-4) Z := by
  obtain ⟨i,j,t⟩ := w.real h
  refine ⟨i,j,?_⟩
  rcases t.strict_or (-4) with f|⟨c,Z,l,u,n,v⟩
  · exact f
  have b := w.paired v (by linarith [w.pos])
  have g := (mul_eq_zero.mp (edge_MinorNextSQ w.pos w.lt l u i j h.Q b w.data.flow w.top w.sq x w.image)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero w.nz two_ne_zero)) n)
  have r := (mul_eq_zero.mp (edge_MinorNextSC w.pos w.lt l u i j h.C b w.data.flow w.top w.sq x w.image)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero w.nz two_ne_zero)) n)
  exact (opposite_values a c w.pos g r).elim

end Opposite

end

end QS.RankTransverse.V
