module

public import QS.Proofs.TransverseEndPure
public import QS.Proofs.TransverseEndTransport
public import QS.Data.TransverseEndSolutions
public import QS.Data.TransverseEndSecond
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Obtain one common lift, using the independent second-order M and N equations at just one pole. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}

variable {z : Jet F} {s : Scale o z.K E} {J : F}
variable {Y : E} {d : Trial}

def Trial.OrderTwo (d : Trial) (z : Jet F) : Prop :=
  (d.y = -1/9 ∧ (z.c.I+d.t)*(379*z.c.I+131*d.t) = 0) ∨
  (d.y = 5/583 ∧ (z.c.I+d.t)*(973973*z.c.I+9943617*d.t) = 0)

/- Only precision strictly between orders two and three is needed here.
The two degree-two equations remove the fourth-profile coefficient. -/
set_option maxHeartbeats 3000000 in -- second-order M,N after eliminating the first C coefficient
theorem TestJet.orderTwo (f : TestJet z s J Y d (5/2) 0 0 0) (h : Correct z)
    (l : d.Laws z) (u : d.Fixed z)
    (h22 : (d.y = -1/9 ∧ z.c.higher 2 2 = 3*(79/162)) ∨
      (d.y = 5/583 ∧ z.c.higher 2 2 = 3*(2414751/679778))) :
    d.OrderTwo z := by
  have m := f.coeffM h (by norm_num) (by norm_num)
  have n := f.coeffN h (by norm_num) (by norm_num)
  have c := congrArg Series4.b l.C
  simp only [TestJet.shapeC,Series4.pure] at c
  have e := l.e
  rcases u with ⟨y,p,_⟩|⟨y,p,_⟩
  · have b : d.B = -9 := by have i := l.inv;rw [y] at i;linarith
    have r : z.c.higher 2 2 = 3*(79/162) := h22.elim And.right (by intro q; linarith [q.1])
    refine Or.inl ⟨y,?_⟩
    rw [e,y,b] at c
    rw [e,y,b,p,r] at m n
    linear_combination 5*(n-54*m+(36*z.c.I+16*d.t)*c)/96
  have b : d.B = 583/5 := by have i := l.inv;rw [y] at i;linarith
  have r : z.c.higher 2 2 = 3*(2414751/679778) := h22.elim (by intro q; linarith [q.1]) And.right
  refine Or.inr ⟨y,?_⟩
  rw [e,y,b] at c
  rw [e,y,b,p,r] at m n
  linear_combination -3515*(n+3498*m/5+(36*z.c.I+16*d.t)*c)/288

variable [CharZero LField] {w : Jet LField} {r : ℝ}

theorem Path.commonTrial (h : Path w) (m : Moving w) (a : AllLinear w r) :
    ∃ d : Trial, d.y = r ∧ d.Laws w ∧ d.Fixed w ∧ d.OrderTwo w := by
  obtain ⟨o,ho,i⟩ := moving_pole h.der h.changeK
  have hk : o w.K < 0 := by linarith
  have q := a o ho hk
  obtain ⟨v,p⟩ := h.oriented ho hk q
  obtain ⟨E,f,c,s,J,Y,g⟩ := h.purePoint m ho hk q p
  have u := g.crossProfile h.toCorrect le_rfl
  have k : ∃ d : Trial, d.y = r ∧ d.Laws w ∧ d.Fixed w := by
    have e := q.1
    rcases q.2.1 with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact trialOne w e u
    exact trialTwo w e u
  obtain ⟨d,rfl,l,b⟩ := k
  have h' := g.close h.toCorrect l
  exact ⟨d,rfl,l,b,(g.weaker l h').orderTwo h.toCorrect l b q.2.1⟩

theorem Path.lifted (h : Path w) (m : Moving w) (a : AllLinear w r) :
    ∃ t : Lift,
      ((r = -1/9 ∧ r*t.a = -w.c.j/3 ∧ (w.c.I+t.t)*(379*w.c.I+131*t.t) = 0) ∨
       (r = 5/583 ∧ r*t.a = 1821*w.c.j/(3*3203) ∧
        (w.c.I+t.t)*(973973*w.c.I+9943617*t.t) = 0)) ∧
      ∀ (o : LField → ℚ), Over o → o w.K < 0 → ∀ v, Oriented w o r v →
        Three o v (t.spin w) t.a t.b t.c ∧ Three o v (lag w) t.d t.e t.f := by
  obtain ⟨d,rfl,l,b,c⟩ := h.commonTrial m a
  refine ⟨d.lift,?_,?_⟩
  · have m : d.y*d.lift.a=d.u := by
      change d.y*(d.B*d.u) = d.u
      rw [← mul_assoc,mul_comm d.y,l.inv,one_mul]
    rw [m]
    rcases b with ⟨i,_,k⟩|⟨i,_,k⟩ <;> rcases c with ⟨j,q⟩|⟨j,q⟩
    · exact Or.inl ⟨i,k,q⟩
    · linarith
    · linarith
    exact Or.inr ⟨i,k,q⟩
  intro o ho hk v e
  obtain ⟨E,f,c,s,J,Y,g⟩ := h.purePoint m ho hk (a o ho hk) e
  exact Trial.transport e ho l (g.close h.toCorrect l)

end

end QS.RankTransverse.V
