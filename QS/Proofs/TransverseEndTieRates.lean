module

public import QS.Proofs.TransverseEndTie
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At the exceptional 8/7 tie take the deviations of Dp and DT from their nominal powers. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

def Jet.tieA (z : Jet F) := z.D z.p+2*z.p^2/7
def Jet.tieB (z : Jet F) := z.D z.T-8*z.p*z.T/7
def Jet.tieC (z : Jet F) := 37056*z.r*z.p^2*z.T^4 + 3528*z.K*algebraMap ℝ F (z.c.higher 4 0)

namespace SpinTie
variable (w : SpinTie z s J X Y T)
include w
theorem p : s.Top z.p (-2/7) Y := by
  have a := (w.data.speedInf w.K).addLow w.tilt (by norm_num)
  rwa [sub_add_cancel] at a

theorem pair : PairTop z s z.X z.p z.T 2 (-4/7) (-2/7) (-2/7) (8/7) X Y Y T :=
  w.data.pair w.K w.tilt w.p w.spin

theorem firstA : s.Top z.tieA (-4/7) 0 := by
  have d := (w.data.diff w.data.p w.p).change (show -2/7+ -2/7= -4/7 by norm_num)
  have a := ((s.rat (2/7)).times (w.p.pow 2)).change (show ((2:ℕ):ℚ)*(-2/7)= -4/7 by norm_num)
  have g := d.add a
  push_cast at g
  rw [show z.D z.p + 2/7*z.p^2 = z.tieA by rw [Jet.tieA];ring] at g
  exact g.trans (by ring)

theorem firstB : s.Top z.tieB (6/7) 0 := by
  have d := (w.data.diff w.data.T w.spin).change (show 8/7+ -2/7=6/7 by norm_num)
  have a := ((s.rat (8/7)).times (w.p.mul w.spin)).change (show -2/7+8/7=6/7 by norm_num)
  have g := d.sub a
  push_cast at g
  rw [show z.D z.T - 8/7*(z.p*z.T) = z.tieB by rw [Jet.tieB];ring] at g
  exact g.trans (by ring)

end SpinTie

structure TieStep (z : Jet F) (s : Scale o z.K E) (J : F) (X Y T : E)
    (c : ℚ) (A B : E) : Prop extends SpinTie z s J X Y T where
  a : s.Top z.tieA (-4/7+c) A
  b : s.Top z.tieB (6/7+c) B

namespace TieStep
variable (f : TieStep z s J X Y T c A B)
include f
theorem ja (n : ℕ) : s.Top (z.D^[n] z.tieA) (-4/7+c+n*(-2/7))
    (nominal (-2/7) (-4/7+c) Y A n) := by
  apply f.data.jets _ f.a
  rw [Jet.tieA,div_eq_mul_inv]
  exact add_mem (f.data.closed _ f.data.p) (mul_mem
    (mul_mem (ofNat_mem _ _) (pow_mem f.data.p 2)) (inv_mem (ofNat_mem _ _)))

theorem jb (n : ℕ) : s.Top (z.D^[n] z.tieB) (6/7+c+n*(-2/7))
    (nominal (-2/7) (6/7+c) Y B n) := by
  apply f.data.jets _ f.b
  rw [Jet.tieB,div_eq_mul_inv]
  exact sub_mem (f.data.closed _ f.data.T) (mul_mem
    (mul_mem (mul_mem (ofNat_mem _ _) f.data.p) f.data.T) (inv_mem (ofNat_mem _ _)))

end TieStep

theorem SpinTie.next (w : SpinTie z s J X Y T) :
    (∃ A B, TieStep z s J X Y T (-2/7) A B) ∨
    ∃ c A B, -2/7 < c ∧ c < 0 ∧ (A ≠ 0 ∨ B ≠ 0) ∧ TieStep z s J X Y T c A B := by
  rcases w.firstA.strict_or (-4/7+ -2/7) with ⟨A,u⟩|⟨a,A,l,p,n,u⟩
  · rcases w.firstB.strict_or (6/7+ -2/7) with ⟨B,v⟩|⟨b,B,l,p,n,v⟩
    · exact Or.inl ⟨A,B,w,u,v⟩
    exact Or.inr ⟨b-6/7,0,B,by linarith,by linarith,Or.inr n,w,u.raise (by linarith),
      v.change (by ring)⟩
  rcases s.split z.tieB (6/7+(a+4/7)) with ⟨B,v⟩|⟨b,B,m,k,v⟩
  · exact Or.inr ⟨a+4/7,A,B,by linarith,by linarith,Or.inl n,w,u.change (by ring),v⟩
  have h := v.lt w.firstB k
  exact Or.inr ⟨b-6/7,0,B,by linarith,by linarith,Or.inr k,w,u.raise (by linarith),
    v.change (by ring)⟩

end

end QS.RankTransverse.V
