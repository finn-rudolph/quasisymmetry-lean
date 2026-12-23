module

public import QS.Proofs.TransverseEndActive
public import QS.Proofs.TransverseEndException
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The only remaining zero test is the case of zero leading speed at the repeated residue. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

theorem ZeroFace.vanishing (w : ZeroFace z s J I L X Y 0) (h : Correct z) : SmallZero z o := by
  have e : Y = X := by simpa using w.speed
  subst Y
  rcases w.branches with v|v
  · subst X
    exact w.smallZero h
  have f : X = -L := by rw [v];ring
  rw [f] at w
  exact w.flip.smallZero h

theorem ZeroFace.reduce (w : ZeroFace z s J I L X Y T) (h : Correct z) :
    SmallZero z o ∨ ZeroFace z s J I L L 0 1 := by
  by_cases t : T = 0
  · subst T
    exact Or.inl (w.vanishing h)
  by_cases u : T = 1
  · subst T
    have v : X = L := w.branches.elim id (by intro r;rw [r];ring)
    subst X
    have e : Y = 0 := by rw [w.speed];ring
    subst Y
    exact Or.inr w
  exact Or.inl (Or.inl (w.active h t u))

variable {θ : ℚ}

theorem SmallZero.result (v : SmallZero z o) (hk : 0 < o z.K) (t : θ ≤ o z.K) :
    OrdGe o z.G 0 ∧
    ((θ ≤ o z.K ∧ ∃ I, I^2 = -1 ∧ OrdGe o (z.K*z.X-I) (o z.K)) ∨
      (z.c.e = 0 ∧ ∃ q : ℚ, 0 < q ∧ OrdGe o z.G q)) := by
  rcases v with ⟨g,f⟩|⟨i,g⟩
  · exact ⟨g,Or.inl ⟨t,f⟩⟩
  exact ⟨g.mono (by linarith),Or.inr ⟨i,_,by linarith,g⟩⟩

end

end QS.RankTransverse.V
