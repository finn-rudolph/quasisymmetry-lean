module

public import QS.Proofs.TransverseEndSetup
public import QS.Proofs.TransverseEndLarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Choose the larger of a prescribed function's pole exponent and the speed exponent. The weaker term can have zero amplitude. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

theorem EndJet.atBound (d : EndJet z s J b Y) (u : b ≤ a) :
    ∃ T, EndJet z s J a T := by
  rcases u.eq_or_lt with rfl|r
  · exact ⟨Y,d⟩
  exact ⟨0,d.weaken r⟩

theorem EndJet.dominant (d : EndJet z s J b Y) (n : Y ≠ 0)
    (x : F) (a : ℚ) :
    ((∃ X, s.Top x a X) ∧ b ≤ a) ∨
    ∃ e X U, a < e ∧ b ≤ e ∧ (X ≠ 0 ∨ U ≠ 0) ∧
      s.Top x e X ∧ EndJet z s J e U ∧ (e = b ∨ X ≠ 0) := by
  rcases s.split x a with ⟨W,t⟩|⟨c,W,p,m,t⟩
  · rcases le_or_gt b a with l|l
    · exact Or.inl ⟨⟨W,t⟩,l⟩
    exact Or.inr ⟨b,0,Y,l,le_rfl,Or.inr n,t.raise l,d,Or.inl rfl⟩
  right
  rcases le_or_gt b c with l|l
  · obtain ⟨T,v⟩ := d.atBound l
    exact ⟨c,W,T,p,l,Or.inl m,t,v,Or.inr m⟩
  exact ⟨b,0,Y,p.trans l,le_rfl,Or.inr n,t.raise l,d,Or.inl rfl⟩

end

end QS.RankTransverse.V
