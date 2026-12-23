module

public import QS.Proofs.TransverseEndRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Normalize both ends by half the absolute order of K. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}

universe u
variable {F' : Type u} [Field F'] [Algebra ℝ F'] [CharZero F']
    {o' : F' → ℚ} {z : Jet F'} {J v : F'} {θ σ : ℚ}

theorem PlaceData.infinityScale (p : PlaceData z o' J v θ σ) (hk : o' z.K < 0) :
    ∃ (E : Type u) (_ : Field E) (_ : CharZero E) (s : Scale o' z.K E) (Y : E),
      s.m = -o' z.K/2 ∧ s.Top z.K 2 1 ∧ Y ≠ 0 ∧ EndJet z s J (θ/s.m) Y := by
  have n := left_ne_zero_of_mul_eq_one p.flow.unit
  obtain ⟨E,f,c,⟨a⟩⟩ := p.over.angular n hk.ne
  let s : Scale o' z.K E := ⟨a,-o' z.K/2,by linarith⟩
  obtain ⟨Y,m,d⟩ := p.endJet s
  exact ⟨E,f,c,s,Y,rfl,s.normalized n (by dsimp [s];ring),m,d⟩

theorem PlaceData.zeroScale (p : PlaceData z o' J v θ σ) (hk : 0 < o' z.K) :
    ∃ (E : Type u) (_ : Field E) (_ : CharZero E) (s : Scale o' z.K E) (Y : E),
      s.m = o' z.K/2 ∧ s.Top z.K (-2) 1 ∧ Y ≠ 0 ∧ EndJet z s J (θ/s.m) Y := by
  have n := left_ne_zero_of_mul_eq_one p.flow.unit
  obtain ⟨E,f,c,⟨a⟩⟩ := p.over.angular n hk.ne'
  let s : Scale o' z.K E := ⟨a,o' z.K/2,by linarith⟩
  obtain ⟨Y,m,d⟩ := p.endJet s
  exact ⟨E,f,c,s,Y,rfl,s.normalized n (by dsimp [s];ring),m,d⟩

theorem Scale.coeffAtZero (s : Scale o K E) (g : OrdGe o x 0) :
    ∃ A, s.Top x 0 A := s.bound (by simpa)

theorem Scale.pole (s : Scale o K E) (g : ¬ OrdGe o x 0) :
    ∃ a A, 0 < a ∧ A ≠ 0 ∧ s.Top x a A := by
  rcases s.split x 0 with ⟨_,h⟩|h
  · exact (g h.zero_ge).elim
  exact h

theorem Scale.Top.lin (s : Scale o K E) (h : s.Top K 2 1) (t : s.Top x 1 A)
    (e : K*y = 1) (u : ℝ) (v : A^2 = s.real u) :
    Higher o (y*x^2-algebraMap ℝ F u) 0 := by
  have m := ((h.recip e).mul (t.pow 2)).change
    (show -(2:ℚ)+((2:ℕ):ℚ)*1 = 0 by norm_num)
  have r := (m.sub (s.const u)).better (by rw [one_mul,v,sub_self])
  simpa using r

theorem Scale.Top.lower (s : Scale o K E) (h : s.Top x a A) (l : a ≤ b) :
    ∃ B, s.Top x b B := by
  rcases l.eq_or_lt with e|e
  · exact ⟨_,h.change e⟩
  exact ⟨_,h.raise e⟩

end

end QS.RankTransverse.V
