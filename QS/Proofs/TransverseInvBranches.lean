module

public import QS.Proofs.TransverseInvSigned
import Mathlib.Tactic.Linarith

/-! The only two ways that the finite nonzero K test could still fail after comparing orders in Q. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F : Type*} [Field F] [Algebra ℝ F] [CharZero F]
variable {z : Jet F} {o : F → ℚ} {J u : F} {θ σ : ℚ}

theorem PlaceData.unit_cases (p : PlaceData z o J u θ σ) (hq : z.Q = 0) (hk : o z.K = 0) :
    (OrdGe o z.X 0 ∧ OrdGe o z.p 0 ∧ OrdGe o z.T 0) ∨
    (OrdGe o z.X 0 ∧ 0 < θ+o z.p ∧ ∃ I, Signed z o J I) ∨
    (0 < θ ∧ z.X ≠ 0 ∧ o z.X = -θ) := by
  have bounded : OrdGe o z.X 0 →
      OrdGe o z.p 0 ∧ OrdGe o z.T 0 ∨ (0 < θ+o z.p ∧ ∃ I, Signed z o J I) := by
    intro x
    rcases le_or_gt θ 0 with ht|ht
    · exact Or.inl (p.bounded_speed hk x ht)
    have g := p.weak_spin hq hk ht (neg_neg_of_pos ht) x
    by_cases h : OrdGe o z.p 0
    · exact Or.inl ⟨h,p.over.components (g.mono (by norm_num)) h le_rfl⟩
    have n : z.p ≠ 0 := fun e => h (Or.inl e)
    have hp : o z.p < 0 := lt_of_not_ge (fun e => h (Or.inr e))
    have b := p.speed_unit hk
    have s := p.sigma_pos
    have a : OrdGe o z.p (min (-θ+σ) 0) := by
      simpa only [sub_add_cancel] using p.over.ge_add
        (b.mono (min_le_left _ 0)) (x.mono (min_le_right (-θ+σ) _))
    have d : -θ < o z.p :=
      (lt_min (by linarith) (by linarith)).trans_le (a.resolve_left n)
    exact Or.inr ⟨by linarith,p.signed g n hp⟩
  by_cases x : OrdGe o z.X 0
  · rcases bounded x with h|h
    · exact Or.inl ⟨x,h⟩
    · exact Or.inr (Or.inl ⟨x,h⟩)
  have n : z.X ≠ 0 := fun e => x (Or.inl e)
  have hx : o z.X < 0 := lt_of_not_ge (fun e => x (Or.inr e))
  rcases lt_trichotomy (o z.X) (-θ) with l|e|r
  · exact (p.strong_absurd hq hk n hx l).elim
  · exact Or.inr (Or.inr ⟨by linarith,n,e⟩)
  · exact (x (p.weak_tilt hq hk (by linarith) r (Or.inr le_rfl)).1).elim

end

end QS.RankTransverse.V
