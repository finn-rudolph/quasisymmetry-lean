module

public import QS.Lib.ClockColumnMotion
import Mathlib.Tactic.Ring

/-! At the last log derivative the jet equations are triangular.
When spin is zero only the speed needs a log bound, so the two-row
comparison is treated separately. -/

@[expose] public section

namespace QS.ClockExclusion.Column

open Corner

noncomputable section

variable {M : Type} [Field M] {z : Base M} {d : Axis} {L w : M}
  {δ : ℕ → ℕ → M} {a b c : Col M}

/-- The actual two unknowns in these units are u = y 5 and v = y 12. -/
structure Top (z : Base M) (d : Axis) (y : ℕ → M) (w : M) : Prop where
  eq : Equation z d y w
  tilt : y 4 = z.x d * w
  du : y 6 = d.speed z.R * y 5
  ddu : y 7 = d.speed z.R * y 6
  v : y 13 = (d.speed z.R-z.R)*y 12 + z.T*(y 5-y 4)
  a : y 14 = (d.speed z.R-z.R)*y 13 + (-z.R*z.T)*(y 5-y 4)
  b : y 15 = (d.speed z.R-z.R)*y 14 + (z.R^2*z.T)*(y 5-y 4)

theorem Logs.top (h : Logs z d L δ) (k : ℕ)
    (ht : ∀ j > k, δ j 5 = 0 ∧ δ j 12 = 0) : Top z d (δ k) (L*pulse M k) := by
  have hx (j : ℕ) (hj : k < j) : δ j 4 = 0 := by
    rw [h.tilt,pulse,ite_eq_right (by omega),mul_zero,mul_zero]
  have hv (j : ℕ) (hj : k < j) : δ j 13 = 0 := by
    rw [h.v,(ht j hj).2,(ht (j+1) (by omega)).2,(ht j hj).1,hx j hj];ring
  have ha : δ (k+1) 14 = 0 := by
    rw [h.a,hv (k+1) (by omega),hv (k+1+1) (by omega),(ht (k+1) (by omega)).1,hx (k+1) (by omega)];ring
  have hu : δ (k+1) 6 = 0 := by
    rw [h.du,(ht (k+1) (by omega)).1,(ht (k+1+1) (by omega)).1];ring
  refine ⟨h.eq k,h.tilt k,?_,?_,?_,?_,?_⟩
  · rw [h.du,(ht _ (Nat.lt_succ_self k)).1,add_zero]
  · rw [h.ddu,hu,add_zero]
  · rw [h.v,(ht _ (Nat.lt_succ_self k)).2,add_zero]
  · rw [h.a,hv (k+1) (by omega),add_zero]
  rw [h.b,ha,add_zero]

private theorem divide {u v : M} (hl : L ≠ 0) (h : Col.Null a b c u v (L*w)) :
    Col.Null a b c (u/L) (v/L) w := by
  have row {r : Col M → M} (he : Col.equation a b c r u v (L*w)) :
      Col.equation a b c r (u/L) (v/L) w := by
    unfold Col.equation at *
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_add' _ _ _ hl]
    apply div_eq_zero_iff.mpr
    left
    convert he using 1
    ring
  exact ⟨row h.q,row h.c,row h.m,row h.n⟩

theorem Logs.respond (h : Logs z d L δ) (hl : L ≠ 0)
    (hn : ∀ y w, Top z d y w → Col.Null a b c (y 5) (y 12) w) :
    Col.Response a b c := by
  refine ⟨fun k => δ k 5/L,fun k => δ k 12/L,?_,?_⟩
  · obtain ⟨l,ht⟩ := h.finite
    exact ⟨l,fun k hk => by simp [(ht k hk).1,(ht k hk).2]⟩
  intro k ht
  simp only [div_eq_zero_iff,hl,or_false] at ht
  exact divide hl (hn _ _ (h.top k ht))

theorem Logs.speed_only (h : Logs z d L δ) (hl : L ≠ 0)
    (hn : ∀ y w, Equation z d y w → y 4 = z.x d * w → y 6 = d.speed z.R * y 5 →
      Col.Null a b c (y 5) 0 w) : Col.Response a b c := by
  refine ⟨fun k => δ k 5/L,fun _ => 0,?_,?_⟩
  · obtain ⟨l,ht⟩ := h.finite
    exact ⟨l,fun k hk => by simp [(ht k hk).1]⟩
  intro k ht
  have hu := (div_eq_zero_iff.mp (ht (k+1) (by omega)).1).resolve_right hl
  have hh := divide hl (hn _ _ (h.eq k) (h.tilt k) (by rw [h.du,hu,add_zero]))
  rw [zero_div] at hh
  exact hh

end
end QS.ClockExclusion.Column
