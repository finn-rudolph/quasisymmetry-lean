module

public import QS.Proofs.TransverseEndRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Choose the vanishing signed component, using the same square root of minus one in the residue field and the curve. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}

variable {z : Jet F} {s : Scale o z.K E} {J I : F} {L P T : E}

structure SignAt (z : Jet F) (s : Scale o z.K E) (J I : F) (L : E) : Prop where
  sq : I^2 = -1
  mem : I ∈ z.curve J
  top : s.Top I 0 L
  image : L^2 = -1

theorem SignAt.ne (l : SignAt z s J I L) : L ≠ 0 := by
  intro e
  have h := l.image
  rw [e] at h
  norm_num at h

theorem SignAt.minus (l : SignAt z s J I L) :
    SignAt z s J (-I) (-L) :=
  ⟨by rw [neg_sq,l.sq],neg_mem l.mem,l.top.neg,by rw [neg_sq,l.image]⟩

theorem signAt (s : Scale o z.K E) (j : J^2 = -1) : ∃ L, SignAt z s J J L := by
  obtain ⟨L,h⟩ := s.bound (a := 0) (x := J) (by rw [mul_zero]; exact OrdGe.of_eq (s.over.imaginary_order j))
  have q := (h.pow 2).change (show ((2:ℕ):ℚ)*0 = 0 by ring)
  exact ⟨L,j,IntermediateField.subset_adjoin ℝ _ (by simp),h,q.eq_of_eq s.one.neg j⟩

theorem chooseSign (j : J^2 = -1) (x : s.Top z.p b P) (y : s.Top z.T b T)
    (e : P^2+T^2 = 0) :
    ∃ I L, SignAt z s J I L ∧ s.Top (z.minus I) b 0 := by
  obtain ⟨L,h⟩ := signAt s j
  have q : (P-L*T)*(P+L*T) = 0 := by linear_combination e - T^2*h.image
  rcases mul_eq_zero.mp q with d|d
  · exact ⟨J,L,h,(x.sub (h.top.times y)).trans d⟩
  exact ⟨-J,-L,h.minus,(x.sub (h.minus.top.times y)).trans (by simpa using d)⟩

theorem Scale.Top.strict_or (m : s.Top x b 0) (a : ℚ) :
    (∃ X, s.Top x a X) ∨ ∃ c X, a < c ∧ c < b ∧ X ≠ 0 ∧ s.Top x c X := by
  rcases s.split x a with h|⟨c,X,l,n,r⟩
  · exact Or.inl h
  exact Or.inr ⟨c,X,l,r.lt m n,n,r⟩

theorem SignAt.drift (l : SignAt z s J I L) {Y : E} {k : ℚ} (d : EndJet z s J b Y)
    (hk : s.Top z.K k 1) (hx : s.Top (z.X-I*z.r) a A) (w : a < b) :
    s.Top (z.minus I) (a+b+k) ((a:E)*Y*A*(-L)/2) := by
  have m := d.diff (sub_mem d.X (mul_mem l.mem (by
    rw [show z.r = z.K⁻¹ from mul_left_cancel₀ (left_ne_zero_of_mul_eq_one d.flow.unit)
      (d.flow.unit.trans (mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one d.flow.unit)).symm)]
    exact inv_mem (IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states]))))) hx
  have m' := m.sub ((hx.pow 2).raise (by push_cast; linarith : ((2:ℕ):ℚ)*a < a+b))
  have e : z.minus I = (z.D (z.X-I*z.r)-(z.X-I*z.r)^2)*z.K*(-I)/2 := by
    rw [Jet.minus,d.flow.shifted l.sq,add_sub_cancel_left]
    linear_combination (I^2*(z.p-I*z.T))*d.flow.unit + (z.p-I*z.T)*l.sq
  rw [e]
  exact (((m'.mul hk).trailing l.top.neg).divNum 2).trans (by ring)

end

end QS.RankTransverse.V
