module

public import QS.Lib.ClockRationalProjectionProfiles
import Mathlib.Tactic.Ring

/-! Simultaneous change of variables with a common denominator.
The support test allows us to specify images only for the variables
still present. Clearing the denominator is a forward implication. -/

@[expose] public section

namespace QS.ClockCurve.Rational.Projection

open ActiveClock Packed Cert RowLift

noncomputable section

def raised (p : Packed) : ℕ → Packed
  | 0 => const 1
  | 1 => p
  | i+2 => times (raised p (i+1)) p

structure Change where
  allowed : List ℕ
  den : Packed
  img : ℕ → Packed
  deg : ℕ

namespace Change

def exp (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => exp m i + digit m i

def sub (T : Change) (m : ℕ) : ℕ → Packed
  | 0 => const 1
  | i+1 =>
    if Nat.beq (digit m i) 0 then T.sub m i
    else times (T.sub m i) (raised (T.img i) (digit m i))

def term (T : Change) (t : ℤ × ℕ) : Packed :=
  let p := times (sm t.1 (raised T.den (T.deg - exp t.2 21))) (T.sub t.2 21)
  ⟨p.terms, p.ok && suppOk T.allowed 21 t.2 && decide (exp t.2 21 ≤ T.deg)⟩

def apply (T : Change) (p : CPoly) := collect (p.map T.term)

def Models (T : Change) (x y : ℕ → ℂ) (b : ℂ) :=
  Gives x T.den b ∧ ∀ i ∈ T.allowed, Gives x (T.img i) (b*y i)

variable {T : Change} {x y : ℕ → ℂ} {b : ℂ}

theorem raises {p : Packed} (h : Gives x p b) (i : ℕ) :
    Gives x (raised p i) (b^i) := by
  induction i with
  | zero =>
    rw [raised,pow_zero]
    simpa only [Int.cast_one] using num x 1
  | succ i ih =>
    cases i with
    | zero => rw [raised,pow_one]; exact h
    | succ i => rw [raised,pow_succ]; exact ih.mul h

theorem Models.sub_val (h : T.Models x y b) {m : ℕ}
    (hm : suppOk T.allowed 21 m = true) (i : ℕ) :
    Gives x (T.sub m i) (b ^ exp m i * ∏ j ∈ Finset.range i, y j ^ digit m j) := by
  induction i with
  | zero =>
    rw [exp,sub,pow_zero,Finset.prod_range_zero,mul_one]
    simpa only [Int.cast_one] using num x 1
  | succ i ih =>
    rw [sub,exp,Finset.prod_range_succ]
    split
    next h0 =>
      rw [Nat.eq_of_beq_eq_true h0,pow_zero,mul_one,add_zero]
      exact ih
    next h0 =>
      have hi := h.2 i (suppOk_spec hm i (fun he => h0 (by rw [he]; rfl)))
      rw [pow_add,mul_mul_mul_comm,← mul_pow]
      exact ih.mul (raises hi _)

theorem Models.term_val (h : T.Models x y b) (t : ℤ × ℕ) :
    Gives x (T.term t) (b^T.deg * ((t.1 : ℂ) * mono y t.2)) := by
  intro ho
  obtain ⟨⟨hp,hs⟩,hd⟩ := (show (_ ∧ _) ∧ _ by
    simpa only [term,Bool.and_eq_true] using ho)
  have he := (((num x t.1).mul (raises h.1 (T.deg-exp t.2 21))).mul
    (h.sub_val hs 21)) hp
  have hn : t.2 < 256^21 := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp hs).1
  rw [← mono_eq_prod_lt y hn] at he
  have H := congrArg (fun z : ℂ => z * ((t.1:ℂ)*mono y t.2))
    (pow_add b (T.deg-exp t.2 21) (exp t.2 21))
  rw [Nat.sub_add_cancel (of_decide_eq_true hd)] at H
  have rearrange (u w z t : ℂ) : t*u*(w*z) = u*w*(t*z) := by ring
  unfold val term sm
  dsimp only
  unfold val at he
  rw [he]
  exact ((rearrange _ _ _ _).trans H.symm)

theorem Models.zero (h : T.Models x y b) {p : CPoly} (hp : eval y p = 0) :
    regular x (T.apply p) := by
  intro ho
  rw [apply,collect_val ho,List.map_map]
  calc
    _ = (p.map (fun t => b^T.deg * ((t.1 : ℂ)*mono y t.2))).sum := by
      congr 1
      refine List.map_congr_left fun t ht => h.term_val t ?_
      exact List.all_eq_true.mp ho _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
    _ = b^T.deg * eval y p := by
      clear hp ho
      induction p with
      | nil => simp
      | cons t l ih => rw [List.map_cons,List.sum_cons,eval_cons,ih,mul_add]
    _ = 0 := by rw [hp,mul_zero]

end Change

end
end QS.ClockCurve.Rational.Projection
