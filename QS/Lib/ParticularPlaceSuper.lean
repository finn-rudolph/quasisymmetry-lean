module

public import QS.Lib.ParticularPlaceHighEnd
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! In the range 1 < a < 2, M has one additional leading part,
a constant multiple of k²x³, which must vanish identically. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula Cert Rows

theorem super_q : good jumpW superW 4 2 (signPoly rowQ) = true := by decide +kernel

theorem super_q_face : top jumpW superW 4 2 (signPoly rowQ) =
    top highR highD 6 2 (signPoly rowQ) := by decide +kernel
theorem super_c_face : top jumpW superW 5 3 (signPoly rowC) =
    top highR highD 8 3 (signPoly rowC) := by decide +kernel

noncomputable def chief := top jumpW superW 5 3 (signPoly rowM)
noncomputable def afterChief := (signPoly rowM).filter fun e => !decide (deg jumpW e.2 = 5 ∧ deg superW e.2 = 3)

theorem super_m : ends jumpW superW 5 3 1 (signPoly rowM) = true := by decide +kernel
theorem super_m_rest : ends jumpW superW 4 4 1 afterChief = true := by decide +kernel
theorem super_m_face : top jumpW superW 4 4 afterChief =
    top highR highD 8 4 (signPoly rowM) := by decide +kernel

def chiefParam :=
  let r := add (mul (c 8) (x 25)) (add (mul (c (-1)) (x 37)) (mul (c (-10)) (x 27)))
  add (mul r (x 26)) (add (mul (c (-4)) (x 29)) (mul (c 4) (x 31)))

def chiefTerm :=
  mul (mul (c 9) (power (x 0) 2)) (mul (mul (x 3) (power (x 4) 3)) chiefParam)

theorem chief_check : check x 39 chief chiefTerm = true := by decide +kernel

theorem split_sum {E : Type*} [Field E] (z : ℕ → E) (f : ℤ × ℕ → Bool) (P : CPoly) :
    eval z (P.filter f) + eval z (P.filter (fun e => !f e)) = eval z P := by
  induction P with
  | nil => simp
  | cons e P ih =>
    by_cases h : f e
    · simp only [List.filter_cons, h, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        eval_cons, add_assoc, ih]
    have hf : f e = false := Bool.eq_false_iff.mpr h
    simp only [List.filter_cons, hf, ↓reduceIte, Bool.not_false, Bool.false_eq_true, eval_cons]
    rw [add_left_comm, ih]

theorem chief_zero {E : Type*} [Field E] (z : ℕ → E) (h : chiefParam.val z = 0)
    (hm : eval z (signPoly rowM) = 0) : eval z afterChief = 0 := by
  have he : eval z chief + eval z afterChief = eval z (signPoly rowM) :=
    split_sum z (fun e => decide (deg jumpW e.2 = 5 ∧ deg superW e.2 = 3)) _
  have hc : eval z chief = 0 := by
    have hz := chief_check
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hz
    have he := val_substitute z x hz.1.1.1
    rw [← eval_poly _ hz.1.1.2, hz.2, eval_poly _ hz.1.2] at he
    simpa [val, chiefTerm, h] using he.symm
  rwa [hm, hc, zero_add] at he

end QS.PressurePlace.Face
