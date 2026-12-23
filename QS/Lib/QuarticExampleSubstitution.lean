module

public import QS.Lib.CertUnit
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Specialization of the six P5 rows at one algebraic number.
Use the Cert polynomials with one common denominator per expression.
Substitution leaves the two geometric arguments free. Cancel lowest powers
by the defining polynomial, whose constant term is nonzero. -/

@[expose] public section

namespace QS.QuarticExample

open Cert

noncomputable section

/-- A scaled polynomial. A failed operation returns the vacuous equation 0 = 0.
The final check requires a nonzero scale. -/
structure Scaled where
  den : ℕ
  num : CPoly

namespace Scaled

def Represents (x : ℕ → ℝ) (p : Scaled) (a : ℝ) : Prop :=
  (p.den : ℝ) * a = eval x p.num

def bad : Scaled := ⟨0, []⟩

def add (p q : Scaled) : Scaled :=
  let d := p.den.lcm q.den
  ⟨d, addP (shiftP (d / p.den : ℕ) 0 p.num) (shiftP (d / q.den : ℕ) 0 q.num)⟩

def mul (p q : Scaled) : Scaled :=
  if q.num.all (fun t => noCarry (orAll p.num) t.2) then
    ⟨p.den * q.den, mulP p.num q.num⟩
  else bad

/-- Peel off one factor from the highest occupied byte.
A wrong guess or insufficient fuel fails the scale check. -/
def term (σ : ℕ → Scaled) (c : ℤ) (m : ℕ) : ℕ → Scaled
  | 0 => bad
  | fuel + 1 =>
    if m = 0 then ⟨1, [(c, 0)]⟩ else
    let j := m.log2 / 8
    let r := m - 256 ^ j
    if r + 256 ^ j = m ∧ digit r j < 255 then
      mul (σ j) (term σ c r fuel)
    else bad

def subst (σ : ℕ → Scaled) : CPoly → Scaled
  | [] => ⟨1, []⟩
  | t :: ts => add (term σ t.1 t.2 32) (subst σ ts)

variable {x v : ℕ → ℝ} {a b : ℝ} {p q : Scaled}

theorem bad_ok : Represents x bad a := by simp [Represents, bad]

private theorem scale (h : Represents x p a) {d : ℕ} (hd : p.den ∣ d) :
    eval x (shiftP (d / p.den : ℕ) 0 p.num) = (d : ℝ) * a := by
  rw [eval_shiftP _ _ _ _ (fun t _ i => by simpa [digit_zero_left] using digit_lt t.2 i),
    mono_zero, mul_one, ← h, ← mul_assoc, Int.cast_natCast, ← Nat.cast_mul, Nat.div_mul_cancel hd]

theorem add_ok (hp : Represents x p a) (hq : Represents x q b) :
    Represents x (add p q) (a + b) := by
  rw [Represents, add, eval_addP, scale hp (Nat.dvd_lcm_left _ _),
    scale hq (Nat.dvd_lcm_right _ _), mul_add]

/-- Check each term of the longer factor against the bitwise bound of the
other factor. The exponents fit a byte even when the two bitwise bounds do not. -/
private theorem multiply (p q : CPoly) (h : q.all (fun t => noCarry (orAll p) t.2) = true) :
    eval x (mulP p q) = eval x p * eval x q := by
  have aux (r : CPoly) (hr : ∀ s ∈ r, s ∈ p) :
      sumEval x (List.rec (motive := fun _ => List CPoly) []
        (fun t _ rest => shiftP t.1 t.2 q :: rest) r) = eval x r * eval x q := by
    induction r with
    | nil => simp
    | cons s r ih =>
      have hs := hr s List.mem_cons_self
      have hh (t) (ht : t ∈ q) (i : ℕ) : digit s.2 i + digit t.2 i < 256 :=
        lt_of_le_of_lt (Nat.add_le_add_right (digit_le_orAll hs i) _)
          (noCarry_spec (List.all_eq_true.mp h t ht) i)
      change sumEval x (shiftP s.1 s.2 q :: _) = _
      rw [sumEval_cons, ih (fun t ht => hr t (List.mem_cons_of_mem _ ht)), eval_shiftP _ _ _ _ hh,
        eval_cons, add_mul, mul_assoc]
  rw [mulP, eval_sumAll, aux p (fun _ h => h)]

theorem mul_ok (hp : Represents x p a) (hq : Represents x q b) :
    Represents x (mul p q) (a * b) := by
  unfold mul
  split
  · rename_i h
    change (↑(p.den * q.den) : ℝ) * (a * b) = eval x (mulP p.num q.num)
    rw [multiply _ _ h, ← hp, ← hq, Nat.cast_mul]
    ring
  · exact bad_ok

variable {σ : ℕ → Scaled}

theorem term_ok (h : ∀ i, Represents x (σ i) (v i)) (c : ℤ) (m n : ℕ) :
    Represents x (term σ c m n) (c * mono v m) := by
  induction n generalizing m with
  | zero => exact bad_ok
  | succ n ih =>
    rw [term]
    split
    · subst m; simp [Represents, mono_zero]
    · dsimp only
      split
      · rename_i he
        have hm := mono_add_unit v _ _ he.2
        rw [he.1] at hm
        rw [hm, ← mul_assoc, mul_comm _ (v _)]
        exact mul_ok (h _) (ih _)
      · exact bad_ok

theorem subst_ok (h : ∀ i, Represents x (σ i) (v i)) (r : CPoly) :
    Represents x (subst σ r) (eval v r) := by
  induction r with
  | nil => simp [subst, Represents]
  | cons s r ih =>
    rw [subst, eval_cons]
    exact add_ok (term_ok h _ _ _) ih

/-- If c + H vanishes, then the equation a M + P = 0 is equivalent to
c P - a M H = 0. No division in the coefficient ring is needed. -/
def reduce (c : ℤ) (H : CPoly) : ℕ → CPoly → Bool
  | 0, p => isNil p
  | _+1, [] => true
  | k+1, (a, m) :: p =>
    noCarry m (orAll H) &&
      reduce c H k (addP (shiftP c 0 p) (shiftP (-a) m H))

theorem reduce_ok {c : ℤ} {H : CPoly} (hc : c ≠ 0) (h : (c : ℝ) + eval x H = 0)
    {k : ℕ} {r : CPoly} (hr : reduce c H k r = true) : eval x r = 0 := by
  induction k generalizing r with
  | zero => rw [isNil_eq_true hr, eval_nil]
  | succ k ih =>
    rcases r with _ | ⟨⟨a,m⟩,p⟩
    · exact eval_nil _
    rw [reduce, Bool.and_eq_true] at hr
    have hh := ih hr.2
    rw [eval_addP, eval_shiftP _ _ _ _ (fun t _ i => by simpa [digit_zero_left] using digit_lt t.2 i),
      eval_shiftP _ (-a) _ _ (fun t ht i => lt_of_le_of_lt
        (Nat.add_le_add_left (digit_le_orAll ht i) _) (noCarry_spec hr.1 i)), mono_zero,
      Int.cast_neg] at hh
    rw [eval_cons]
    apply mul_left_cancel₀ (show (c : ℝ) ≠ 0 by exact_mod_cast hc)
    linear_combination hh + (a * mono x m) * h

def check (σ : ℕ → Scaled) (c : ℤ) (H p : CPoly) : Bool :=
  let r := subst σ p
  !(Nat.beq r.den 0) && reduce c H 1024 r.num

theorem check_ok (h : ∀ i, Represents x (σ i) (v i)) {c : ℤ} {H r : CPoly}
    (hc : c ≠ 0) (he : (c : ℝ) + eval x H = 0)
    (ht : check σ c H r = true) : eval v r = 0 := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true'] at ht
  have hd : (subst σ r).den ≠ 0 := fun h0 => by simp [h0] at ht
  apply (mul_eq_zero.mp ((subst_ok h r).trans (reduce_ok hc he ht.2))).resolve_left
  exact_mod_cast hd

end Scaled
end
end QS.QuarticExample
