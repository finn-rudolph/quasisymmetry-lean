module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring

/-! Elementary operations used by both modular checks. The list recursors force residues as
natural number literals in kernel reduction. Only operations on residue classes are needed. -/

@[expose] public section
namespace QS.ClockProfile.Modular
open Polynomial
noncomputable section

/-- Force v before passing it on, to avoid retaining its entire expression. -/
def forceN {β : Type} (v : ℕ) (k : ℕ → β) : β :=
  Nat.rec (motive := fun _ => β) (k 0) (fun m _ => k (Nat.succ m)) v

/-- `true` iff the list is empty. -/
def isNilL {α : Type} (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) l

/-- The first entry of a list of natural numbers (`0` for the empty list). -/
def headN (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun x _ _ => x) l

/-- The list without its first entry. -/
def tailN (l : List ℕ) : List ℕ := List.rec (motive := fun _ => List ℕ) [] (fun _ t _ => t) l

/-- `(-1)^e` mod `M`, as `1` or `M - 1`. -/
def negPow (M e : ℕ) : ℕ := bif Nat.beq (Nat.mod e 2) 0 then 1 else Nat.sub M 1

/-- `a x + nh y mod M` along the lists `x` and `y`, aligned at their heads; once `y` ends, `a x mod M`. -/
def combPad (M a nh : ℕ) (r : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun x _ k pr => List.rec (motive := fun _ => List ℕ)
       (forceN (Nat.mod (Nat.mul a x) M) (fun v => v :: k []))
       (fun y pr' _ => forceN (Nat.mod (Nat.add (Nat.mul a x) (Nat.mul nh y)) M) (fun v => v :: k pr')) pr) r

theorem raw_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr (fun e => h (Nat.beq_eq.mp e))

private theorem raw_mod (a m : ℕ) : Nat.mod a m = a % m := rfl
private theorem raw_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem raw_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem raw_sub (a b : ℕ) : Nat.sub a b = a - b := rfl

@[simp] theorem forceN_eq {β : Type} (v : ℕ) (k : ℕ → β) : forceN v k = k v := by cases v <;> rfl
attribute [local simp] raw_mod raw_add raw_mul raw_sub

theorem cast_negPow {M : ℕ} (hm : 0 < M) (k : ℕ) : (negPow M k : ZMod M) = (-1) ^ k := by
  rw [neg_one_pow_eq_pow_mod_two]
  unfold negPow
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h, Nat.cast_sub hm]

/-- Interpret a descending row, retaining any leading zero slots in the formal degree. -/
def descending (M : ℕ) : List ℕ → Polynomial (ZMod M)
  | [] => 0
  | a :: t => C (a : ZMod M) * X ^ t.length + descending M t

theorem descending_degree_lt (M : ℕ) (xs : List ℕ) : (descending M xs).degree < xs.length := by
  induction xs with
  | nil => simp [descending]
  | cons a t ih =>
    apply (degree_add_le _ _).trans_lt; apply max_lt
    · exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
    · exact ih.trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))

theorem descending_top (M a : ℕ) (xs : List ℕ) :
    (descending M (a :: xs)).coeff xs.length = a := by
  simp [descending, coeff_eq_zero_of_degree_lt (descending_degree_lt M xs)]

theorem combPad_length (M a nh : ℕ) (xs ys : List ℕ) : (combPad M a nh xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => change (forceN _ (fun z => z :: combPad M a nh xs [])).length = _; simp [ih]
    | cons y ys => change (forceN _ (fun z => z :: combPad M a nh xs ys)).length = _; simp [ih]

theorem combPad_bounded {M : ℕ} (hm : 0 < M) (a nh : ℕ) (xs ys : List ℕ) :
    ∀ v ∈ combPad M a nh xs ys, v < M := by
  induction xs generalizing ys with
  | nil => simp [combPad]
  | cons x xs ih =>
    cases ys with
    | nil =>
      change ∀ v ∈ forceN _ (fun z => z :: combPad M a nh xs []), _
      simp only [forceN_eq, List.mem_cons, forall_eq_or_imp]
      exact ⟨Nat.mod_lt _ hm, ih _⟩
    | cons y ys =>
      change ∀ v ∈ forceN _ (fun z => z :: combPad M a nh xs ys), _
      simp only [forceN_eq, List.mem_cons, forall_eq_or_imp]
      exact ⟨Nat.mod_lt _ hm, ih _⟩

theorem descending_combPad (M a nh : ℕ) (xs ys : List ℕ) (hle : ys.length ≤ xs.length) :
    descending M (combPad M a nh xs ys) = C (a : ZMod M) * descending M xs +
      C (nh : ZMod M) * descending M ys * X ^ (xs.length - ys.length) := by
  induction xs generalizing ys with
  | nil => have : ys = [] := by simpa using hle
           subst ys; simp [combPad, descending]
  | cons x xs ih =>
    cases ys with
    | nil =>
      change descending M (forceN _ (fun z => z :: combPad M a nh xs [])) = _
      simp [descending, combPad_length, ih [] (by simp)]
      ring
    | cons y ys =>
      have h' : ys.length ≤ xs.length := by simpa using hle
      change descending M (forceN _ (fun z => z :: combPad M a nh xs ys)) = _
      simp only [forceN_eq, descending, combPad_length, ih ys h', List.length_cons,
        Nat.add_sub_add_right, raw_add, raw_mul, raw_mod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, map_add, map_mul]
      have he : X ^ xs.length = (X : Polynomial (ZMod M)) ^ ys.length * X ^ (xs.length - ys.length) := by
        rw [← pow_add, Nat.add_sub_of_le h']
      rw [he]; ring

/-- Removing the leading slot after the pseudo-division step agrees with polynomial subtraction. -/
theorem descending_reduce (M a b : ℕ) (xs ys : List ℕ) (ha : a ≤ M) (hle : ys.length ≤ xs.length) :
    descending M (combPad M b (M-a) xs ys) = C (b : ZMod M) * descending M (a :: xs) +
      descending M (b :: ys) * (- C (a : ZMod M) * X ^ (xs.length - ys.length)) := by
  rw [descending_combPad _ _ _ _ _ hle, Nat.cast_sub ha, ZMod.natCast_self, zero_sub]
  simp only [descending, map_neg]
  have he : X ^ xs.length = (X : Polynomial (ZMod M)) ^ ys.length * X ^ (xs.length - ys.length) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [he]; ring

theorem descending_natDegree_le (M : ℕ) (l : List ℕ) {d : ℕ} (h : l.length ≤ d + 1) :
    (descending M l).natDegree ≤ d := by
  by_cases hz : descending M l = 0
  · simp [hz]
  · have hh := (natDegree_lt_iff_degree_lt hz).mpr (descending_degree_lt M l)
    omega

end
end QS.ClockProfile.Modular
