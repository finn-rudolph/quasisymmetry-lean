module

public import QS.Lib.ActiveClockFieldPacked
import Mathlib.Tactic.Ring

/-! Reduction of checked packed expressions using short monomial identities. -/

@[expose] public section

namespace QS.ActiveClock.Packed

open Cert RowLift
noncomputable section

structure Rule where
  c : ℤ
  ids : List ℕ
  rhs : Packed

def strip : List ℕ → ℕ → Option ℕ
  | [], m => some m
  | i :: is, m =>
    if Nat.beq (digit m i) 0 then none else strip is (m - 256 ^ i)

/-- Split into the unchanged terms and the quotient terms. Multiplying
the latter as a group needs only one carry check. -/
def partitionTerm (r : Rule) (a : ℤ × ℕ) (ps : CPoly × CPoly) : CPoly × CPoly :=
  match strip r.ids a.2 with
  | none => (a :: ps.1, ps.2)
  | some m =>
    if a.1 / r.c * r.c == a.1 then (ps.1, (a.1 / r.c,m) :: ps.2) else (a :: ps.1, ps.2)

def partitionTerms (r : Rule) (l : CPoly) : CPoly × CPoly :=
  List.rec (motive := fun _ => CPoly × CPoly) ([],[]) (fun a _ q => partitionTerm r a q) l

def rewriteBy (p : Packed) (r : Rule) : Packed :=
  let ps := partitionTerms r p.terms
  plus ⟨ps.1, p.ok⟩ (times r.rhs (raw ps.2))

def rewriteAll (p : Packed) (rs : List Rule) : Packed := rs.foldl rewriteBy p

variable {R : Type*} [CommRing R] {x : ℕ → R} {p q : Packed} {a b : R} {r : Rule}

def Rule.Holds (r : Rule) (x : ℕ → R) : Prop :=
  Gives x r.rhs ((r.c : R) * (r.ids.map x).prod)

theorem strip_sound (x : ℕ → R) {is : List ℕ} {m n : ℕ} (h : strip is m = some n) :
    mono x m = (is.map x).prod * mono x n := by
  induction is generalizing m with
  | nil =>
    obtain rfl := Option.some.inj h
    rw [List.map_nil, List.prod_nil, one_mul]
  | cons i is ih =>
    rw [strip] at h
    split at h
    · contradiction
    next hi =>
      have hh : digit m i ≠ 0 := fun ht => hi (by rw [ht]; rfl)
      rw [mono_sub_unit x hh, ih h, List.map_cons, List.prod_cons]
      ring

theorem partition_sound (r : Rule) (x : ℕ → R) (l : CPoly) :
    eval x (partitionTerms r l).1 + ((r.c : R) * (r.ids.map x).prod) *
      eval x (partitionTerms r l).2 = eval x l := by
  induction l with
  | nil =>
    change eval x [] + _ * eval x [] = eval x []
    simp
  | cons t l ih =>
    change eval x (partitionTerm r t (partitionTerms r l)).1 +
      _ * eval x (partitionTerm r t (partitionTerms r l)).2 = _
    rw [eval_cons x t l, ← ih]
    unfold partitionTerm
    split
    · rw [eval_cons]; ring
    next m hm =>
      split
      next hc =>
        have h₁ : ((t.1 / r.c : ℤ) : R) * r.c = (t.1 : R) := by
          rw [← Int.cast_mul, beq_iff_eq.mp hc]
        rw [eval_cons, strip_sound x hm, ← h₁]
        ring
      · rw [eval_cons]; ring

theorem Gives.rewriteBy (hp : Gives x p a) (h : r.Holds x) : Gives x (p.rewriteBy r) a := by
  have hs : Gives x ⟨(partitionTerms r p.terms).1, p.ok⟩
      (eval x (partitionTerms r p.terms).1) := fun _ => rfl
  have ht : Gives x (raw (partitionTerms r p.terms).2)
      (eval x (partitionTerms r p.terms).2) := fun _ => rfl
  intro ho
  exact ((hs.add (Gives.mul h ht)) ho).trans ((partition_sound _ _ _).trans
    (hp (Bool.and_eq_true_iff.mp ho).1))

theorem Gives.rewriteAll (hp : Gives x p a) {rs : List Rule} (h : ∀ r ∈ rs, Rule.Holds r x) :
    Gives x (p.rewriteAll rs) a := by
  induction rs generalizing p with
  | nil => exact hp
  | cons r rs ih =>
    exact ih (hp.rewriteBy (h r List.mem_cons_self)) fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem Gives.checked (hp : Gives x p a) (hq : Gives x q b) (h : check p q = true) : a = b := by
  have he := check_eq x h
  simp only [check, Bool.and_eq_true] at h
  rw [hp h.1.1, hq h.1.2] at he
  exact he

end

end QS.ActiveClock.Packed
