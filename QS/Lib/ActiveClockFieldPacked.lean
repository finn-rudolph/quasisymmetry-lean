module

public import QS.Lib.RowLiftSound
import Mathlib.Tactic.Ring

/-!
# Substitution and differentiation of checked CPoly rows

All polynomial expressions are computed from the existing rows by the
kernel. The Boolean travels with the polynomial and includes carry,
support, and derivative checks. Substitution only touches the chosen
digit, leaving the other places packed.
-/

@[expose] public section

namespace QS.ActiveClock

open Cert RowLift

noncomputable section

structure Packed where
  terms : CPoly
  ok : Bool

namespace Packed

def raw (p : CPoly) : Packed := ⟨p, true⟩
def v (i : ℕ) : Packed := raw [(1, 256 ^ i)]
def const (n : ℤ) : Packed := raw [(n, 0)]
def neg (p : Packed) : Packed := ⟨negP p.terms, p.ok⟩
def plus (p q : Packed) : Packed := ⟨addP p.terms q.terms, p.ok && q.ok⟩
def times (p q : Packed) : Packed :=
  ⟨mulP p.terms q.terms, p.ok && q.ok && noCarry (orAll p.terms) (orAll q.terms)⟩
def sq (p : Packed) : Packed := times p p
def prod : List Packed → Packed
  | [] => const 1
  | [p] => p
  | p :: q :: ps => times p (prod (q :: ps))

def collect (ps : List Packed) : Packed :=
  ⟨sumAll (ps.map terms), ps.all ok⟩

def expand (i : ℕ) (q : Packed) (a : ℤ) : ℕ → ℕ → Packed :=
  Nat.rec (motive := fun _ => ℕ → Packed) (fun m => raw [(a,m)])
    (fun _ r m => times (r (m - 256 ^ i)) q)

def subst (p : Packed) (i : ℕ) (q : Packed) : Packed :=
  let r := collect (p.terms.map fun a => expand i q a.1 (digit a.2 i) a.2)
  ⟨r.terms, p.ok && q.ok && r.ok⟩

def substs (p : Packed) (cs : List (ℕ × Packed)) : Packed :=
  cs.foldl (fun a c => a.subst c.1 c.2) p

def comps (cs : List (ℕ × Packed)) : List (ℕ × CPoly) :=
  cs.map fun c => (c.1, c.2.terms)

def diff (p : Packed) (cs : List (ℕ × Packed)) (fixed : List ℕ) : Packed :=
  let r := derivD 0 0 (comps cs) p.terms
  ⟨r, p.ok && cs.all (fun c => c.2.ok) &&
    suppOk (fixed ++ (comps cs).map Prod.fst) 64 (orAll p.terms) &&
    checkDeriv 0 0 (comps cs) p.terms r⟩

def check (p q : Packed) : Bool :=
  p.ok && q.ok && isNil (addP p.terms (negP q.terms))

variable {K : Type*} [CommRing K] {x : ℕ → K} {p q : Packed} {i : ℕ}

def val (x : ℕ → K) (p : Packed) : K := eval x p.terms

/-- Semantic result with the computational checks supplied by a caller. -/
def Gives (x : ℕ → K) (p : Packed) (a : K) : Prop := p.ok = true → val x p = a

theorem check_eq (x : ℕ → K) (h : check p q = true) : val x p = val x q := by
  simp only [check, Bool.and_eq_true] at h
  have he := congrArg (eval x) (isNil_eq_true h.2)
  rw [eval_addP, eval_negP, eval_nil] at he
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact he)

theorem var (x : ℕ → K) (i : ℕ) : Gives x (v i) (x i) := by
  intro _
  simp [val, v, raw, mono_unit]

theorem num (x : ℕ → K) (a : ℤ) : Gives x (const a) a := by
  intro _
  simp [val, const, raw, mono_zero]

variable {a b : K}

theorem Gives.add (hp : Gives x p a) (hq : Gives x q b) : Gives x (plus p q) (a + b) := by
  intro h
  simp only [plus, Bool.and_eq_true] at h
  change eval x (addP p.terms q.terms) = _
  rw [eval_addP, ← hp h.1, ← hq h.2]
  rfl

theorem Gives.neg (hp : Gives x p a) : Gives x (neg p) (-a) := by
  intro h
  change eval x (negP p.terms) = _
  rw [eval_negP, ← hp h]
  rfl

theorem Gives.mul (hp : Gives x p a) (hq : Gives x q b) : Gives x (times p q) (a * b) := by
  intro h
  simp only [times, Bool.and_eq_true] at h
  change eval x (mulP p.terms q.terms) = _
  rw [eval_mulP _ _ _ h.2, ← hp h.1.1, ← hq h.1.2]
  rfl

theorem Gives.square (hp : Gives x p a) : Gives x (sq p) (a ^ 2) := by
  rw [pow_two]; exact hp.mul hp

theorem collect_val {ps : List Packed} {x : ℕ → K} :
    Gives x (collect ps) (ps.map (val x)).sum := by
  intro h
  clear h
  unfold val collect
  rw [eval_sumAll]
  induction ps with
  | nil => simp
  | cons a ps ih => rw [List.map_cons, List.map_cons, sumEval_cons, List.sum_cons, ih]

theorem expand_val (a : ℤ) (hq : Gives x q (x i)) (n m : ℕ) (h : digit m i = n) :
    Gives x (expand i q a n m) ((a : K) * mono x m) := by
  induction n generalizing m with
  | zero =>
    intro _
    change eval x [(a, m)] = _
    rw [eval_cons, eval_nil, add_zero]
  | succ n ih =>
    have hn : digit m i ≠ 0 := by omega
    rw [mono_sub_unit x hn, ← mul_assoc]
    exact (ih _ (by rw [digit_sub_unit hn i, ite_eq_left rfl, h, Nat.add_sub_cancel])).mul hq

theorem subst_val (p : Packed) (hq : Gives x q (x i)) : Gives x (p.subst i q) (val x p) := by
  intro h
  let f := fun t : ℤ × ℕ => expand i q t.1 (digit t.2 i) t.2
  have h' : (collect (p.terms.map f)).ok = true := (Bool.and_eq_true_iff.mp h).2
  change val x (collect (p.terms.map f)) = _
  rw [collect_val h', List.map_map]
  unfold val eval
  congr 1
  apply List.map_congr_left
  intro t ht
  exact expand_val t.1 hq _ _ rfl
    (List.all_eq_true.mp h' _ (List.mem_map.mpr ⟨_, ht, rfl⟩))

theorem substs_ok {cs : List (ℕ × Packed)} (h : (p.substs cs).ok = true) : p.ok = true := by
  induction cs generalizing p with
  | nil => exact h
  | cons c cs ih =>
    have h' := ih (p := p.subst c.1 c.2) h
    simp only [subst, Bool.and_eq_true] at h'
    exact h'.1.1

theorem substs_val (p : Packed) {cs : List (ℕ × Packed)}
    (hc : ∀ c ∈ cs, Gives x c.2 (x c.1)) : Gives x (p.substs cs) (val x p) := by
  intro h
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih =>
    exact (ih (p.subst c.1 c.2) (fun a ha => hc a (List.mem_cons_of_mem _ ha)) h).trans
      (subst_val p (hc c List.mem_cons_self) (substs_ok (cs := cs) h))

theorem diff_val {cs : List (ℕ × Packed)} {fixed : List ℕ} (p : Packed) (δ : Derivation ℤ K K)
    (hc : ∀ c ∈ cs, Gives x c.2 (δ (x c.1))) (hf : ∀ i ∈ fixed, δ (x i) = 0) :
    Gives x (p.diff cs fixed) (δ (val x p)) := by
  intro h
  simp only [diff, Bool.and_eq_true] at h
  refine derivStep (comps cs) fixed 64 h.2 h.1.2 x δ ?_ hf
  intro c ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact hc b hb (List.all_eq_true.mp h.1.1.2 b hb)

end Packed

end

end QS.ActiveClock
