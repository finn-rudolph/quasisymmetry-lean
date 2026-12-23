module

public import QS.Proofs.PlaceAffinePoly
import QS.Lib.RowLiftAltLaurent
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Division-free changes of variable. If A Xʳ = B then substitution
in P, clearing A to a common power L, gives Aᴸ P. In particular this
preserves the vanishing of P even if the pivot A is zero. -/

@[expose] public section

namespace QS.PressurePlace.Affine.Poly

open Cert

noncomputable section

def replaceTerm (j r L : ℕ) (A B : Poly) (t : ℤ × ℕ) : Poly :=
  let q := digit t.2 j / r
  let m := t.2 - q * r * 256 ^ j
  (((raw [(t.1, m)]).mul (A.pow (L - q))).mul (B.pow q)).guard (decide (q ≤ L))

def replace (p : Poly) (j r L : ℕ) (A B : Poly) : Poly :=
  (sum (p.tab.map (replaceTerm j r L A B))).guard p.ok

def times (p : Poly) (z : ℤ) := (num z).mul p

def neg (p : Poly) : Poly := ⟨negP p.tab, p.ok⟩

def same (p q : Poly) : Bool := p.ok && q.ok && isNil (addP p.tab (negP q.tab))

variable {R : Type*} [CommRing R] {u : ℕ → R} {p q A B : Poly} {a b c : R}

theorem Represents.replace (hp : p.Represents u c) (j r L : ℕ)
    (hA : A.Represents u a) (hB : B.Represents u b) (he : a * u j ^ r = b) :
    (p.replace j r L A B).Represents u (a ^ L * c) := by
  intro h
  simp only [Poly.replace, guard, Bool.and_eq_true] at h
  rw [← hp h.1]
  refine rep_sum (f := replaceTerm j r L A B) ?_ h.2
  intro t _
  let q := digit t.2 j / r
  let m := t.2 - q * r * 256 ^ j
  have ht : (raw [(t.1, m)]).Represents u ((t.1 : R) * mono u m) := by
    intro _
    simp [raw]
  intro hs
  have hg : q ≤ L ∧ (((raw [(t.1, m)]).mul (A.pow (L - q))).mul (B.pow q)).ok = true := by
    simpa only [replaceTerm, guard, Bool.and_eq_true, decide_eq_true_eq] using hs
  have hm : mono u t.2 = mono u m * u j ^ (q * r) :=
    (RowLiftAlt.mono_sub_units u _ _ (Nat.div_mul_le_self _ _)).1
  refine (((ht.mul (hA.pow (L - q))).mul (hB.pow q)) hg.2).trans ?_
  rw [hm, ← he, mul_pow, Nat.mul_comm q r, pow_mul,
    show a ^ L = a ^ (L - q) * a ^ q by rw [← pow_add, Nat.sub_add_cancel hg.1]]
  ring

theorem Represents.elim (hp : p.Represents u 0) (j r L : ℕ)
    (hA : A.Represents u a) (hB : B.Represents u b) (he : a * u j ^ r = b) :
    (p.replace j r L A B).Represents u 0 := by
  simpa only [mul_zero] using hp.replace j r L hA hB he

theorem Represents.times (hp : p.Represents u a) (z : ℤ) :
    (p.times z).Represents u ((z : R) * a) := (num_rep u z).mul hp

theorem Represents.neg (hp : p.Represents u a) :
    p.neg.Represents u (-a) := fun h => (eval_negP u p.tab).trans (congrArg _ (hp h))

theorem Represents.eq (hp : p.Represents u a) (hq : q.Represents u b) (he : p.same q = true) :
    a = b := by
  simp only [same, Bool.and_eq_true] at he
  have hf := congrArg (eval u) (isNil_eq_true he.2)
  rw [eval_addP, eval_negP, hp he.1.1, hq he.1.2, eval_nil] at hf
  exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])

def slice (p : Poly) (j r : ℕ) : Poly :=
  (sum ((p.tab.filter fun t => decide (digit t.2 j = r)).map
    fun t => raw [(t.1, t.2 - r * 256 ^ j)])).guard p.ok

def linear (p : Poly) (j : ℕ) : Bool :=
  p.tab.all fun t => decide (digit t.2 j ≤ 1)

def pivot (p : Poly) (j L : ℕ) (f : Poly) : Poly :=
  (p.replace j 1 L (f.slice j 1) (f.slice j 0).neg).guard (f.ok && f.linear j)

private theorem decomposition (u : ℕ → R) {p : CPoly} {j : ℕ}
    (h : (raw p).linear j = true) :
    eval u p = eval u ((raw p).slice j 1).tab * u j + eval u ((raw p).slice j 0).tab := by
  simp only [linear, raw, slice, guard, sum, eval_sumAll] at h ⊢
  induction p with
  | nil => simp [sumEval_nil]
  | cons t p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [eval_cons, ih h.2, List.filter_cons, List.filter_cons]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h.1 with h0 | h1
    · simp [h0, sumEval_cons, add_left_comm]
    have hm := (RowLiftAlt.mono_sub_units u 1 t.2 (le_of_eq h1.symm)).1
    simp only [h1, decide_true, Nat.one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, sumEval_cons, eval_cons, eval_nil, hm]
    ring

theorem Represents.pivot (hp : p.Represents u 0) (j L : ℕ) (hf : q.Represents u 0) :
    (p.pivot j L q).Represents u 0 := by
  intro h
  simp only [Poly.pivot, guard, Bool.and_eq_true] at h
  have hh := decomposition u (p := q.tab) (j := j) h.1.2
  rw [hf h.1.1] at hh
  have hr (r) : (q.slice j r).Represents u (eval u (q.slice j r).tab) := fun _ => rfl
  exact hp.elim j 1 L (hr 1) (hr 0).neg
    (by rw [pow_one]; exact eq_neg_of_add_eq_zero_left hh.symm) h.2

end

end QS.PressurePlace.Affine.Poly
