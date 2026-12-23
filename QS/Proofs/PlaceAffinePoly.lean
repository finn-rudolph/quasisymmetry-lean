module

public import QS.Lib.ParticularPlaceSubstitute
public import QS.Lib.CertDeriv
import QS.Lib.CertSum
import QS.Lib.CertUnit
import Mathlib.Tactic.Ring

/-! Polynomial substitution in a jet row. Keep the carry checks of
`Cert` alongside the polynomials, including all intermediate products.
Soundness does not require the tables to be sorted or normalized. -/

@[expose] public section

namespace QS.PressurePlace.Affine

open Cert

noncomputable section

structure Poly where
  tab : CPoly
  ok : Bool

namespace Poly

def raw (p : CPoly) : Poly := ⟨p, true⟩
def var (i : ℕ) : Poly := raw [(1, 256 ^ i)]
def num (n : ℤ) : Poly := raw [(n, 0)]
def ofF (f : Formula) : Poly := ⟨f.poly, f.safe⟩

def mul (p q : Poly) : Poly :=
  ⟨mulP p.tab q.tab, p.ok && q.ok && noCarry (orAll p.tab) (orAll q.tab)⟩

def pow (p : Poly) : ℕ → Poly
  | 0 => num 1
  | n + 1 => (pow p n).mul p

def sum (ps : List Poly) : Poly :=
  ⟨sumAll (ps.map tab), ps.all ok⟩

def guard (p : Poly) (h : Bool) : Poly := ⟨p.tab, h && p.ok⟩

def substM (σ : ℕ → Poly) (m : ℕ) : ℕ → Poly
  | 0 => num 1
  | n + 1 =>
    if digit m n = 0 then substM σ m n
    else (substM σ m n).mul ((σ n).pow (digit m n))

def subst (p : Poly) (n : ℕ) (σ : ℕ → Poly) : Poly :=
  (sum (p.tab.map fun t => (raw [(t.1, 0)]).mul (substM σ t.2 n))).guard
    (p.ok && p.tab.all fun t => decide (t.2 < 256 ^ n))

variable {R : Type*} [CommRing R] {u : ℕ → R} {p q : Poly} {a b : R}

def Represents (u : ℕ → R) (p : Poly) (a : R) : Prop :=
  p.ok = true → eval u p.tab = a

theorem var_rep (u : ℕ → R) (i : ℕ) : (var i).Represents u (u i) := by
  intro _
  simp [var, raw, mono_unit]

theorem num_rep (u : ℕ → R) (n : ℤ) : (num n).Represents u (n : R) := by
  intro _
  simp [num, raw, mono_zero]

theorem ofF_rep (u : ℕ → R) (f : Formula) : (ofF f).Represents u (f.val u) :=
  Formula.eval_poly u

theorem Represents.mul (hp : p.Represents u a) (hq : q.Represents u b) :
    (p.mul q).Represents u (a * b) := by
  intro h
  simp only [Poly.mul, Bool.and_eq_true] at h
  exact (eval_mulP u p.tab q.tab h.2).trans (congrArg₂ _ (hp h.1.1) (hq h.1.2))

theorem Represents.pow (hp : p.Represents u a) (n : ℕ) : (p.pow n).Represents u (a ^ n) := by
  induction n with
  | zero => simpa [Poly.pow] using num_rep u 1
  | succ n ih => rw [Poly.pow, pow_succ]; exact ih.mul hp

theorem rep_sum {f : ℤ × ℕ → Poly} {p : CPoly} {v : ℕ → R} {c : R}
    (h : ∀ t ∈ p, (f t).Represents u (c * ((t.1 : R) * mono v t.2))) :
    (sum (p.map f)).Represents u (c * eval v p) := by
  intro hs
  simp only [sum, eval_sumAll] at hs ⊢
  induction p with
  | nil => simp [sumEval_nil]
  | cons t p ih =>
    rw [List.map_cons, List.all_cons, Bool.and_eq_true] at hs
    rw [List.map_cons, List.map_cons, sumEval_cons, h t List.mem_cons_self hs.1,
      ih (fun s he => h s (List.mem_cons_of_mem _ he)) hs.2, eval_cons, mul_add]

private theorem rep_substM {σ : ℕ → Poly} {v : ℕ → R} (h : ∀ i, (σ i).Represents u (v i))
    (m n : ℕ) : (substM σ m n).Represents u (∏ i ∈ Finset.range n, v i ^ digit m i) := by
  induction n with
  | zero => simpa [substM] using num_rep u 1
  | succ n ih =>
    rw [substM, Finset.prod_range_succ]
    split
    · rename_i he
      rwa [he, pow_zero, mul_one]
    exact ih.mul ((h n).pow _)

theorem Represents.subst {σ : ℕ → Poly} {v : ℕ → R} (hp : p.Represents v a)
    (n : ℕ) (h : ∀ i, (σ i).Represents u (v i)) : (p.subst n σ).Represents u a := by
  intro hs
  simp only [Poly.subst, guard, Bool.and_eq_true] at hs
  rw [← hp hs.1.1, ← one_mul (eval v p.tab)]
  refine rep_sum (f := fun t => (raw [(t.1, 0)]).mul (substM σ t.2 n)) ?_ hs.2
  intro t ht
  rw [one_mul]
  have hb := of_decide_eq_true (List.all_eq_true.mp hs.1.2 t ht)
  have he : mono v t.2 = ∏ i ∈ Finset.range n, v i ^ digit t.2 i := by
    rw [mono_eq_prod _ (le_max_left t.2 n)]
    symm
    apply Finset.prod_subset (Finset.range_subset_range.mpr (le_max_right t.2 n))
    intro i _ hi
    have hi' := le_of_not_gt (mt Finset.mem_range.mpr hi)
    have h' : t.2 < 256 ^ i := hb.trans_le (Nat.pow_le_pow_right (by decide) hi')
    rw [digit, Nat.div_eq_of_lt h', Nat.zero_mod, pow_zero]
  rw [he]
  exact (num_rep u t.1).mul (rep_substM h _ _)

end Poly

end

end QS.PressurePlace.Affine
