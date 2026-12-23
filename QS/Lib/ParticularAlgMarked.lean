module

public import QS.Lib.ParticularAlgCollapse
public import QS.Lib.ParticularAlgTerm
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.EndPoint

open Cert RowLift Weight LaurentSeries

noncomputable section

variable {k n x p T i b pp d f H : Germ} {V : ValuationSubring Germ}

variable {R : Type} [CommRing R] [Algebra ℂ R] {a b : R}
  {A : Subalgebra ℂ Germ} {D : Germ → Germ} {q : Collapse A V D R}
  {m n : ℕ} {g : Germ}

def Marked (q : Collapse A V D R) (x : Germ) (n : ℕ) (f : Germ) (a : R) :=
  Image q (f*x⁻¹^n) a

namespace Marked

theorem plain (h : Image q f a) : Marked q x 0 f a := by
  simpa only [Marked, pow_zero, mul_one] using h

theorem int (c : ℤ) : Marked q x 0 (c:Germ) (c:R) := plain (Image.int q c)

theorem one : Marked q x 0 1 1 := plain (Image.one q)

theorem zero : Marked q x n 0 0 := by rw [Marked,zero_mul]; exact Image.zero q

theorem add (h : Marked q x n f a) (k : Marked q x n g b) :
    Marked q x n (f+g) (a+b) := by
  rw [Marked, add_mul]
  exact Image.add h k

theorem mul (h : Marked q x n f a) (k : Marked q x m g b) :
    Marked q x (n+m) (f*g) (a*b) := by
  rw [Marked,pow_add,mul_mul_mul_comm]
  exact Image.mul h k

theorem pow (h : Marked q x n f a) (j : ℕ) :
    Marked q x (n*j) (f^j) (a^j) := by
  rw [Marked,pow_mul,← mul_pow]
  exact Image.pow h j

theorem raise (h : Marked q x n f a) (hc : Image q x⁻¹ 0) (hm : n < m) :
    Marked q x m f 0 := by
  have hl := Image.mul h (hc.pow (m-n))
  rw [zero_pow (by omega : m-n ≠ 0),mul_zero,mul_assoc,← pow_add,Nat.add_sub_of_le hm.le] at hl
  exact hl

theorem vanishes (h : Marked q x n f a) (hf : f = 0) : a = 0 := by
  subst f
  exact Image.unique h (zero (n := n) (x := x))

variable {u : ℕ → ℕ} {y : ℕ → Germ} {z : ℕ → R}

private theorem mono_scaled {j : ℕ} (hj : j < 256^39)
    (hs : ∀ i, Marked q x (u i) (y i) (z i)) :
    Marked q x (total u j 39) (mono y j) (mono z j) := by
  rw [mono_eq_prod_lt _ hj, mono_eq_prod_lt _ hj]
  suffices ∀ k, Marked q x (total u j k) (∏ i ∈ Finset.range k, y i ^ digit j i)
      (∏ i ∈ Finset.range k, z i ^ digit j i) from this 39
  intro k
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    exact .one
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact ih.mul ((hs k).pow _)

theorem row (hc : Image q x⁻¹ 0) {p : CPoly} (hp : fits u n p = true)
    (hs : ∀ i, Marked q x (u i) (y i) (z i)) :
    Marked q x n (Cert.eval y p) (Cert.eval z (top u n p)) := by
  induction p with
  | nil => simp only [show top u n [] = [] from rfl, eval_nil]; exact .zero
  | cons t p ih =>
    change (Nat.blt t.2 (Nat.pow 256 39) && Nat.ble (total u t.2 39) n && fits u n p) = true at hp
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hp
    have h₁ := mono_scaled hp.1.1 hs
    have h₂ := ih hp.2
    have h₃ := (int (q := q) (x := x) t.1).mul h₁
    rw [Nat.zero_add] at h₃
    rw [eval_cons, show top u n (t :: p) =
      (bif Nat.beq (total u t.2 39) n then t :: top u n p else top u n p) from rfl]
    rcases hp.1.2.lt_or_eq with h | h
    · have h0 : Nat.beq (total u t.2 39) n = false := by
        apply Bool.eq_false_iff.mpr
        exact fun hh => h.ne (Nat.eq_of_beq_eq_true hh)
      rw [h0, Bool.cond_false]
      simpa only [zero_add] using (h₃.raise hc h).add h₂
    · rw [h] at h₃ ⊢
      simp only [Nat.beq_refl, Bool.cond_true, eval_cons]
      exact h₃.add h₂

end Marked

end

end QS.ParticularAlg.EndPoint
