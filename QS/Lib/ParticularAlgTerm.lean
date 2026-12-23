module

public import QS.Lib.ParticularAlgOrigin
public import QS.Lib.RowLiftSound
import QS.Lib.CertSum
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Algebraic.Integral

/-! Polynomial tests for an independent tilt variable. Track both the
constant coefficient and the coefficient at a given degree bound.
This works also when an individual leading coefficient vanishes. -/

@[expose] public section

namespace QS.ParticularAlg

open Polynomial Cert RowLift

noncomputable section

def Term (k x : Germ) (n : ℕ) (f c t : Germ) : Prop :=
  ∃ p : (alg k)[X], p.natDegree ≤ n ∧ aeval x p = f ∧
    (p.coeff 0 : Germ) = c ∧ (p.coeff n : Germ) = t

namespace Term

variable {k x f g a b c d : Germ} {n m : ℕ}

theorem vanishes (h : Term k x n f a b) (hx : x ∉ alg k) (hf : f = 0) : a = 0 ∧ b = 0 := by
  have ht : Transcendental (base k) x := fun h => hx (mem_algebraicClosure_iff.mpr h)
  have h' : Transcendental (alg k) x :=
    (Algebra.IsAlgebraic.transcendental_iff (base k) (alg k)).mp ht
  obtain ⟨p, _, hp, rfl, rfl⟩ := h
  have h0 := transcendental_iff_injective.mp h' (hp.trans (hf.trans (map_zero _).symm))
  simp [h0]

theorem const (hf : f ∈ alg k) : Term k x 0 f f f := by
  refine ⟨C ⟨f, hf⟩, by simp, ?_, ?_, ?_⟩
  · rw [aeval_C]
    rfl
  · rw [coeff_C_zero]
  · rw [coeff_C_zero]

theorem zero : Term k x n 0 0 0 := ⟨0, by simp, by simp, by simp, by simp⟩

theorem variable_x (k x : Germ) : Term k x 1 x 0 1 :=
  ⟨X, by simp, aeval_X _, by simp, by simp⟩

theorem raise (h : Term k x n f a b) (hm : n < m) : Term k x m f a 0 := by
  obtain ⟨p, hp, he, h₀, _⟩ := h
  exact ⟨p, hp.trans hm.le, he, h₀, by rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hm)]; rfl⟩

theorem add (h : Term k x n f a b) (h' : Term k x n g c d) :
    Term k x n (f+g) (a+c) (b+d) := by
  obtain ⟨p, hp, rfl, rfl, rfl⟩ := h
  obtain ⟨q, hq, rfl, rfl, rfl⟩ := h'
  exact ⟨p+q, natDegree_add_le_of_degree_le hp hq, map_add _ _ _, by rw [coeff_add]; rfl,
    by rw [coeff_add]; rfl⟩

theorem sub (h : Term k x n f a b) (h' : Term k x n g c d) :
    Term k x n (f-g) (a-c) (b-d) := by
  obtain ⟨p, hp, rfl, rfl, rfl⟩ := h
  obtain ⟨q, hq, rfl, rfl, rfl⟩ := h'
  exact ⟨p-q, (natDegree_sub_le _ _).trans (max_le hp hq), map_sub _ _ _,
    by rw [coeff_sub]; rfl, by rw [coeff_sub]; rfl⟩

theorem mul (h : Term k x n f a b) (h' : Term k x m g c d) :
    Term k x (n+m) (f*g) (a*c) (b*d) := by
  obtain ⟨p, hp, rfl, rfl, rfl⟩ := h
  obtain ⟨q, hq, rfl, rfl, rfl⟩ := h'
  exact ⟨p*q, natDegree_mul_le_of_le hp hq, map_mul _ _ _, by simp [coeff_mul],
    by rw [coeff_mul_add_eq_of_natDegree_le hp hq]; rfl⟩

theorem pow (h : Term k x n f a b) (j : ℕ) : Term k x (n*j) (f^j) (a^j) (b^j) := by
  induction j with
  | zero => simpa using (const (x := x) (one_mem (alg k)))
  | succ j ih => simp only [Nat.mul_succ, pow_succ]; exact ih.mul h

end Term

namespace Weight

def total (w : ℕ → ℕ) (m : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun i u => Nat.add u (Nat.mul (w i) (digit m i))

def fits (w : ℕ → ℕ) (n : ℕ) (p : CPoly) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun t _ r => Nat.blt t.2 (Nat.pow 256 39) && Nat.ble (total w t.2 39) n && r) p

def top (w : ℕ → ℕ) (n : ℕ) (p : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) []
    (fun t _ q => bif Nat.beq (total w t.2 39) n then t :: q else q) p

variable {k x : Germ} {w : ℕ → ℕ} {n : ℕ} {f a b : ℕ → Germ}

private theorem mono_term {m : ℕ} (hm : m < 256^39)
    (hs : ∀ i, digit m i ≠ 0 → Term k x (w i) (f i) (a i) (b i)) :
    Term k x (total w m 39) (mono f m) (mono a m) (mono b m) := by
  rw [mono_eq_prod_lt _ hm, mono_eq_prod_lt _ hm, mono_eq_prod_lt _ hm]
  suffices ∀ j, Term k x (total w m j) (∏ i ∈ Finset.range j, f i ^ digit m i)
      (∏ i ∈ Finset.range j, a i ^ digit m i) (∏ i ∈ Finset.range j, b i ^ digit m i) from
    this 39
  intro j
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    exact .const (one_mem _)
  | succ j ih =>
    have ht : Term k x (w j * digit m j) (f j ^ digit m j) (a j ^ digit m j)
        (b j ^ digit m j) := by
      by_cases h : digit m j = 0
      · simp only [h, Nat.mul_zero, pow_zero]
        exact .const (one_mem _)
      exact (hs j h).pow _
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    exact ih.mul ht

private theorem eval_aux {p : CPoly} (hp : fits w n p = true)
    (hs : ∀ t ∈ p, ∀ i, digit t.2 i ≠ 0 → Term k x (w i) (f i) (a i) (b i)) :
    Term k x n (Cert.eval f p) (Cert.eval a p) (Cert.eval b (top w n p)) := by
  induction p with
  | nil => simp only [show top w n [] = [] from rfl, eval_nil]; exact .zero
  | cons t p ih =>
    change (Nat.blt t.2 (Nat.pow 256 39) && Nat.ble (total w t.2 39) n && fits w n p) = true at hp
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hp
    have h₁ := mono_term hp.1.1 (hs t List.mem_cons_self)
    have h₂ := ih hp.2 (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    have h₃ := (Term.const (x := x) (intCast_mem (alg k) t.1)).mul h₁
    rw [Nat.zero_add] at h₃
    rw [eval_cons, eval_cons, show top w n (t :: p) =
      (bif Nat.beq (total w t.2 39) n then t :: top w n p else top w n p) from rfl]
    rcases hp.1.2.lt_or_eq with h | h
    · have h0 : Nat.beq (total w t.2 39) n = false := by
        apply Bool.eq_false_iff.mpr
        exact fun hh => h.ne (Nat.eq_of_beq_eq_true hh)
      rw [h0, Bool.cond_false]
      simpa only [zero_add] using (h₃.raise h).add h₂
    · rw [h] at h₃ ⊢
      simp only [Nat.beq_refl, Bool.cond_true, eval_cons]
      exact h₃.add h₂

theorem eval_term {p : CPoly} {l : List ℕ} (hp : fits w n p = true)
    (hl : suppOk l 39 (orAll p) = true)
    (hs : ∀ i ∈ l, Term k x (w i) (f i) (a i) (b i)) :
    Term k x n (Cert.eval f p) (Cert.eval a p) (Cert.eval b (top w n p)) :=
  eval_aux hp fun _ ht i hi => hs i
    (suppOk_spec hl i (ne_of_gt ((Nat.pos_of_ne_zero hi).trans_le (digit_le_orAll ht i))))

end Weight

end

end QS.ParticularAlg
