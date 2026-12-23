module

public import QS.Lib.ParticularAlgSymbols
import QS.Lib.CertSum

/-! A two-index filtration for the two pressure rows. The first
index is the number of powers of c needed to clear denominators.
The second counts factors in the ideal of the fast point. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open Cert RowLift

noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K] {A : Subalgebra ℂ K} {I : Ideal A}
  {c : A} {a b n m : ℕ} {x y : K}

def Filtered {A : Subalgebra ℂ K} (I : Ideal A) (c : A) (n a : ℕ) (x : K) :=
  ∃ z ∈ I^a, (z : A).val = c.val^n * x

namespace Filtered

theorem constant (h : x ∈ A) : Filtered I c 0 0 x :=
  ⟨⟨x,h⟩,by simp,by simp⟩

theorem small (h : c ∈ I) : Filtered I c 1 1 1 :=
  ⟨c,by simpa,by simp⟩

theorem add (hx : Filtered I c n a x) (hy : Filtered I c n a y) :
    Filtered I c n a (x+y) := by
  obtain ⟨u,hu,he⟩ := hx
  obtain ⟨v,hv,hf⟩ := hy
  exact ⟨u+v,add_mem hu hv,by rw [Subalgebra.coe_add,he,hf,mul_add]⟩

theorem mul (hx : Filtered I c n a x) (hy : Filtered I c m b y) :
    Filtered I c (n+m) (a+b) (x*y) := by
  obtain ⟨u,hu,he⟩ := hx
  obtain ⟨v,hv,hf⟩ := hy
  exact ⟨u*v,by rw [pow_add]; exact Ideal.mul_mem_mul hu hv,by
    rw [Subalgebra.coe_mul,he,hf,pow_add,mul_mul_mul_comm]⟩

theorem pow (hx : Filtered I c n a x) (i : ℕ) : Filtered I c (n*i) (a*i) (x^i) := by
  induction i with
  | zero => rw [mul_zero,mul_zero,pow_zero]; exact constant (one_mem _)
  | succ i ih => rw [Nat.mul_succ,Nat.mul_succ,pow_succ]; exact ih.mul hx

theorem raise (hx : Filtered I c n a x) (hc : c ∈ I) (hn : n ≤ m) (ha : b+n ≤ a+m) :
    Filtered I c m b x := by
  have h := hx.mul ((small hc).pow (m-n))
  rw [Nat.one_mul,Nat.add_sub_of_le hn,one_pow,mul_one] at h
  obtain ⟨u,hu,he⟩ := h
  exact ⟨u,Ideal.pow_le_pow_right (by omega : b ≤ a+(m-n)) hu,he⟩

def fits (w l : ℕ → ℕ) (n b : ℕ) (p : CPoly) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun t _ r =>
    Nat.blt t.2 (Nat.pow 256 39) && Nat.ble (Weight.total w t.2 39) n &&
    Nat.ble (Nat.add b (Weight.total w t.2 39)) (Nat.add (Weight.total l t.2 39) n) && r) p

variable {w l : ℕ → ℕ} {f : ℕ → K}

private theorem monomial {m : ℕ} (hm : m < 256^39)
    (hs : ∀ i, digit m i ≠ 0 → Filtered I c (w i) (l i) (f i)) :
    Filtered I c (Weight.total w m 39) (Weight.total l m 39) (mono f m) := by
  rw [mono_eq_prod_lt _ hm]
  suffices ∀ j, Filtered I c (Weight.total w m j) (Weight.total l m j)
      (∏ i ∈ Finset.range j, f i ^ digit m i) from this 39
  intro j
  induction j with
  | zero =>
    rw [Finset.range_zero,Finset.prod_empty]
    exact constant (one_mem _)
  | succ j ih =>
    have ht : Filtered I c (w j * digit m j) (l j * digit m j) (f j ^ digit m j) := by
      by_cases h : digit m j = 0
      · rw [h,Nat.mul_zero,Nat.mul_zero,pow_zero]
        exact constant (one_mem _)
      exact (hs j h).pow _
    rw [Finset.prod_range_succ]
    exact ih.mul ht

private theorem eval_aux {p : CPoly} (hc : c ∈ I) (hp : fits w l n b p = true)
    (hs : ∀ t ∈ p, ∀ i, digit t.2 i ≠ 0 → Filtered I c (w i) (l i) (f i)) :
    Filtered I c n b (Cert.eval f p) := by
  induction p with
  | nil => exact ⟨0,zero_mem _, by simp⟩
  | cons t p ih =>
    change (Nat.blt t.2 (Nat.pow 256 39) && Nat.ble (Weight.total w t.2 39) n &&
      Nat.ble (Nat.add b (Weight.total w t.2 39)) (Nat.add (Weight.total l t.2 39) n)
      && fits w l n b p) = true at hp
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at hp
    have h₁ := monomial hp.1.1.1 (hs t List.mem_cons_self)
    have h₂ := ih hp.2 (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    have h₃ := (constant (c := c) (I := I) (intCast_mem A t.1)).mul h₁
    rw [Nat.zero_add,Nat.zero_add] at h₃
    rw [eval_cons]
    exact (h₃.raise hc hp.1.1.2 hp.1.2).add h₂

theorem eval {p : CPoly} {L : List ℕ} (hc : c ∈ I) (hp : fits w l n b p = true)
    (hl : suppOk L 39 (orAll p) = true)
    (hs : ∀ i ∈ L, Filtered I c (w i) (l i) (f i)) :
    Filtered I c n b (Cert.eval f p) :=
  eval_aux hc hp fun _ ht i hi => hs i
    (suppOk_spec hl i (ne_of_gt ((Nat.pos_of_ne_zero hi).trans_le (digit_le_orAll ht i))))

end Filtered

end

end QS.ParticularAlg.Fast.Branch
