module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Maximal

/-! Selecting a component through a boundary branch. No hypothesis of
normality or analytic irreducibility is imposed on the completion. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : Ideal A}

omit [Algebra ℂ A] in
/-- Local annihilation at a minimal prime. -/
theorem killed (hp : P ∈ minimalPrimes A) {x : A} (hx : x ∈ P) :
    ∃ n : ℕ, ∃ y ∉ P, x^n*y = 0 := by
  let S : Submonoid A := {
    carrier := {t | ∃ n : ℕ, ∃ y ∉ P, x^n*y = t}
    one_mem' := ⟨0, 1, hp.isPrime.one_notMem, by simp⟩
    mul_mem' := by
      rintro a b ⟨i,y,hy,rfl⟩ ⟨j,z,hz,rfl⟩
      exact ⟨i+j,y*z,hp.isPrime.mul_notMem hy hz, by rw [pow_add, mul_mul_mul_comm]⟩ }
  by_contra h
  have hd : Disjoint ((⊥ : Ideal A) : Set A) S := by
    apply Set.disjoint_left.mpr
    rintro t ht
    have he : t = 0 := ht
    subst t
    exact h
  obtain ⟨Q,hQ,_,he⟩ := Ideal.exists_le_prime_disjoint ⊥ S hd
  have hle : Q ≤ P := by
    intro y hy
    by_contra hn
    exact Set.disjoint_left.mp he hy ⟨0,y,hn,by simp⟩
  exact Set.disjoint_left.mp he (hp.2 ⟨hQ,bot_le⟩ hle hx)
    ⟨1,1,hp.isPrime.one_notMem,by simp⟩

/-- Differentiating an annihilation and clearing its second term
reduces the exponent unless the prime contains the derivative. -/
theorem stable_prime (hp : P ∈ minimalPrimes A) (D : Derivation ℂ A A)
    {x : A} (hx : x ∈ P) : D x ∈ P := by
  obtain ⟨n,y,hy,he⟩ := killed hp hx
  induction n generalizing y with
  | zero =>
    rw [pow_zero, one_mul] at he
    exact (hy (he.symm ▸ P.zero_mem)).elim
  | succ n ih =>
    by_contra hn
    have hd := congrArg D he
    rw [D.leibniz, D.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_zero,
      Nat.add_sub_cancel] at hd
    have hh := congrArg (· * y) hd
    rw [add_mul, mul_right_comm (x^(n+1)), he, zero_mul, zero_add] at hh
    have hne : ((n+1:ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have he' : ((n+1:ℕ) : ℂ) • (x^n * (y * D x * y)) = 0 := by
      rw [Nat.cast_smul_eq_nsmul]
      simpa only [mul_smul_comm, smul_mul_assoc, mul_assoc, mul_left_comm, mul_comm, zero_mul, mul_zero] using hh
    exact hn (ih _ (hp.isPrime.mul_notMem (hp.isPrime.mul_notMem hy hn) hy)
      ((smul_eq_zero.mp he').resolve_left hne))

omit [Algebra ℂ A] in
theorem prime_over_section {u z : A} (hu : ∀ n : ℕ, ¬ z ∣ u^n)
    (hz : ∀ a : A, z*a = 0 → a = 0) :
    ∃ P Q : Ideal A, P ∈ minimalPrimes A ∧ Q.IsPrime ∧ P ≤ Q ∧ z ∉ P ∧ z ∈ Q ∧ u ∉ Q := by
  have hd : Disjoint ((Ideal.span {z} : Ideal A) : Set A) (Submonoid.powers u) := by
    apply Set.disjoint_right.mpr
    rintro _ ⟨n,rfl⟩ he
    exact hu n (Ideal.mem_span_singleton.mp he)
  obtain ⟨Q,hQ,hzQ,huQ⟩ := Ideal.exists_le_prime_disjoint _ _ hd
  obtain ⟨P,hP,hPQ⟩ := Ideal.exists_minimalPrimes_le (show (⊥ : Ideal A) ≤ Q from bot_le)
  refine ⟨P,Q,hP,hQ,hPQ,?_,hzQ (Ideal.subset_span (Set.mem_singleton _)),
    Set.disjoint_right.mp huQ (Submonoid.mem_powers u)⟩
  intro hm
  obtain ⟨n,y,hy,he⟩ := killed hP hm
  have e : y = 0 := by
    clear hy
    induction n with
    | zero => simpa using he
    | succ n ih =>
      rw [pow_succ', mul_assoc] at he
      exact ih (hz _ he)
  exact hy (e.symm ▸ P.zero_mem)

end

end QS.ParticularAlg.Fast.Branch
