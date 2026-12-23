module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import QS.Lib.ClockProfileColumn
import QS.Lib.ClockProfileDegree

/-! The two eliminations for the mixed pole test. First remove a common
factor from the top column of a transposed Sylvester matrix over R[D].
The new determinant vanishes at every joint zero, even over a root of
that factor. Then rule out a common zero of two such determinants by
reduction, preserving the degree of just the first one. -/

public section
namespace QS.ClockProfile.Sylvester
open Polynomial Matrix

variable {R S K : Type} [CommRing R] [CommRing S] [Field K] {m n t u N : ℕ}

private theorem weight_sum (m n t u : ℕ) :
    (∑ i : Fin (m+n), i.addCases (fun j => u + j.val) (fun j => t + j.val)) + m*n =
      m*u + n*t + ∑ j : Fin (m+n), j.val := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add (fun j : Fin (m+n) => j.val)]
  simp only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [mul_comm n m]
  omega

private theorem entry_bound (p : R[X][X]) (ht : m ≤ t)
    (hp : ∀ i, (p.coeff i).natDegree ≤ t - i) (i j : ℕ) :
    let a := if j ∈ Set.Icc i (i + m) then p.coeff (j - i) else 0
    a ≠ 0 → a.natDegree + j ≤ t + i := by
  dsimp only
  simp only [Set.mem_Icc]
  split
  · have := hp (j-i)
    omega
  · exact fun h => (h rfl).elim

/-- Weight a shifted row by total degree plus shift, and a column by
its exponent. In each determinant product the indices used in the
two input polynomials therefore sum to m*n. -/
theorem resultant_bound (f g : R[X][X]) (ht : m ≤ t) (hu : n ≤ u)
    (hf : ∀ i, (f.coeff i).natDegree ≤ t - i) (hg : ∀ i, (g.coeff i).natDegree ≤ u - i)
    (hN : m*u + n*t ≤ N + m*n) : (f.resultant g m n).natDegree ≤ N := by
  rw [resultant, ← det_transpose]
  apply weighted _ (fun i => i.addCases (fun j => u+j.val) (fun j => t+j.val)) Fin.val
  · intro i j
    induction i using Fin.addCases with
    | left i =>
      simp only [transpose_apply, sylvester, of_apply, Fin.addCases_left]
      exact entry_bound g hu hg i j
    | right i =>
      simp only [transpose_apply, sylvester, of_apply, Fin.addCases_right]
      exact entry_bound f ht hf i j
  · have := weight_sum m n t u
    omega

private theorem shifted_zero (p : R[X]) (hp : p.natDegree ≤ m) (φ : R →+* K)
    (x : K) (h : p.eval₂ φ x = 0) (i : ℕ) (hi : i + m < N) :
    (∑ j : Fin N, φ (if j.val ∈ Set.Icc i (i+m) then p.coeff (j.val-i) else 0) *
      x ^ j.val) = 0 := by
  have hd : (p * X ^ i).natDegree < N := by
    apply natDegree_mul_le.trans_lt
    have := natDegree_X_pow_le (R := R) i
    omega
  have he : (p * X ^ i).eval₂ φ x = 0 := by rw [eval₂_mul, h, zero_mul]
  rw [eval₂_eq_sum_range' φ hd, ← Fin.sum_univ_eq_sum_range] at he
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro j _
  simp only [coeff_mul_X_pow', Set.mem_Icc]
  split_ifs <;> try rfl
  · omega
  · rw [coeff_eq_zero_of_natDegree_lt (p := p) (by omega)]

private theorem sylvester_zero (f g : R[X]) (hf : f.natDegree ≤ m)
    (hg : g.natDegree ≤ n) (φ : R →+* K) (x : K) (hfx : f.eval₂ φ x = 0)
    (hgx : g.eval₂ φ x = 0) :
    ((sylvester f g m n)ᵀ.map φ).mulVec (fun j => x ^ j.val) = 0 := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    simp only [mulVec, dotProduct, map_apply, transpose_apply, sylvester, of_apply,
      Fin.addCases_left, Pi.zero_apply]
    exact shifted_zero g hg φ x hgx i (by omega)
  | right i =>
    simp only [mulVec, dotProduct, map_apply, transpose_apply, sylvester, of_apply,
      Fin.addCases_right, Pi.zero_apply]
    exact shifted_zero f hf φ x hfx i (by omega)

private theorem last_entry (p : R[X]) (b : R) (h : b ∣ p.coeff m)
    (i j : ℕ) (hi : i + m ≤ j) :
    b ∣ if j ∈ Set.Icc i (i+m) then p.coeff (j-i) else 0 := by
  simp only [Set.mem_Icc]
  split
  · rw [show j-i = m by omega]
    exact h
  · exact dvd_zero _

/-- A factor in one column of A moves to the same coordinate of a
kernel vector, including under maps killing the factor. -/
private theorem divide_column {ι : Type} [DecidableEq ι] [Fintype ι]
    (A : Matrix ι ι R) (j : ι) (b : R) (h : ∀ i, b ∣ A i j) :
    ∃ B : Matrix ι ι R, A.det = b * B.det ∧
      ∀ φ : R →+* K, ∀ v : ι → K, (A.map φ).mulVec v = 0 →
        ∀ k, k ≠ j → v k = 1 → φ B.det = 0 := by
  choose q hq using h
  let B := A.updateCol j q
  have col (i k) : A i k = B i k * (if k = j then b else 1) := by
    by_cases hk : k = j
    · subst k
      simp only [B, updateCol_self, ite_true, mul_comm (q i), hq]
    · simp [B, hk]
  refine ⟨B, ?_, ?_⟩
  · let d := fun k => if k = j then b else 1
    have eq : A = Matrix.of (fun i k => d k * B i k) := by
      ext i k
      rw [of_apply, mul_comm, col]
    calc
      A.det = (Matrix.of fun i k => d k * B i k).det := congrArg det eq
      _ = b * B.det := by rw [det_mul_row]; simp [d]
  · intro φ v hv k hk h1
    have hm := moveColumn (A.map φ) (B.map φ) v j (φ b) (by
      intro i l
      rw [map_apply, map_apply, col, map_mul, apply_ite φ, map_one]) hv
    rw [φ.map_det]
    by_contra hn
    have he := congrFun (eq_zero_of_mulVec_eq_zero hn hm) k
    simp [hk,h1] at he

/-- Obtain a polynomial quotient before specialization. Its degree
bound uses the exact degree of b, and the vanishing conclusion needs
no condition on the value of b. -/
theorem project [IsDomain R] (f g : R[X][X]) (b : R[X]) (hb : b.natDegree = 2)
    (hmn : 1 < m+n) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (df : b ∣ f.coeff m) (dg : b ∣ g.coeff n)
    (hN : (f.resultant g m n).natDegree ≤ N+2) :
    ∃ P : R[X], f.resultant g m n = b * P ∧ P.natDegree ≤ N ∧
      ∀ (φ : R[X] →+* K) (x : K), f.eval₂ φ x = 0 → g.eval₂ φ x = 0 → φ P = 0 := by
  let j : Fin (m+n) := ⟨m+n-1, by omega⟩
  let k : Fin (m+n) := ⟨0, by omega⟩
  have top (i) : b ∣ (sylvester f g m n)ᵀ i j := by
    induction i using Fin.addCases with
    | left i =>
      simp only [transpose_apply, sylvester, of_apply, Fin.addCases_left]
      exact last_entry g b dg i j (by dsimp [j]; omega)
    | right i =>
      simp only [transpose_apply, sylvester, of_apply, Fin.addCases_right]
      exact last_entry f b df i j (by dsimp [j]; omega)
  obtain ⟨B, he, hv⟩ := divide_column (K := K) _ j b top
  rw [det_transpose, ← resultant] at he
  refine ⟨B.det, he, ?_, fun φ x hfx hgx =>
    hv φ _ (sylvester_zero _ _ hf hg φ x hfx hgx) k
      (Fin.ne_of_val_ne (by dsimp [j,k]; omega)) (pow_zero _)⟩
  by_cases h : B.det = 0
  · simp [h]
  have hb' : b ≠ 0 := by intro e; simp [e] at hb
  rw [he, natDegree_mul hb' h] at hN
  omega

/-- Cancel the common factor only in the polynomial ring of the
residue field. Monicity ensures that the factor survives reduction. -/
theorem reduced_quotient [IsDomain S] (ρ : R →+* S) (f g : R[X][X]) (b P : R[X])
    (p : S[X]) (hb : b.Monic) (he : f.resultant g m n = b * P)
    (hp : (f.map (mapRingHom ρ)).resultant (g.map (mapRingHom ρ)) m n = b.map ρ * p) :
    P.map ρ = p := by
  apply mul_left_cancel₀ (hb.map ρ).ne_zero
  rw [← hp, resultant_map_map, he, map_mul]
  rfl

/-- Only the first degree needs to survive reduction. Padding the
second block multiplies the reduced resultant by a power of the
first leading coefficient, which is nonzero. -/
theorem lift [IsDomain S] (φ : R →+* K) (hφ : Function.Injective φ)
    (ρ : R →+* S) (P Q : R[X]) (x : K) (hp : P.natDegree ≤ N) (hn : N ≠ 0)
    (hd : (P.map ρ).natDegree = N) (hc : IsCoprime (P.map ρ) (Q.map ρ))
    (hP : P.eval₂ φ x = 0) (hQ : Q.eval₂ φ x = 0) : False := by
  have hne : P.map ρ ≠ 0 := by
    intro he
    exact hn (hd.symm.trans (he ▸ natDegree_zero))
  have hr : (P.map ρ).resultant (Q.map ρ) N Q.natDegree ≠ 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (p := Q) (f := ρ))
    rw [← hd, hk, resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree]
    exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hne))
      (resultant_ne_zero _ _ hc)
  obtain ⟨A, B, _, _, h⟩ := exists_mul_add_mul_eq_C_resultant P Q hp le_rfl (.inl hn)
  have he := congrArg (eval₂ φ x) h
  rw [eval₂_add, eval₂_mul, eval₂_mul, hP, hQ, zero_mul, zero_mul,
    zero_add, eval₂_C] at he
  have hz : P.resultant Q N Q.natDegree = 0 := hφ (he.symm.trans (map_zero φ).symm)
  exact hr (by rw [resultant_map_map, hz, map_zero])

end QS.ClockProfile.Sylvester
