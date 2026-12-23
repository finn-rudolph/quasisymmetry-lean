module

public import QS.Proofs.FifthColumns
public import QS.Lib.RankDiskReconstructInduction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Taking a binary homogeneous part as an ordinary polynomial, u=1, v=X.
The convolution, Euler multiplier and degree bounds here do not depend on
a conic, on a choice of basis for k or on any coefficient table. -/

@[expose] public section

namespace QS.Fifth

open Pressure RankDisk DiskRows Polynomial

noncomputable section

/-- At fixed total disk degree m the v exponent determines the u exponent. -/
def part (l : ℝ) (m : ℕ) (P : Poly) : ℝ[X] :=
  ∑ i ∈ Finset.range (m+1), monomial i (Pressure.coeff P (m-i) i l)

variable (l : ℝ) (m : ℕ) (P Q : Poly)

theorem part_coeff (i : ℕ) :
    (part l m P).coeff i = if i ≤ m then Pressure.coeff P (m-i) i l else 0 := by
  simp only [part, finsetSum_coeff, coeff_monomial]
  by_cases hi : i ≤ m
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
    · simp [hi]
    · intro j _ hj
      simp [Ne.symm hj]
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    have h : j ≠ i := by omega
    simp [Ne.symm h]

theorem part_at {i : ℕ} (hi : i ≤ m) :
    (part l m P).coeff i = Pressure.coeff P (m-i) i l := by
  rw [part_coeff, ite_eq_left hi]

theorem part_add : part l m (P+Q) = part l m P + part l m Q := by
  ext i
  by_cases h : i ≤ m <;> simp [part_coeff, h, cf_add]

theorem part_sub : part l m (P-Q) = part l m P - part l m Q := by
  ext i
  by_cases h : i ≤ m <;> simp [part_coeff, h, cf_sub]

theorem part_euler : part l m (RankDisk.euler P) = m * part l m P := by
  ext i
  rw [Polynomial.coeff_natCast_mul]
  by_cases h : i ≤ m
  · rw [part_at _ _ _ h, part_at _ _ _ h, cf_euler, Pi.mul_apply, Nat.sub_add_cancel h]
  · simp [part_coeff, h]

theorem part_zero : part l 0 P = C (Pressure.coeff P 0 0 l) := by
  simp [part, monomial_zero_left]

private theorem exps (e : Fin 2 →₀ ℕ) (i j : ℕ) :
    (e = Finsupp.single 0 i + Finsupp.single 1 j) ↔ e 0 = i ∧ e 1 = j := by
  constructor
  · intro h
    simp [h]
  · rintro ⟨h0,h1⟩
    ext a
    fin_cases a <;> simp [h0,h1]

private theorem part_monomial (e : Fin 2 →₀ ℕ) (a : ℝ → ℝ) :
    part l m (MvPolynomial.monomial e a) =
      if e 0+e 1=m then monomial (e 1) (a l) else 0 := by
  ext i
  rw [part_coeff, Pressure.coeff, MvPolynomial.coeff_monomial]
  simp only [exps]
  by_cases he : e 0+e 1=m
  · rw [ite_eq_left he]
    by_cases hi : e 1=i
    · have h₁ : i≤m := by omega
      have h₂ : e 0=m-i := by omega
      simp [hi,h₁,h₂]
    · simp [hi, Ne.symm hi]
  · by_cases hi : i ≤ m
    · have h : ¬(e 0=m-i ∧ e 1=i) := by omega
      simp [he,hi,h]
    · simp [he,hi]

theorem part_mul : part l m (P*Q) =
    ∑ i ∈ Finset.range (m+1), part l i P * part l (m-i) Q := by
  induction P using MvPolynomial.induction_on' with
  | add P R ih ih' =>
    simp only [add_mul, part_add, ih, ih', Finset.sum_add_distrib]
  | monomial e a =>
    induction Q using MvPolynomial.induction_on' with
    | add Q R ih ih' =>
      simp only [mul_add, part_add, ih, ih', Finset.sum_add_distrib]
    | monomial f b =>
      rw [MvPolynomial.monomial_mul_monomial]
      simp only [part_monomial, Finsupp.add_apply, Pi.mul_apply]
      by_cases h : e 0 + e 1 + (f 0 + f 1) = m
      · rw [Finset.sum_eq_single_of_mem (e 0+e 1) (Finset.mem_range.mpr (by omega))]
        · have h₁ : e 0 + f 0 + (e 1 + f 1) = m := by omega
          have h₂ : f 0 + f 1 = m - (e 0 + e 1) := by omega
          simp only [h₁, h₂, ↓reduceIte, Polynomial.monomial_mul_monomial]
        · intro i _ hi
          rw [ite_eq_right (Ne.symm hi), zero_mul]
      · have h₁ : e 0 + f 0 + (e 1 + f 1) ≠ m := by omega
        simp only [h₁, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        by_cases h' : e 0+e 1=i
        · rw [ite_eq_right (show f 0+f 1≠m-i by omega), mul_zero]
        · rw [ite_eq_right h', zero_mul]

theorem cf_above {r i j : ℕ} (h : LowDeg r P) (hij : r < i+j) :
    Pressure.coeff P i j = 0 := by
  apply h
  simpa only [map_add, Finsupp.degree_single] using hij

theorem part_vanish (h : ∀ i j, i+j=m → Pressure.coeff P i j = 0) : part l m P = 0 := by
  ext i
  by_cases hi : i≤m
  · rw [part_at _ _ _ hi, h _ _ (by omega), Pi.zero_apply, coeff_zero]
  · simp [part_coeff,hi]

theorem high_parts (h : LowDeg 4 P) :
    part l 5 P = 0 ∧ part l 4 (du P) = 0 ∧ part l 4 (dv P) = 0 := by
  refine ⟨part_vanish _ _ _ (fun i j he => cf_above P h (by omega)), ?_, ?_⟩
  · apply part_vanish
    intro i j he
    rw [cf_du, cf_above P h (by omega), mul_zero]
  · apply part_vanish
    intro i j he
    rw [cf_dv, cf_above P h (by omega), mul_zero]

variable (d : PressureData)

theorem Xl_above (d : PressureData) (i j : ℕ) (h : i+j=5) :
    Pressure.coeff (Xl d (shape d 4)).N i j = 0 ∧
    Pressure.coeff (Xl d (shape d 4)).L i j = 0 ∧
    Pressure.coeff (Xl d (shape d 4)).T i j = 0 := by
  have hn := cf_above _ (shape_NT d 3).1 (i := i) (j := j) (by omega)
  have ht := cf_above _ (shape_NT d 3).2 (i := i) (j := j) (by omega)
  have hl := cf_above _ (shape_bounds d 3).2 (i := i) (j := j) (by omega)
  have h0 : ¬ (i=0 ∧ j=0) := by omega
  simp only [Xl, cf_add, cf_sub, cf_D, cf_one, cf_axial_mul, hn, ht, hl, h0, ↓reduceIte]
  simp

theorem Xl_center (d : PressureData) :
    Pressure.coeff (Xl d (shape d 4)).N 0 0 = 0 ∧
    Pressure.coeff (Xl d (shape d 4)).L 0 0 = 0 ∧
    Pressure.coeff (Xl d (shape d 4)).T 0 0 = 1 := by
  have h := (shape_bounds d 3).1
  have hn : Pressure.coeff (shape d 4).N 0 0 = 0 := by
    rw [cf_eq_of_highOrder h.N (by decide), leading, cf_axial_mul, cf_u]
    simp
  have hl : Pressure.coeff (shape d 4).L 0 0 = 0 := by
    rw [cf_eq_of_highOrder h.L (by decide), leading, cf_axial_mul, cf_add, cf_axial_mul, cf_u, cf_v]
    simp
  have ht : Pressure.coeff (shape d 4).T 0 0 = 0 := by
    rw [cf_eq_of_highOrder h.T (by decide)]
    exact cf_zero _ _
  simp [Xl, cf_add, cf_sub, cf_one, cf_D, cf_axial_mul, hn, hl, ht]

end

end QS.Fifth
