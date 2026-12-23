module

public import QS.Lib.RankDiskChange
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Coefficients of degree at most two of the binary polynomials `QS.Pressure.Poly`.

`coeff P i j` for `i + j ≤ 2` is expressed through `constantCoeff` of iterated `du`, `dv`. The
product rules follow from the Leibniz rule. Together with the rules for `C`, `u`, `v`, `D`,
`degreePart` and `integralV` they compute the low coefficients of any recurrence expression by
`simp`. -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure MvPolynomial

noncomputable section

theorem cc_du (P : Poly) (m : Fin 2 →₀ ℕ) :
    (du P).coeff m = P.coeff (m + Finsupp.single 0 1) * ((m 0 : ℝ → ℝ) + 1) := by
  rw [du, coeff_pderiv]

theorem cc_dv (P : Poly) (m : Fin 2 →₀ ℕ) :
    (dv P).coeff m = P.coeff (m + Finsupp.single 1 1) * ((m 1 : ℝ → ℝ) + 1) := by
  rw [dv, coeff_pderiv]

theorem coeff00 (P : Poly) : coeff P 0 0 = constantCoeff P := by
  rw [coeff, constantCoeff_eq]; simp

theorem coeff10 (P : Poly) : coeff P 1 0 = constantCoeff (du P) := by
  rw [constantCoeff_eq, cc_du, coeff]; simp

theorem coeff01 (P : Poly) : coeff P 0 1 = constantCoeff (dv P) := by
  rw [constantCoeff_eq, cc_dv, coeff]; simp

theorem coeff20 (P : Poly) : 2 * coeff P 2 0 = constantCoeff (du (du P)) := by
  rw [constantCoeff_eq, cc_du, cc_du, coeff]
  simp only [zero_add, Finsupp.single_zero, add_zero, Finsupp.coe_zero,
    Pi.zero_apply, Nat.cast_zero, Finsupp.single_eq_same, Nat.cast_one]
  rw [← Finsupp.single_add, show (1 : ℕ) + 1 = 2 from rfl]
  ring

theorem coeff11 (P : Poly) : coeff P 1 1 = constantCoeff (du (dv P)) := by
  rw [constantCoeff_eq, cc_du, cc_dv, coeff]
  simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero,
    Finsupp.single_apply, one_ne_zero, if_false, mul_one]
  simp

theorem coeff02 (P : Poly) : 2 * coeff P 0 2 = constantCoeff (dv (dv P)) := by
  rw [constantCoeff_eq, cc_dv, cc_dv, coeff]
  simp only [zero_add, Finsupp.single_zero, Finsupp.coe_zero,
    Pi.zero_apply, Nat.cast_zero, Finsupp.single_eq_same, Nat.cast_one]
  rw [← Finsupp.single_add, show (1 : ℕ) + 1 = 2 from rfl]
  ring

theorem cancel_two {a b : ℝ → ℝ} (h : 2 * a = 2 * b) : a = b := by
  funext l
  have := congrFun h l
  simp only [Pi.mul_apply, Pi.ofNat_apply] at this
  linarith

/-! ### Product rules -/

theorem cf_mul_00 (P Q : Poly) : coeff (P * Q) 0 0 = coeff P 0 0 * coeff Q 0 0 := by
  rw [coeff00, coeff00, coeff00, map_mul]

theorem cf_mul_10 (P Q : Poly) :
    coeff (P * Q) 1 0 = coeff P 1 0 * coeff Q 0 0 + coeff P 0 0 * coeff Q 1 0 := by
  rw [coeff10, coeff10, coeff10, coeff00, coeff00, du_mul, map_add, map_mul, map_mul]

theorem cf_mul_01 (P Q : Poly) :
    coeff (P * Q) 0 1 = coeff P 0 1 * coeff Q 0 0 + coeff P 0 0 * coeff Q 0 1 := by
  rw [coeff01, coeff01, coeff01, coeff00, coeff00, dv_mul, map_add, map_mul, map_mul]

theorem cf_mul_20 (P Q : Poly) : coeff (P * Q) 2 0 =
    coeff P 2 0 * coeff Q 0 0 + coeff P 1 0 * coeff Q 1 0 + coeff P 0 0 * coeff Q 2 0 := by
  refine cancel_two ?_
  rw [coeff20, du_mul, du_add, du_mul, du_mul]
  simp only [map_add, map_mul]
  rw [← coeff20, ← coeff20, ← coeff10, ← coeff10, ← coeff00, ← coeff00]
  ring

theorem cf_mul_02 (P Q : Poly) : coeff (P * Q) 0 2 =
    coeff P 0 2 * coeff Q 0 0 + coeff P 0 1 * coeff Q 0 1 + coeff P 0 0 * coeff Q 0 2 := by
  refine cancel_two ?_
  rw [coeff02, dv_mul, dv_add, dv_mul, dv_mul]
  simp only [map_add, map_mul]
  rw [← coeff02, ← coeff02, ← coeff01, ← coeff01, ← coeff00, ← coeff00]
  ring

theorem cf_mul_11 (P Q : Poly) : coeff (P * Q) 1 1 =
    coeff P 1 1 * coeff Q 0 0 + coeff P 1 0 * coeff Q 0 1 + coeff P 0 1 * coeff Q 1 0 +
      coeff P 0 0 * coeff Q 1 1 := by
  rw [coeff11, dv_mul, du_add, du_mul, du_mul]
  simp only [map_add, map_mul]
  rw [← coeff11, ← coeff11, ← coeff10, ← coeff10, ← coeff01, ← coeff01, ← coeff00, ← coeff00]
  ring

/-! ### Linear rules and generators -/

theorem cf_add (P Q : Poly) (i j : ℕ) : coeff (P + Q) i j = coeff P i j + coeff Q i j := by
  simp only [coeff]; exact MvPolynomial.coeff_add _ _ _

theorem cf_sub (P Q : Poly) (i j : ℕ) : coeff (P - Q) i j = coeff P i j - coeff Q i j := by
  simp only [coeff]; rw [MvPolynomial.coeff_sub]

theorem cf_neg (P : Poly) (i j : ℕ) : coeff (-P) i j = -coeff P i j := by
  simp only [coeff]; rw [MvPolynomial.coeff_neg]

theorem single_add_single_eq_zero_iff (i j : ℕ) :
    Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j = 0 ↔ i = 0 ∧ j = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h
    have h1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) h
    simp at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; simp

theorem cf_C (c : ℝ → ℝ) (i j : ℕ) : coeff (C c) i j = if i = 0 ∧ j = 0 then c else 0 := by
  classical
  rw [coeff, MvPolynomial.coeff_C]
  simp only [eq_comm (a := (0 : Fin 2 →₀ ℕ)), single_add_single_eq_zero_iff]

theorem cf_axial (c : ℝ → ℝ) (i j : ℕ) :
    coeff (axial c) i j = if i = 0 ∧ j = 0 then c else 0 := cf_C c i j

theorem cf_scalar (r : ℝ) (i j : ℕ) :
    coeff (scalar r) i j = if i = 0 ∧ j = 0 then (fun _ : ℝ => r) else 0 := cf_C _ i j

theorem cf_one (i j : ℕ) : coeff (1 : Poly) i j = if i = 0 ∧ j = 0 then (1 : ℝ → ℝ) else 0 := by
  rw [← C_1]; exact cf_C 1 i j

theorem cf_zero (i j : ℕ) : coeff (0 : Poly) i j = 0 := by
  simp [coeff]

theorem cf_X (k : Fin 2) (i j : ℕ) :
    coeff (X k : Poly) i j = if Finsupp.single k 1 = Finsupp.single 0 i + Finsupp.single 1 j
      then (1 : ℝ → ℝ) else 0 := by
  classical
  rw [coeff, coeff_X']

theorem cf_u (i j : ℕ) : coeff u i j = if i = 1 ∧ j = 0 then (1 : ℝ → ℝ) else 0 := by
  classical
  rw [u, cf_X]
  congr 1
  apply propext
  constructor
  · intro h
    have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h
    have h1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) h
    simp at h0 h1
    exact ⟨h0.symm, h1.symm⟩
  · rintro ⟨rfl, rfl⟩; simp

theorem cf_v (i j : ℕ) : coeff v i j = if i = 0 ∧ j = 1 then (1 : ℝ → ℝ) else 0 := by
  classical
  rw [v, cf_X]
  congr 1
  apply propext
  constructor
  · intro h
    have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h
    have h1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) h
    simp at h0 h1
    exact ⟨h0.symm, h1.symm⟩
  · rintro ⟨rfl, rfl⟩; simp

theorem cf_D (P : Poly) (i j : ℕ) : coeff (D P) i j = deriv (coeff P i j) := coeff_D P _

theorem cf_degreePart (P : Poly) (m i j : ℕ) :
    coeff (degreePart P m) i j = if i + j = m then coeff P i j else 0 := by
  rw [coeff, degreePart, coeff_homogeneousComponent, degree_single_add_single]; rfl

theorem cf_integralV_zero (P : Poly) (i : ℕ) : coeff (integralV P) i 0 = 0 :=
  coeff_integralV_of_zero (by simp)

theorem cf_integralV_succ (P : Poly) (i j : ℕ) :
    coeff (integralV P) i (j + 1) = fun l => coeff P i j l / ((j : ℝ) + 1) := by
  classical
  rw [coeff, coeff_integralV]
  rw [Finset.sum_eq_single (Finsupp.single 0 i + Finsupp.single 1 j)]
  · rw [if_pos (by rw [add_assoc, Finsupp.single_add])]
    funext l
    simp [coeff]
  · intro x _ hx
    rw [if_neg]
    intro h
    apply hx
    ext a
    have := congrArg (fun g : Fin 2 →₀ ℕ => g a) h
    fin_cases a <;> simp at this ⊢ <;> omega
  · intro hx
    rw [if_pos (by rw [add_assoc, Finsupp.single_add])]
    funext l
    simp [coeff, notMem_support_iff.mp hx]

theorem const_zero_fun : (fun _ : ℝ => (0 : ℝ)) = 0 := rfl

theorem const_one_fun : (fun _ : ℝ => (1 : ℝ)) = 1 := rfl

theorem deriv_one_fun : deriv (1 : ℝ → ℝ) = 0 := by
  funext x; exact deriv_const x 1

theorem deriv_zero_fun : deriv (0 : ℝ → ℝ) = 0 := by
  funext x; exact deriv_const x 0

theorem cf_natCast (n : ℕ) (i j : ℕ) :
    coeff (n : Poly) i j = if i = 0 ∧ j = 0 then (n : ℝ → ℝ) else 0 := by
  rw [← map_natCast (C : (ℝ → ℝ) →+* Poly) n]; exact cf_C _ i j

theorem cf_ofNat (n : ℕ) [n.AtLeastTwo] (i j : ℕ) :
    coeff (OfNat.ofNat n : Poly) i j = if i = 0 ∧ j = 0 then (OfNat.ofNat n : ℝ → ℝ) else 0 := by
  rw [← map_ofNat (C : (ℝ → ℝ) →+* Poly) n]; exact cf_C _ i j

theorem finsupp_fin2 (e : Fin 2 →₀ ℕ) : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
  ext a; fin_cases a <;> simp

theorem coeff_monomial_mul (c : ℝ → ℝ) (s e : Fin 2 →₀ ℕ) :
    (C c * monomial s (1 : ℝ → ℝ)).coeff e = if s = e then c else 0 := by
  classical
  rw [C_mul_monomial, mul_one, coeff_monomial]

theorem fin2_ext_iff (s t : Fin 2 →₀ ℕ) : s = t ↔ s 0 = t 0 ∧ s 1 = t 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext a; fin_cases a <;> assumption

/-- The coefficient rules for `simp`. -/
theorem cf_du_10 (P : Poly) : coeff (du P) 0 0 = coeff P 1 0 := by
  rw [coeff10, coeff00]

theorem cf_dv_01 (P : Poly) : coeff (dv P) 0 0 = coeff P 0 1 := by
  rw [coeff01, coeff00]

end

end QS.RankDisk
