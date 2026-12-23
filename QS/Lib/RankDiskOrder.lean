module

public import QS.Defs.DiskPolynomial
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finsupp.Weight
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Ring

/-! Orders of the binary polynomials `QS.Pressure.Poly` with function coefficients.

`HighOrder k P`: every coefficient of total degree below `k` vanishes. `LowDeg k P`: every
coefficient of total degree above `k` vanishes. Both are closed under the ring operations, and
behave as expected under `du`, `dv`, `D`, `integralV` and `degreePart`. Used for the free
identities of `RankOneDisk`. -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure MvPolynomial

/-- Every coefficient of total degree below `k` vanishes. -/
def HighOrder (k : ℕ) (P : Poly) : Prop :=
  ∀ e : Fin 2 →₀ ℕ, e.degree < k → P.coeff e = 0

/-- Every coefficient of total degree above `k` vanishes. -/
def LowDeg (k : ℕ) (P : Poly) : Prop :=
  ∀ e : Fin 2 →₀ ℕ, k < e.degree → P.coeff e = 0

namespace HighOrder

variable {a b k : ℕ} {P Q : Poly}

theorem zero (k : ℕ) : HighOrder k 0 := fun e _ => by simp

theorem zero_left (P : Poly) : HighOrder 0 P := fun _ he => absurd he (Nat.not_lt_zero _)

theorem of_le (h : a ≤ b) (hP : HighOrder b P) : HighOrder a P :=
  fun e he => hP e (lt_of_lt_of_le he h)

theorem add (hP : HighOrder k P) (hQ : HighOrder k Q) : HighOrder k (P + Q) := fun e he => by
  rw [MvPolynomial.coeff_add, hP e he, hQ e he, add_zero]

theorem neg (hP : HighOrder k P) : HighOrder k (-P) := fun e he => by
  rw [coeff_neg, hP e he, neg_zero]

theorem sub (hP : HighOrder k P) (hQ : HighOrder k Q) : HighOrder k (P - Q) := fun e he => by
  rw [coeff_sub, hP e he, hQ e he, sub_zero]

theorem mul (hP : HighOrder a P) (hQ : HighOrder b Q) : HighOrder (a + b) (P * Q) := by
  classical
  intro e he
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  have hd : x.1.degree + x.2.degree = e.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hP _ h1, zero_mul]
  · rw [hQ _ (by omega), mul_zero]

theorem mul_left (Q : Poly) (hP : HighOrder k P) : HighOrder k (Q * P) := by
  simpa using (zero_left Q).mul hP

theorem mul_right (Q : Poly) (hP : HighOrder k P) : HighOrder k (P * Q) := by
  simpa using hP.mul (zero_left Q)

theorem mul_of_le (hP : HighOrder a P) (hQ : HighOrder b Q) (h : k ≤ a + b) :
    HighOrder k (P * Q) :=
  (hP.mul hQ).of_le h

theorem pow (hP : HighOrder a P) : ∀ n : ℕ, HighOrder (n * a) (P ^ n)
  | 0 => by simpa using zero_left 1
  | n + 1 => by
    rw [pow_succ]
    have := (pow hP n).mul hP
    rwa [show n * a + a = (n + 1) * a by ring] at this

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Poly} (h : ∀ i ∈ s, HighOrder k (f i)) :
    HighOrder k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero k
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end HighOrder

theorem highOrder_X (i : Fin 2) : HighOrder 1 (X i : Poly) := by
  classical
  intro e he
  have : e = 0 := (Finsupp.degree_eq_zero_iff e).mp (by omega)
  rw [this, coeff_X']
  simp

theorem highOrder_u : HighOrder 1 u := highOrder_X 0

theorem highOrder_v : HighOrder 1 v := highOrder_X 1

theorem highOrder_u_pow (n : ℕ) : HighOrder n (u ^ n) := by
  simpa using highOrder_u.pow n

theorem highOrder_du {k : ℕ} {P : Poly} (hP : HighOrder (k + 1) P) : HighOrder k (du P) := by
  classical
  intro e he
  rw [du, coeff_pderiv, hP _ (by rw [map_add, Finsupp.degree_single]; omega), zero_mul]

theorem highOrder_dv {k : ℕ} {P : Poly} (hP : HighOrder (k + 1) P) : HighOrder k (dv P) := by
  classical
  intro e he
  rw [dv, coeff_pderiv, hP _ (by rw [map_add, Finsupp.degree_single]; omega), zero_mul]

theorem coeff_D (P : Poly) (e : Fin 2 →₀ ℕ) : (D P).coeff e = deriv (P.coeff e) := by
  classical
  unfold D
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h]
    exact (deriv_const' (0 : ℝ)).symm

/-- `D` of a polynomial whose low coefficients are constant functions has high order. -/
theorem highOrder_D_of_const {k : ℕ} {P : Poly}
    (hP : ∀ e : Fin 2 →₀ ℕ, e.degree < k → ∃ c : ℝ, P.coeff e = fun _ => c) :
    HighOrder k (D P) := fun e he => by
  obtain ⟨c, hc⟩ := hP e he
  rw [coeff_D, hc]
  exact deriv_const' c

/-- `D` is additive on polynomials without common monomials. -/
theorem D_add_of_disjoint {P Q : Poly}
    (h : ∀ e : Fin 2 →₀ ℕ, P.coeff e = 0 ∨ Q.coeff e = 0) : D (P + Q) = D P + D Q := by
  ext e : 1
  rw [MvPolynomial.coeff_add, coeff_D, coeff_D, coeff_D, MvPolynomial.coeff_add]
  rcases h e with h | h <;> rw [h]
  · rw [zero_add, show deriv (0 : ℝ → ℝ) = 0 from deriv_const' (0 : ℝ), zero_add]
  · rw [add_zero, show deriv (0 : ℝ → ℝ) = 0 from deriv_const' (0 : ℝ), add_zero]

theorem coeff_integralV (P : Poly) (e : Fin 2 →₀ ℕ) :
    (integralV P).coeff e = ∑ x ∈ P.support,
      if x + Finsupp.single 1 1 = e then (fun l => P.coeff x l / ((x 1 : ℝ) + 1)) else 0 := by
  classical
  unfold integralV
  rw [coeff_sum]
  simp only [coeff_monomial]

theorem highOrder_integralV {k : ℕ} {P : Poly} (hP : HighOrder k P) :
    HighOrder (k + 1) (integralV P) := by
  classical
  intro e he
  rw [coeff_integralV]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with h
  · have hx : x.degree < k := by
      have := congrArg Finsupp.degree h
      rw [map_add, Finsupp.degree_single] at this
      omega
    funext l
    simp [hP x hx]
  · rfl

theorem lowDeg_integralV {k : ℕ} {P : Poly} (hP : LowDeg k P) :
    LowDeg (k + 1) (integralV P) := by
  classical
  intro e he
  rw [coeff_integralV]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with h
  · have hx : k < x.degree := by
      have := congrArg Finsupp.degree h
      rw [map_add, Finsupp.degree_single] at this
      omega
    funext l
    simp [hP x hx]
  · rfl

/-- The `z` primitive has no pure `x` monomials. -/
theorem coeff_integralV_of_zero {P : Poly} {e : Fin 2 →₀ ℕ} (he : e 1 = 0) :
    (integralV P).coeff e = 0 := by
  classical
  rw [coeff_integralV]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [if_neg]
  intro h
  have := congrArg (fun g : Fin 2 →₀ ℕ => g 1) h
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
  omega

theorem highOrder_degreePart (P : Poly) (m : ℕ) : HighOrder m (degreePart P m) := fun e he => by
  rw [degreePart, coeff_homogeneousComponent, if_neg (ne_of_lt he)]

theorem lowDeg_degreePart (P : Poly) (m : ℕ) : LowDeg m (degreePart P m) := fun e he => by
  rw [degreePart, coeff_homogeneousComponent, if_neg (ne_of_gt he)]

namespace LowDeg

variable {a b k : ℕ} {P Q : Poly}

theorem zero (k : ℕ) : LowDeg k 0 := fun e _ => by simp

theorem mono (h : a ≤ b) (hP : LowDeg a P) : LowDeg b P := fun e he => hP e (by omega)

theorem add (hP : LowDeg k P) (hQ : LowDeg k Q) : LowDeg k (P + Q) := fun e he => by
  rw [MvPolynomial.coeff_add, hP e he, hQ e he, add_zero]

theorem sub (hP : LowDeg k P) (hQ : LowDeg k Q) : LowDeg k (P - Q) := fun e he => by
  rw [coeff_sub, hP e he, hQ e he, sub_zero]

theorem C_mul (c : ℝ → ℝ) (hP : LowDeg k P) : LowDeg k (C c * P) := fun e he => by
  rw [coeff_C_mul, hP e he, mul_zero]

end LowDeg

theorem lowDeg_C_mul_X_pow (c : ℝ → ℝ) (i : Fin 2) (n : ℕ) :
    LowDeg n (C c * (X i : Poly) ^ n) := by
  classical
  intro e he
  rw [X_pow_eq_monomial, C_mul_monomial, coeff_monomial, if_neg]
  rintro rfl
  simp at he

theorem lowDeg_X (i : Fin 2) : LowDeg 1 (X i : Poly) := by
  simpa using lowDeg_C_mul_X_pow 1 i 1

/-- Coefficients below the order agree for congruent polynomials. -/
theorem coeff_eq_of_highOrder_sub {k : ℕ} {P Q : Poly} (h : HighOrder k (P - Q))
    {e : Fin 2 →₀ ℕ} (he : e.degree < k) : P.coeff e = Q.coeff e := by
  have := h e he
  rwa [coeff_sub, sub_eq_zero] at this

theorem degree_single_add_single (a b : ℕ) :
    (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b).degree = a + b := by
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single]

theorem coeff_degreePart_of_degree {P : Poly} {m : ℕ} {e : Fin 2 →₀ ℕ} (he : e.degree = m) :
    (degreePart P m).coeff e = P.coeff e := by
  rw [degreePart, coeff_homogeneousComponent, if_pos he]

end QS.RankDisk
