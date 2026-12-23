module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Elementary estimates for the majorant `mₙ ≤ ε Lⁿ / n²` in `MagneticTimeAnalytic`.

* `sum_conv_le`: `Σ_{0<i<n} 1/(i² (n−i)²) ≤ 16/n²` (split at `n/2`).
* `sum_conv3_le`: `Σ_{0<i,j, i+j<n} 1/(i² j² (n−i−j)²) ≤ 256/n²`.
* `pow_le_six_mul`: `Dᵐ ≤ 6 (D − D/n)ᵐ` for `m ≤ n`, `n ≥ 2`: the radius loss `δ = (R−r)/n`.
* `majorant_induction`: the weighted bound `(R − r)ⁿ μₙ(r) ≤ ε Lⁿ / n²` on `R/2 ≤ r < R` from the
  base case and the one-step estimate. -/

public section

namespace QS.MagneticTime

open Finset

private theorem term_le (n i : ℕ) (hi : i ∈ Ioo 0 n) :
    ((i : ℝ) ^ 2)⁻¹ * (((n - i : ℕ) : ℝ) ^ 2)⁻¹ ≤
      4 / (n : ℝ) ^ 2 * (((i : ℝ) ^ 2)⁻¹ + (((n - i : ℕ) : ℝ) ^ 2)⁻¹) := by
  rw [mem_Ioo] at hi
  have hn : (0 : ℝ) < n := by exact_mod_cast (hi.1.trans hi.2)
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi.1
  have hj0 : (0 : ℝ) < ((n - i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hi.2
  have hsum : (i : ℝ) + ((n - i : ℕ) : ℝ) = n := by
    rw [Nat.cast_sub hi.2.le]; ring
  have hA : 0 < ((i : ℝ) ^ 2)⁻¹ := by positivity
  have hB : 0 < (((n - i : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
  rcases le_total (2 * (i : ℝ)) n with h | h
  · -- `n - i ≥ n/2`
    have hj : (n : ℝ) / 2 ≤ ((n - i : ℕ) : ℝ) := by linarith
    have : (((n - i : ℕ) : ℝ) ^ 2)⁻¹ ≤ 4 / (n : ℝ) ^ 2 := by
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      calc (4 / (n : ℝ) ^ 2)⁻¹ = ((n : ℝ) / 2) ^ 2 := by field_simp; ring
        _ ≤ ((n - i : ℕ) : ℝ) ^ 2 := by gcongr
    calc ((i : ℝ) ^ 2)⁻¹ * (((n - i : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((i : ℝ) ^ 2)⁻¹ * (4 / (n : ℝ) ^ 2) := by
          gcongr
      _ ≤ 4 / (n : ℝ) ^ 2 * (((i : ℝ) ^ 2)⁻¹ + (((n - i : ℕ) : ℝ) ^ 2)⁻¹) := by
          have : 0 ≤ 4 / (n : ℝ) ^ 2 := by positivity
          nlinarith
  · have hj : (n : ℝ) / 2 ≤ (i : ℝ) := by linarith
    have : ((i : ℝ) ^ 2)⁻¹ ≤ 4 / (n : ℝ) ^ 2 := by
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      calc (4 / (n : ℝ) ^ 2)⁻¹ = ((n : ℝ) / 2) ^ 2 := by field_simp; ring
        _ ≤ (i : ℝ) ^ 2 := by gcongr
    calc ((i : ℝ) ^ 2)⁻¹ * (((n - i : ℕ) : ℝ) ^ 2)⁻¹ ≤ (4 / (n : ℝ) ^ 2) * (((n - i : ℕ) : ℝ) ^ 2)⁻¹ := by
          gcongr
      _ ≤ 4 / (n : ℝ) ^ 2 * (((i : ℝ) ^ 2)⁻¹ + (((n - i : ℕ) : ℝ) ^ 2)⁻¹) := by
          have : 0 ≤ 4 / (n : ℝ) ^ 2 := by positivity
          nlinarith

private theorem sum_reflect (n : ℕ) :
    ∑ i ∈ Ioo 0 n, (((n - i : ℕ) : ℝ) ^ 2)⁻¹ = ∑ i ∈ Ioo 0 n, ((i : ℝ) ^ 2)⁻¹ := by
  refine Finset.sum_nbij' (fun i => n - i) (fun i => n - i) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_Ioo] at hi ⊢
    omega
  · intro i hi
    simp only [mem_Ioo] at hi ⊢
    omega
  · intro i hi
    simp only [mem_Ioo] at hi
    omega
  · intro i hi
    simp only [mem_Ioo] at hi
    omega
  · intro i _
    rfl

/-- `Σ_{0<i<n} 1/(i² (n−i)²) ≤ 16/n²`. -/
theorem sum_conv_le (n : ℕ) :
    ∑ i ∈ Ioo 0 n, ((i : ℝ) ^ 2)⁻¹ * (((n - i : ℕ) : ℝ) ^ 2)⁻¹ ≤ 16 / (n : ℝ) ^ 2 := by
  calc ∑ i ∈ Ioo 0 n, ((i : ℝ) ^ 2)⁻¹ * (((n - i : ℕ) : ℝ) ^ 2)⁻¹
      ≤ ∑ i ∈ Ioo 0 n, 4 / (n : ℝ) ^ 2 * (((i : ℝ) ^ 2)⁻¹ + (((n - i : ℕ) : ℝ) ^ 2)⁻¹) :=
        Finset.sum_le_sum fun i hi => term_le n i hi
    _ = 4 / (n : ℝ) ^ 2 * (∑ i ∈ Ioo 0 n, ((i : ℝ) ^ 2)⁻¹ +
          ∑ i ∈ Ioo 0 n, (((n - i : ℕ) : ℝ) ^ 2)⁻¹) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 4 / (n : ℝ) ^ 2 * (2 + 2) := by
        rw [sum_reflect]
        have h := sum_Ioo_inv_sq_le (α := ℝ) 0 n
        norm_num at h
        gcongr
    _ = 16 / (n : ℝ) ^ 2 := by ring

/-- `Σ_{0<i<n} Σ_{0<j<n−i} 1/(i² j² (n−i−j)²) ≤ 256/n²`. -/
theorem sum_conv3_le (n : ℕ) :
    ∑ i ∈ Ioo 0 n, ∑ j ∈ Ioo 0 (n - i),
      ((i : ℝ) ^ 2)⁻¹ * ((j : ℝ) ^ 2)⁻¹ * (((n - i - j : ℕ) : ℝ) ^ 2)⁻¹ ≤ 256 / (n : ℝ) ^ 2 := by
  calc ∑ i ∈ Ioo 0 n, ∑ j ∈ Ioo 0 (n - i),
      ((i : ℝ) ^ 2)⁻¹ * ((j : ℝ) ^ 2)⁻¹ * (((n - i - j : ℕ) : ℝ) ^ 2)⁻¹
      = ∑ i ∈ Ioo 0 n, ((i : ℝ) ^ 2)⁻¹ * ∑ j ∈ Ioo 0 (n - i),
          ((j : ℝ) ^ 2)⁻¹ * (((n - i - j : ℕ) : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ ∑ i ∈ Ioo 0 n, ((i : ℝ) ^ 2)⁻¹ * (16 / (((n - i : ℕ) : ℝ)) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        gcongr
        exact sum_conv_le (n - i)
    _ = 16 * ∑ i ∈ Ioo 0 n, ((i : ℝ) ^ 2)⁻¹ * (((n - i : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ 16 * (16 / (n : ℝ) ^ 2) := by gcongr; exact sum_conv_le n
    _ = 256 / (n : ℝ) ^ 2 := by ring

/-- `(n/(n−1))ⁿ ≤ 6` for `n ≥ 2`. -/
private theorem ratio_pow_le (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℝ) / ((n : ℝ) - 1)) ^ n ≤ 6 := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  set x : ℝ := 1 / ((n : ℝ) - 1) with hx
  have hx0 : 0 < x := by rw [hx]; exact div_pos one_pos (by linarith)
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one (by linarith)]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hratio : (n : ℝ) / ((n : ℝ) - 1) = 1 + x := by
    rw [hx]; field_simp; ring
  have hm : ((n - 1 : ℕ) : ℝ) * x = 1 := by
    rw [Nat.cast_sub (by omega), hx]; push_cast; field_simp
  rw [hratio, show n = (n - 1) + 1 by omega, pow_succ]
  have h1 : (1 + x) ^ (n - 1) ≤ Real.exp 1 := by
    calc (1 + x) ^ (n - 1) ≤ (Real.exp x) ^ (n - 1) := by
          gcongr
          linarith [Real.add_one_le_exp x]
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul, hm]
  have h2 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have h3 : (0 : ℝ) ≤ (1 + x) ^ (n - 1) := by positivity
  calc (1 + x) ^ (n - 1) * (1 + x) ≤ Real.exp 1 * 2 := by
        gcongr
        linarith
    _ ≤ 6 := by linarith

/-- The radius loss: `Dᵐ ≤ 6 (D − D/n)ᵐ` for `m ≤ n` and `n ≥ 2`. -/
theorem pow_le_six_mul (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : m ≤ n) {D : ℝ} (hD : 0 ≤ D) :
    D ^ m ≤ 6 * (D - D / n) ^ m := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hd : D - D / n = D * (((n : ℝ) - 1) / n) := by field_simp
  have hθ : 1 ≤ (n : ℝ) / ((n : ℝ) - 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hD' : D = (D * (((n : ℝ) - 1) / n)) * ((n : ℝ) / ((n : ℝ) - 1)) := by
    field_simp
  rw [hd]
  calc D ^ m = (D * (((n : ℝ) - 1) / n)) ^ m * ((n : ℝ) / ((n : ℝ) - 1)) ^ m := by
        conv_lhs => rw [hD']
        rw [mul_pow]
    _ ≤ (D * (((n : ℝ) - 1) / n)) ^ m * ((n : ℝ) / ((n : ℝ) - 1)) ^ n := by
        gcongr
    _ ≤ (D * (((n : ℝ) - 1) / n)) ^ m * 6 := by
        have : 0 ≤ (D * (((n : ℝ) - 1) / n)) ^ m := by
          apply pow_nonneg; apply mul_nonneg hD; apply div_nonneg <;> linarith
        gcongr
        exact ratio_pow_le n hn
    _ = 6 * (D * (((n : ℝ) - 1) / n)) ^ m := by ring

private theorem pair_bound {D d ε L x y : ℝ} {n i : ℕ} (hi : i < n) (hd : 0 ≤ d)
    (hDd : D ^ n ≤ 6 * d ^ n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxb : d ^ i * x ≤ ε * L ^ i * ((i : ℝ) ^ 2)⁻¹)
    (hyb : d ^ (n - i) * y ≤ ε * L ^ (n - i) * (((n - i : ℕ) : ℝ) ^ 2)⁻¹) :
    D ^ n * (x * y) ≤ 6 * (ε ^ 2 * L ^ n * (((i : ℝ) ^ 2)⁻¹ * (((n - i : ℕ) : ℝ) ^ 2)⁻¹)) := by
  have hn : n = i + (n - i) := by omega
  have h1 : 0 ≤ d ^ i * x := mul_nonneg (pow_nonneg hd _) hx
  have h2 : 0 ≤ d ^ (n - i) * y := mul_nonneg (pow_nonneg hd _) hy
  calc D ^ n * (x * y) ≤ 6 * d ^ n * (x * y) := by gcongr
    _ = 6 * ((d ^ i * x) * (d ^ (n - i) * y)) := by
        conv_lhs => rw [hn, pow_add]
        ring
    _ ≤ 6 * ((ε * L ^ i * ((i : ℝ) ^ 2)⁻¹) *
          (ε * L ^ (n - i) * (((n - i : ℕ) : ℝ) ^ 2)⁻¹)) := by
        gcongr
        exact h1.trans hxb
    _ = 6 * (ε ^ 2 * L ^ n * (((i : ℝ) ^ 2)⁻¹ * (((n - i : ℕ) : ℝ) ^ 2)⁻¹)) := by
        conv_rhs => rw [hn, pow_add]
        rw [Nat.add_sub_cancel_left]
        ring

private theorem triple_bound {D d ε L x y z : ℝ} {n i j : ℕ} (hij : i + j < n) (hd : 0 ≤ d)
    (hDd : D ^ n ≤ 6 * d ^ n) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxb : d ^ i * x ≤ ε * L ^ i * ((i : ℝ) ^ 2)⁻¹)
    (hyb : d ^ j * y ≤ ε * L ^ j * ((j : ℝ) ^ 2)⁻¹)
    (hzb : d ^ (n - i - j) * z ≤ ε * L ^ (n - i - j) * (((n - i - j : ℕ) : ℝ) ^ 2)⁻¹) :
    D ^ n * (x * y * z) ≤ 6 * (ε ^ 3 * L ^ n *
      (((i : ℝ) ^ 2)⁻¹ * ((j : ℝ) ^ 2)⁻¹ * (((n - i - j : ℕ) : ℝ) ^ 2)⁻¹)) := by
  have hn : n = i + j + (n - i - j) := by omega
  have h1 : 0 ≤ d ^ i * x := mul_nonneg (pow_nonneg hd _) hx
  have h2 : 0 ≤ d ^ j * y := mul_nonneg (pow_nonneg hd _) hy
  have h3 : 0 ≤ d ^ (n - i - j) * z := mul_nonneg (pow_nonneg hd _) hz
  have hε : 0 ≤ ε * L ^ i * ((i : ℝ) ^ 2)⁻¹ := h1.trans hxb
  have hε2 : 0 ≤ ε * L ^ j * ((j : ℝ) ^ 2)⁻¹ := h2.trans hyb
  calc D ^ n * (x * y * z) ≤ 6 * d ^ n * (x * y * z) := by gcongr
    _ = 6 * ((d ^ i * x) * (d ^ j * y) * (d ^ (n - i - j) * z)) := by
        conv_lhs => rw [hn, pow_add, pow_add]
        ring
    _ ≤ 6 * ((ε * L ^ i * ((i : ℝ) ^ 2)⁻¹) * (ε * L ^ j * ((j : ℝ) ^ 2)⁻¹) *
          (ε * L ^ (n - i - j) * (((n - i - j : ℕ) : ℝ) ^ 2)⁻¹)) := by
        gcongr
    _ = 6 * (ε ^ 3 * L ^ n *
          (((i : ℝ) ^ 2)⁻¹ * ((j : ℝ) ^ 2)⁻¹ * (((n - i - j : ℕ) : ℝ) ^ 2)⁻¹)) := by
        have hL : L ^ n = L ^ i * L ^ j * L ^ (n - i - j) := by
          conv_lhs => rw [hn, pow_add, pow_add]
        rw [hL]
        ring

/-- For the majorant induction `mₙ ≤ ε Lⁿ/n²`, choose `ε` small for the quadratic and cubic terms,
then `L` large for the linear term and the base case. -/
theorem majorant_induction {R K β ε L : ℝ} {μ : ℕ → ℝ → ℝ} (hK : 0 ≤ K) (hβ : 0 ≤ β)
    (hε : 0 < ε) (hL : 0 < L)
    (h1 : 6048 * K ^ 2 * ε ≤ 1 / 3) (h2 : 9216 * K ^ 3 * ε ^ 2 ≤ 1 / 3) (h3 : 648 * K ^ 2 * β ≤ L)
    (hμ0 : ∀ k r, 0 ≤ μ k r)
    (hbase : ∀ r, R / 2 ≤ r → r < R → (R - r) * μ 1 r ≤ ε * L)
    (hstep : ∀ n, 2 ≤ n → ∀ r, R / 2 ≤ r → r < R →
      μ n r ≤ K * (∑ i ∈ Ioo 0 n, 63 * K * μ i (r + (R - r) / n) * μ (n - i) (r + (R - r) / n) +
        ∑ i ∈ Ioo 0 n, ∑ j ∈ Ioo 0 (n - i), 6 * (K * K) * μ i (r + (R - r) / n) *
          μ j (r + (R - r) / n) * μ (n - i - j) (r + (R - r) / n) +
        (R - r)⁻¹ * (9 * (K * μ (n - 1) (r + (R - r) / n) * β)))) :
    ∀ n, 1 ≤ n → ∀ r, R / 2 ≤ r → r < R → (R - r) ^ n * μ n r ≤ ε * L ^ n * ((n : ℝ) ^ 2)⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn r hr1 hr2
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
  · simpa using hbase r hr1 hr2
  set D := R - r with hD
  have hD0 : 0 < D := by rw [hD]; linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  set r' := r + D / n with hr'
  set d := D - D / n with hd
  have hDn : D / n < D := div_lt_self hD0 hn1
  have hDn0 : 0 < D / n := div_pos hD0 hn0
  have hr'1 : R / 2 ≤ r' := by rw [hr']; linarith
  have hr'2 : r' < R := by rw [hr']; linarith
  have hdd : R - r' = d := by rw [hr', hd, hD]; ring
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have IH : ∀ k, 1 ≤ k → k < n → d ^ k * μ k r' ≤ ε * L ^ k * ((k : ℝ) ^ 2)⁻¹ :=
    fun k hk1 hk2 => by
      have := ih k hk2 hk1 r' hr'1 hr'2
      rwa [hdd] at this
  have hs := hstep n hn2 r hr1 hr2
  rw [← hD, ← hr'] at hs
  have hDd : D ^ n ≤ 6 * d ^ n := pow_le_six_mul n hn2 n le_rfl hD0.le
  -- quadratic terms
  have hQ : D ^ n * ∑ i ∈ Ioo 0 n, 63 * K * μ i r' * μ (n - i) r' ≤
      378 * K * ε ^ 2 * L ^ n * (16 / (n : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ Ioo 0 n, D ^ n * (63 * K * μ i r' * μ (n - i) r')
        ≤ ∑ i ∈ Ioo 0 n, 63 * K * (6 * (ε ^ 2 * L ^ n *
            (((i : ℝ) ^ 2)⁻¹ * (((n - i : ℕ) : ℝ) ^ 2)⁻¹))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_Ioo] at hi
          have hb := pair_bound (D := D) (ε := ε) (L := L) hi.2 hd0 hDd (hμ0 i r') (hμ0 (n - i) r')
            (IH i hi.1 hi.2) (IH (n - i) (by omega) (by omega))
          calc D ^ n * (63 * K * μ i r' * μ (n - i) r') = 63 * K * (D ^ n * (μ i r' * μ (n - i) r')) :=
                by ring
            _ ≤ _ := by gcongr
      _ = 378 * K * ε ^ 2 * L ^ n *
            ∑ i ∈ Ioo 0 n, ((i : ℝ) ^ 2)⁻¹ * (((n - i : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 378 * K * ε ^ 2 * L ^ n * (16 / (n : ℝ) ^ 2) := by
          gcongr
          exact sum_conv_le n
  -- cubic terms
  have hC : D ^ n * ∑ i ∈ Ioo 0 n, ∑ j ∈ Ioo 0 (n - i),
      6 * (K * K) * μ i r' * μ j r' * μ (n - i - j) r' ≤
      36 * K ^ 2 * ε ^ 3 * L ^ n * (256 / (n : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ Ioo 0 n, D ^ n * ∑ j ∈ Ioo 0 (n - i),
          6 * (K * K) * μ i r' * μ j r' * μ (n - i - j) r'
        ≤ ∑ i ∈ Ioo 0 n, ∑ j ∈ Ioo 0 (n - i), 6 * (K * K) * (6 * (ε ^ 3 * L ^ n *
            (((i : ℝ) ^ 2)⁻¹ * ((j : ℝ) ^ 2)⁻¹ * (((n - i - j : ℕ) : ℝ) ^ 2)⁻¹))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Ioo] at hi hj
          have hb := triple_bound (D := D) (ε := ε) (L := L) (i := i) (j := j) (n := n)
            (by omega) hd0 hDd (hμ0 i r') (hμ0 j r') (hμ0 (n - i - j) r')
            (IH i hi.1 hi.2) (IH j hj.1 (by omega)) (IH (n - i - j) (by omega) (by omega))
          calc D ^ n * (6 * (K * K) * μ i r' * μ j r' * μ (n - i - j) r') =
                6 * (K * K) * (D ^ n * (μ i r' * μ j r' * μ (n - i - j) r')) := by ring
            _ ≤ _ := by gcongr
      _ = 36 * K ^ 2 * ε ^ 3 * L ^ n * ∑ i ∈ Ioo 0 n, ∑ j ∈ Ioo 0 (n - i),
            ((i : ℝ) ^ 2)⁻¹ * ((j : ℝ) ^ 2)⁻¹ * (((n - i - j : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 36 * K ^ 2 * ε ^ 3 * L ^ n * (256 / (n : ℝ) ^ 2) := by
          gcongr
          exact sum_conv3_le n
  -- linear term
  have hlin : D ^ (n - 1) * μ (n - 1) r' ≤ 24 * ε * L ^ (n - 1) * ((n : ℝ) ^ 2)⁻¹ := by
    have hD1 : D ^ (n - 1) ≤ 6 * d ^ (n - 1) := pow_le_six_mul n hn2 (n - 1) (by omega) hD0.le
    have hI := IH (n - 1) (by omega) (by omega)
    have hsq : (((n - 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 4 * ((n : ℝ) ^ 2)⁻¹ := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      rw [← div_eq_mul_inv, inv_le_comm₀ (by nlinarith) (by positivity), inv_div]
      rw [div_le_iff₀ (by norm_num)]
      nlinarith
    have hpos : 0 ≤ ε * L ^ (n - 1) := by positivity
    calc D ^ (n - 1) * μ (n - 1) r' ≤ 6 * d ^ (n - 1) * μ (n - 1) r' := by
          gcongr; exact hμ0 _ _
      _ = 6 * (d ^ (n - 1) * μ (n - 1) r') := by ring
      _ ≤ 6 * (ε * L ^ (n - 1) * (((n - 1 : ℕ) : ℝ) ^ 2)⁻¹) := by gcongr
      _ ≤ 6 * (ε * L ^ (n - 1) * (4 * ((n : ℝ) ^ 2)⁻¹)) := by gcongr
      _ = 24 * ε * L ^ (n - 1) * ((n : ℝ) ^ 2)⁻¹ := by ring
  -- combine
  set Q := ∑ i ∈ Ioo 0 n, 63 * K * μ i r' * μ (n - i) r' with hQdef
  set C3 := ∑ i ∈ Ioo 0 n, ∑ j ∈ Ioo 0 (n - i), 6 * (K * K) * μ i r' * μ j r' * μ (n - i - j) r'
    with hC3def
  set m := μ (n - 1) r' with hm
  have hDpow : D ^ n * D⁻¹ = D ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    field_simp
  have hLpow : L ^ n = L ^ (n - 1) * L := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  set E := ε * L ^ (n - 1) * ((n : ℝ) ^ 2)⁻¹ with hE
  have hE0 : 0 ≤ E := by positivity
  have hm0 : 0 ≤ m := hμ0 _ _
  calc D ^ n * μ n r ≤ D ^ n * (K * (Q + C3 + D⁻¹ * (9 * (K * m * β)))) := by
        gcongr
    _ = K * (D ^ n * Q + D ^ n * C3 + 9 * K * β * (D ^ n * D⁻¹ * m)) := by ring
    _ = K * (D ^ n * Q + D ^ n * C3 + 9 * K * β * (D ^ (n - 1) * m)) := by rw [hDpow]
    _ ≤ K * (378 * K * ε ^ 2 * L ^ n * (16 / (n : ℝ) ^ 2) +
          36 * K ^ 2 * ε ^ 3 * L ^ n * (256 / (n : ℝ) ^ 2) + 9 * K * β * (24 * E)) := by
        have hlin' : D ^ (n - 1) * m ≤ 24 * E := by rw [hE]; linarith
        apply mul_le_mul_of_nonneg_left _ hK
        apply add_le_add (add_le_add hQ hC)
        exact mul_le_mul_of_nonneg_left hlin' (by positivity)
    _ = (6048 * K ^ 2 * ε) * (E * L) + (9216 * K ^ 3 * ε ^ 2) * (E * L) +
          (648 * K ^ 2 * β) * E / 3 := by
        rw [hE, hLpow]; ring
    _ ≤ (1 / 3) * (E * L) + (1 / 3) * (E * L) + L * E / 3 := by
        have hEL : 0 ≤ E * L := mul_nonneg hE0 hL.le
        gcongr
    _ = ε * L ^ n * ((n : ℝ) ^ 2)⁻¹ := by rw [hE, hLpow]; ring

end QS.MagneticTime
