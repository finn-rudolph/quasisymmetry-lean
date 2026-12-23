module

public import QS.Proofs.MeridianLabelSeries
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convergence of the formal label: a geometric bound on `coef`.

The majorant is `|w a b| ≤ A B^(a+b) C_a C_b` with Catalan numbers `C_n`. The Cauchy product
of the weights is exact, `Σ_{i ≤ n} C_i C_(n-i) = C_(n+1)`, and the two indices of `cmul`
separate, so the quadratic part of the residual costs
`A² B^(m+2) C_(a+2) C_(b+2) ≤ 256 A B² · (A B^m C_a C_b)`. The diagonal
`D = 8 (ab + a + b - 1)` of `resid_split` bounds the derivative costs `2 (2a+1)(b+1)`,
`4 (a+1)(b+1)`, `(2a+1)(b+1)` of the residual. With `B = 10⁵`, `A = 40 / B³` the induction on
the degree closes, and `C_n ≤ 4^n` gives `|coef a b| ≤ (1 + A) (4B)^(a+b)`. -/

public section

namespace QS.MeridianLabel

open Finset

/-! ### Catalan numbers -/

/-- The Catalan numbers as reals. -/
noncomputable def cat (n : ℕ) : ℝ := (catalan n : ℝ)

theorem cat_conv (n : ℕ) : ∑ k ∈ range (n + 1), cat k * cat (n - k) = cat (n + 1) := by
  unfold cat
  rw [catalan_succ', Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => catalan x * catalan y) n]
  push_cast
  rfl

private theorem catalan_rec (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h1 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h2 := succ_mul_catalan_eq_centralBinom n
  have h3 := Nat.succ_mul_centralBinom_succ n
  have key : (n + 2) * catalan (n + 1) * (n + 1) = 2 * (2 * n + 1) * catalan n * (n + 1) := by
    calc (n + 2) * catalan (n + 1) * (n + 1) = (n + 1) * Nat.centralBinom (n + 1) := by
          rw [← h1]; ring
      _ = 2 * (2 * n + 1) * Nat.centralBinom n := h3
      _ = 2 * (2 * n + 1) * catalan n * (n + 1) := by rw [← h2]; ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) key

theorem cat_rec (n : ℕ) : ((n : ℝ) + 2) * cat (n + 1) = 2 * (2 * n + 1) * cat n := by
  unfold cat
  exact_mod_cast catalan_rec n

theorem one_le_cat (n : ℕ) : 1 ≤ cat n := by
  unfold cat
  have h := succ_mul_catalan_eq_centralBinom n
  have hp := Nat.centralBinom_pos n
  have : 0 < catalan n := by
    rcases Nat.eq_zero_or_pos (catalan n) with h0 | h0
    · rw [h0, mul_zero] at h; omega
    · exact h0
  exact_mod_cast this

theorem cat_nonneg (n : ℕ) : 0 ≤ cat n := le_trans zero_le_one (one_le_cat n)

theorem cat_le_succ (n : ℕ) : cat n ≤ cat (n + 1) := by
  have h := cat_rec n
  have hc := cat_nonneg n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_pos (by positivity : (0 : ℝ) < n + 2) (sub_pos.mpr hlt)]

theorem cat_succ_le (n : ℕ) : cat (n + 1) ≤ 4 * cat n := by
  have h := cat_rec n
  have hc := cat_nonneg n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_pos (by positivity : (0 : ℝ) < n + 2) (sub_pos.mpr hlt)]

theorem cat_mono {m n : ℕ} (h : m ≤ n) : cat m ≤ cat n :=
  monotone_nat_of_le_succ cat_le_succ h

theorem cat_le_pow (n : ℕ) : cat n ≤ 4 ^ n := by
  induction n with
  | zero => simp [cat]
  | succ n ih =>
    calc cat (n + 1) ≤ 4 * cat n := cat_succ_le n
      _ ≤ 4 * 4 ^ n := by gcongr
      _ = 4 ^ (n + 1) := by ring

theorem cat_add_two_le (n : ℕ) : cat (n + 2) ≤ 16 * cat n := by
  have h1 := cat_succ_le (n + 1)
  have h2 := cat_succ_le n
  linarith

/-! ### Elementary bounds -/

theorem abs_cmul_le {f : ℕ → ℕ → ℝ} {A' B' : ℕ} (G : ℕ → ℕ → ℝ)
    (h : ∀ i ≤ A', ∀ j ≤ B', |f i j| * |f (A' - i) (B' - j)| ≤ G i j) :
    |cmul f f A' B'| ≤ ∑ i ∈ range (A' + 1), ∑ j ∈ range (B' + 1), G i j := by
  unfold cmul
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [abs_mul]
  exact h i (Nat.lt_succ_iff.mp (mem_range.mp hi)) j (Nat.lt_succ_iff.mp (mem_range.mp hj))

theorem abs_sh_e0_le (α β a b : ℕ) : |sh e0 α β a b| ≤ 1 := by
  unfold sh e0; split_ifs <;> norm_num

theorem abs_e0_le (a b : ℕ) : |e0 a b| ≤ 1 := by
  unfold e0; split_ifs <;> norm_num

theorem abs_e0_sq_le (a b : ℕ) : |cmul e0 e0 a b| ≤ 1 := by
  rw [e0_sq]; split_ifs <;> norm_num

theorem abs_srcLow_le {f : ℕ → ℕ → ℝ} {a b : ℕ} {Y : ℝ}
    (h : ∀ α β, 1 ≤ α + β → |sh f α β a b| ≤ Y) : |srcLow f a b| ≤ 112 * Y := by
  unfold srcLow
  have h10 := h 1 0 (by norm_num); have h01 := h 0 1 (by norm_num)
  have h20 := h 2 0 (by norm_num); have h02 := h 0 2 (by norm_num)
  have h11 := h 1 1 (by norm_num); have h30 := h 3 0 (by norm_num)
  have h03 := h 0 3 (by norm_num); have h21 := h 2 1 (by norm_num)
  have h12 := h 1 2 (by norm_num)
  have e : ∀ x : ℝ, |x| ≤ Y → x ≤ Y ∧ -Y ≤ x := fun x hx => ⟨(abs_le.mp hx).2, (abs_le.mp hx).1⟩
  obtain ⟨a1, b1⟩ := e _ h10; obtain ⟨a2, b2⟩ := e _ h01; obtain ⟨a3, b3⟩ := e _ h20
  obtain ⟨a4, b4⟩ := e _ h02; obtain ⟨a5, b5⟩ := e _ h11; obtain ⟨a6, b6⟩ := e _ h30
  obtain ⟨a7, b7⟩ := e _ h03; obtain ⟨a8, b8⟩ := e _ h21; obtain ⟨a9, b9⟩ := e _ h12
  rw [abs_le]
  constructor <;> linarith

/-- The diagonal of `resid_split` and the derivative costs it controls, for `a + b ≥ 3`. -/
theorem diag_bounds {a b : ℕ} (h : 3 ≤ a + b) :
    16 ≤ 8 * ((a : ℝ) * b + a + b - 1) ∧
    2 * (2 * (a : ℝ) + 1) * (b + 1) ≤ 7 / 8 * (8 * ((a : ℝ) * b + a + b - 1)) ∧
    2 * ((a : ℝ) + 1) * (2 * b + 1) ≤ 7 / 8 * (8 * ((a : ℝ) * b + a + b - 1)) ∧
    4 * ((a : ℝ) + 1) * (b + 1) ≤ 8 * ((a : ℝ) * b + a + b - 1) ∧
    (2 * (a : ℝ) + 1) * (b + 1) ≤ 8 * ((a : ℝ) * b + a + b - 1) ∧
    ((a : ℝ) + 1) * (2 * b + 1) ≤ 8 * ((a : ℝ) * b + a + b - 1) := by
  have h3 : (3 : ℝ) ≤ a + b := by exact_mod_cast h
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hab : (0 : ℝ) ≤ a * b := mul_nonneg ha hb
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem abs_two_mul_sub_one_le (a : ℕ) : |2 * (a : ℝ) - 1| ≤ 2 * a + 1 := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  rw [abs_le]; constructor <;> linarith

/-! ### The majorant -/

/-- The constants of the majorant. -/
noncomputable def bB : ℝ := 100000

noncomputable def bA : ℝ := 40 / bB ^ 3

/-- The weight `A B^(a+b) C_a C_b`. -/
noncomputable def bnd (a b : ℕ) : ℝ := bA * bB ^ (a + b) * cat a * cat b

theorem bB_pos : (0 : ℝ) < bB := by norm_num [bB]

theorem one_le_bB : (1 : ℝ) ≤ bB := by norm_num [bB]

theorem bA_pos : (0 : ℝ) < bA := by unfold bA; have := bB_pos; positivity

theorem bnd_nonneg (a b : ℕ) : 0 ≤ bnd a b := by
  unfold bnd
  have := bA_pos; have := bB_pos; have := cat_nonneg a; have := cat_nonneg b
  positivity

/-- The bound of a quadratic term: the Catalan weights convolve exactly. -/
theorem cmul_bound {A' B' : ℕ} (h : ∀ i ≤ A', ∀ j ≤ B',
    |wcoef i j| * |wcoef (A' - i) (B' - j)| ≤
      bA ^ 2 * bB ^ (A' + B') * (cat i * cat (A' - i)) * (cat j * cat (B' - j))) :
    |cmul wcoef wcoef A' B'| ≤ bA ^ 2 * bB ^ (A' + B') * cat (A' + 1) * cat (B' + 1) := by
  refine (abs_cmul_le _ h).trans (le_of_eq ?_)
  simp_rw [← mul_sum, ← sum_mul, ← mul_sum]
  rw [cat_conv, cat_conv]

/-- **The majorant**: `|w a b| ≤ A B^(a+b) C_a C_b`. -/
theorem wcoef_le_bnd (n : ℕ) : ∀ a b, a + b = n → |wcoef a b| ≤ bnd a b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hn
  by_cases hlow : a + b < 3
  · rw [wcoef_low hlow, abs_zero]; exact bnd_nonneg a b
  have h3 : 3 ≤ a + b := by omega
  obtain ⟨hD, hc1, hc2, hc3, hc4, hc5⟩ := diag_bounds h3
  set D : ℝ := 8 * ((a : ℝ) * b + a + b - 1) with hDdef
  have hDpos : 0 < D := by linarith
  have hB1 := one_le_bB
  have hB0 := bB_pos
  have hA0 := bA_pos
  have hca := one_le_cat a
  have hcb := one_le_cat b
  -- the residual identity
  have hsplit := resid_split a b
  rw [resid_coef] at hsplit
  set E := op (cmul e0 e0) e0 a b with hE
  set L := lowerLin wcoef a b with hL
  set Q := op (cmul wcoef wcoef) 0 a b with hQ
  have hw : wcoef a b = -(E + L + Q) / D := by
    field_simp
    linarith
  -- the weights
  set X := bnd a b with hX
  set Y : ℝ := bA * bB ^ (a + b - 1) * cat a * cat b with hY
  have hXY : X = bB * Y := by
    have e : bB ^ (a + b) = bB * bB ^ (a + b - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hX, hY, bnd, e]; ring
  have hY0 : 0 ≤ Y := by rw [hY]; have := cat_nonneg a; have := cat_nonneg b; positivity
  have hX40 : 40 ≤ X := by
    have h1 : bB ^ 3 ≤ bB ^ (a + b) := pow_le_pow_right₀ hB1 h3
    have h2 : bA * bB ^ 3 = 40 := by unfold bA; field_simp
    have h4 : 1 ≤ cat a * cat b := one_le_mul_of_one_le_of_one_le hca hcb
    calc (40 : ℝ) = bA * bB ^ 3 * 1 := by rw [h2, mul_one]
      _ ≤ bA * bB ^ (a + b) * (cat a * cat b) := by gcongr
      _ = X := by rw [hX, bnd]; ring
  -- shifted values of lower degree
  have hsh : ∀ α β, 1 ≤ α + β → |sh wcoef α β a b| ≤ Y := by
    intro α β hαβ
    unfold sh
    split_ifs with hc
    · have hlt : a - α + (b - β) < n := by omega
      have hih := ih _ hlt (a - α) (b - β) rfl
      refine hih.trans ?_
      rw [bnd, hY]
      have e1 : bB ^ (a - α + (b - β)) ≤ bB ^ (a + b - 1) := pow_le_pow_right₀ hB1 (by omega)
      have e2 : cat (a - α) ≤ cat a := cat_mono (by omega)
      have e3 : cat (b - β) ≤ cat b := cat_mono (by omega)
      have := cat_nonneg (a - α); have := cat_nonneg (b - β)
      gcongr
    · rw [abs_zero]; exact hY0
  -- the linear part
  have hLb : |L| ≤ 35 / 4 * D * Y := by
    have hs := abs_srcLow_le hsh
    have h10 := hsh 1 0 (by norm_num)
    have h01 := hsh 0 1 (by norm_num)
    have k1 : |2 * (2 * (a : ℝ) - 1) * ((b : ℝ) + 1) * sh wcoef 1 0 a b| ≤ 7 / 8 * D * Y := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ b + 1)]
      have := abs_two_mul_sub_one_le a
      calc 2 * |2 * (a : ℝ) - 1| * (b + 1) * |sh wcoef 1 0 a b|
          ≤ 2 * (2 * a + 1) * (b + 1) * Y := by gcongr
        _ ≤ 7 / 8 * D * Y := by gcongr
    have k2 : |2 * ((a : ℝ) + 1) * (2 * (b : ℝ) - 1) * sh wcoef 0 1 a b| ≤ 7 / 8 * D * Y := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a + 1)]
      have := abs_two_mul_sub_one_le b
      calc 2 * ((a : ℝ) + 1) * |2 * (b : ℝ) - 1| * |sh wcoef 0 1 a b|
          ≤ 2 * (a + 1) * (2 * b + 1) * Y := by gcongr
        _ ≤ 7 / 8 * D * Y := by gcongr
    have k3 : 112 * Y ≤ 7 * D * Y := by nlinarith
    rw [hL, lowerLin]
    calc |2 * (2 * (a : ℝ) - 1) * ((b : ℝ) + 1) * sh wcoef 1 0 a b +
          2 * ((a : ℝ) + 1) * (2 * (b : ℝ) - 1) * sh wcoef 0 1 a b - srcLow wcoef a b|
        ≤ |2 * (2 * (a : ℝ) - 1) * ((b : ℝ) + 1) * sh wcoef 1 0 a b| +
          |2 * ((a : ℝ) + 1) * (2 * (b : ℝ) - 1) * sh wcoef 0 1 a b| + |srcLow wcoef a b| :=
          (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ 7 / 8 * D * Y + 7 / 8 * D * Y + 7 * D * Y := by linarith
      _ = 35 / 4 * D * Y := by ring
  -- the quadratic part
  have hcm : ∀ A' B', A' + B' ≤ n + 2 →
      |cmul wcoef wcoef A' B'| ≤ bA ^ 2 * bB ^ (A' + B') * cat (A' + 1) * cat (B' + 1) := by
    intro A' B' hAB
    refine cmul_bound fun i hi j hj => ?_
    have hG : 0 ≤ bA ^ 2 * bB ^ (A' + B') * (cat i * cat (A' - i)) * (cat j * cat (B' - j)) := by
      have := cat_nonneg i; have := cat_nonneg (A' - i); have := cat_nonneg j
      have := cat_nonneg (B' - j); positivity
    by_cases h1 : i + j < 3
    · rw [wcoef_low h1, abs_zero, zero_mul]; exact hG
    by_cases h2 : A' - i + (B' - j) < 3
    · rw [wcoef_low h2, abs_zero, mul_zero]; exact hG
    have b1 := ih (i + j) (by omega) i j rfl
    have b2 := ih (A' - i + (B' - j)) (by omega) (A' - i) (B' - j) rfl
    calc |wcoef i j| * |wcoef (A' - i) (B' - j)| ≤ bnd i j * bnd (A' - i) (B' - j) :=
          mul_le_mul b1 b2 (abs_nonneg _) (bnd_nonneg i j)
      _ = bA ^ 2 * (bB ^ (i + j) * bB ^ (A' - i + (B' - j))) * (cat i * cat (A' - i)) *
            (cat j * cat (B' - j)) := by rw [bnd, bnd]; ring
      _ = _ := by rw [← pow_add, show i + j + (A' - i + (B' - j)) = A' + B' by omega]
  have hQb : |Q| ≤ D * (768 * bA * bB ^ 2 * X) := by
    have q1 := hcm (a + 1) (b + 1) (by omega)
    have q2 := hcm a (b + 1) (by omega)
    have q3 := hcm (a + 1) b (by omega)
    have c1 := cat_add_two_le a
    have c2 := cat_add_two_le b
    have c3 : cat (a + 1) ≤ cat (a + 2) := cat_le_succ (a + 1)
    have c4 : cat (b + 1) ≤ cat (b + 2) := cat_le_succ (b + 1)
    have hpa : bB ^ (a + (b + 1)) ≤ bB ^ (a + b + 2) := pow_le_pow_right₀ hB1 (by omega)
    have hpb : bB ^ (a + 1 + b) ≤ bB ^ (a + b + 2) := pow_le_pow_right₀ hB1 (by omega)
    have hca1 := cat_nonneg (a + 1); have hcb1 := cat_nonneg (b + 1)
    have hca2 := cat_nonneg (a + 2); have hcb2 := cat_nonneg (b + 2)
    -- each quadratic coefficient is at most `256 A B² X`
    have key : bA ^ 2 * bB ^ (a + b + 2) * cat (a + 2) * cat (b + 2) ≤ 256 * bA * bB ^ 2 * X := by
      rw [hX, bnd]
      calc bA ^ 2 * bB ^ (a + b + 2) * cat (a + 2) * cat (b + 2)
          ≤ bA ^ 2 * bB ^ (a + b + 2) * (16 * cat a) * (16 * cat b) := by gcongr
        _ = 256 * bA * bB ^ 2 * (bA * bB ^ (a + b) * cat a * cat b) := by ring
    have r1 : |cmul wcoef wcoef (a + 1) (b + 1)| ≤ 256 * bA * bB ^ 2 * X := by
      refine q1.trans (le_trans ?_ key)
      rw [show a + 1 + (b + 1) = a + b + 2 by omega]
    have r2 : |cmul wcoef wcoef a (b + 1)| ≤ 256 * bA * bB ^ 2 * X := by
      refine q2.trans (le_trans ?_ key)
      gcongr
    have r3 : |cmul wcoef wcoef (a + 1) b| ≤ 256 * bA * bB ^ 2 * X := by
      refine q3.trans (le_trans ?_ key)
      gcongr
    have hz : src (0 : ℕ → ℕ → ℝ) a b = 0 := by simp [src, srcLow, sh]
    rw [hQ, op, hz, sub_zero]
    set R : ℝ := 256 * bA * bB ^ 2 * X
    have hR : 0 ≤ R := by
      have := bnd_nonneg a b; positivity
    have t1 : |4 * ((a : ℝ) + 1) * ((b : ℝ) + 1) * cmul wcoef wcoef (a + 1) (b + 1)| ≤ D * R := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * ((a : ℝ) + 1) * ((b : ℝ) + 1))]
      exact mul_le_mul hc3 r1 (abs_nonneg _) hDpos.le
    have t2 : |(2 * (a : ℝ) - 1) * ((b : ℝ) + 1) * cmul wcoef wcoef a (b + 1)| ≤ D * R := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (b : ℝ) + 1)]
      have := abs_two_mul_sub_one_le a
      calc |2 * (a : ℝ) - 1| * ((b : ℝ) + 1) * |cmul wcoef wcoef a (b + 1)|
          ≤ (2 * a + 1) * (b + 1) * R := by gcongr
        _ ≤ D * R := by gcongr
    have t3 : |((a : ℝ) + 1) * (2 * (b : ℝ) - 1) * cmul wcoef wcoef (a + 1) b| ≤ D * R := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a : ℝ) + 1)]
      have := abs_two_mul_sub_one_le b
      calc ((a : ℝ) + 1) * |2 * (b : ℝ) - 1| * |cmul wcoef wcoef (a + 1) b|
          ≤ (a + 1) * (2 * b + 1) * R := by gcongr
        _ ≤ D * R := by gcongr
    calc _ ≤ |4 * ((a : ℝ) + 1) * ((b : ℝ) + 1) * cmul wcoef wcoef (a + 1) (b + 1)| +
          |(2 * (a : ℝ) - 1) * ((b : ℝ) + 1) * cmul wcoef wcoef a (b + 1)| +
          |((a : ℝ) + 1) * (2 * (b : ℝ) - 1) * cmul wcoef wcoef (a + 1) b| :=
          (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ D * R + D * R + D * R := by linarith
      _ = D * (768 * bA * bB ^ 2 * X) := by ring
  -- the source `e0`
  have hEb : |E| ≤ 3 * D + 128 := by
    have hs : |srcLow e0 a b| ≤ 112 * 1 := abs_srcLow_le fun α β _ => abs_sh_e0_le α β a b
    have s1 := abs_e0_sq_le (a + 1) (b + 1)
    have s2 := abs_e0_sq_le a (b + 1)
    have s3 := abs_e0_sq_le (a + 1) b
    have s4 := abs_e0_le a b
    have t1 : |4 * ((a : ℝ) + 1) * ((b : ℝ) + 1) * cmul e0 e0 (a + 1) (b + 1)| ≤ D := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * ((a : ℝ) + 1) * ((b : ℝ) + 1))]
      calc _ ≤ 4 * ((a : ℝ) + 1) * ((b : ℝ) + 1) * 1 := by gcongr
        _ ≤ D := by linarith
    have t2 : |(2 * (a : ℝ) - 1) * ((b : ℝ) + 1) * cmul e0 e0 a (b + 1)| ≤ D := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (b : ℝ) + 1)]
      have := abs_two_mul_sub_one_le a
      calc _ ≤ (2 * (a : ℝ) + 1) * ((b : ℝ) + 1) * 1 := by gcongr
        _ ≤ D := by linarith
    have t3 : |((a : ℝ) + 1) * (2 * (b : ℝ) - 1) * cmul e0 e0 (a + 1) b| ≤ D := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a : ℝ) + 1)]
      have := abs_two_mul_sub_one_le b
      calc _ ≤ ((a : ℝ) + 1) * (2 * (b : ℝ) + 1) * 1 := by gcongr
        _ ≤ D := by linarith
    have t4 : |src e0 a b| ≤ 128 := by
      unfold src
      calc _ ≤ |16 * e0 a b| + |srcLow e0 a b| := abs_add_le _ _
        _ ≤ 16 * 1 + 112 * 1 := by rw [abs_mul]; norm_num; linarith
        _ = 128 := by norm_num
    rw [hE, op]
    calc _ ≤ |4 * ((a : ℝ) + 1) * ((b : ℝ) + 1) * cmul e0 e0 (a + 1) (b + 1)| +
          |(2 * (a : ℝ) - 1) * ((b : ℝ) + 1) * cmul e0 e0 a (b + 1)| +
          |((a : ℝ) + 1) * (2 * (b : ℝ) - 1) * cmul e0 e0 (a + 1) b| + |src e0 a b| :=
          (abs_sub _ _).trans (by gcongr; exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _))
      _ ≤ D + D + D + 128 := by linarith
      _ = 3 * D + 128 := by ring
  -- conclusion
  rw [hw, abs_div, abs_neg, abs_of_pos hDpos, div_le_iff₀ hDpos]
  have hX0 : 0 ≤ X := bnd_nonneg a b
  have hBY : 35 / 4 * Y ≤ X / 3 := by
    have hb3 : (35 / 4 : ℝ) ≤ bB / 3 := by norm_num [bB]
    rw [hXY]
    calc 35 / 4 * Y ≤ bB / 3 * Y := mul_le_mul_of_nonneg_right hb3 hY0
      _ = bB * Y / 3 := by ring
  have hAB : 768 * bA * bB ^ 2 ≤ 1 / 3 := by
    unfold bA bB; norm_num
  have hEX : 3 * D + 128 ≤ D * (X / 3) := by
    have : D * (40 / 3) ≤ D * (X / 3) := mul_le_mul_of_nonneg_left (by linarith) hDpos.le
    linarith
  have l1 : 35 / 4 * D * Y ≤ D * (X / 3) := by
    have := mul_le_mul_of_nonneg_left hBY hDpos.le
    linarith
  have l2 : D * (768 * bA * bB ^ 2 * X) ≤ D * (1 / 3 * X) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAB hX0) hDpos.le
  calc |E + L + Q| ≤ |E| + |L| + |Q| := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ (3 * D + 128) + 35 / 4 * D * Y + D * (768 * bA * bB ^ 2 * X) := by linarith
    _ ≤ D * (X / 3) + D * (X / 3) + D * (1 / 3 * X) := by linarith
    _ = X * D := by ring

/-- **Convergence of the formal label** (`Ψ = v²`). -/
theorem coef_bound' : ∀ a b : ℕ, |coef a b| ≤ (1 + bA) * (4 * bB) ^ (a + b) := by
  intro a b
  have hw := wcoef_le_bnd (a + b) a b rfl
  have hB1 := one_le_bB
  have hA0 := bA_pos
  have h4 : (1 : ℝ) ≤ (4 * bB) ^ (a + b) := one_le_pow₀ (by linarith)
  have hca := cat_le_pow a
  have hcb := cat_le_pow b
  have hbnd : bnd a b ≤ bA * (4 * bB) ^ (a + b) := by
    rw [bnd, mul_pow, show (4 : ℝ) ^ (a + b) = 4 ^ a * 4 ^ b from pow_add _ _ _]
    have := cat_nonneg a; have := cat_nonneg b
    calc bA * bB ^ (a + b) * cat a * cat b ≤ bA * bB ^ (a + b) * 4 ^ a * 4 ^ b := by gcongr
      _ = _ := by ring
  calc |coef a b| ≤ |e0 a b| + |wcoef a b| := by unfold coef; exact abs_add_le _ _
    _ ≤ 1 + bA * (4 * bB) ^ (a + b) := add_le_add (abs_e0_le a b) (hw.trans hbnd)
    _ ≤ (4 * bB) ^ (a + b) + bA * (4 * bB) ^ (a + b) := by linarith
    _ = (1 + bA) * (4 * bB) ^ (a + b) := by ring

end QS.MeridianLabel
