module

public import QS.Lib.RowLiftSound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Variable layouts of packed polynomials (`CPoly`). These coordinate operations are independent
of `Step` and the pressure reduction. The monomial as a product over the first `N` variables
is `QS.RowLift.mono_eq_prod_lt`, also available here as `QS.Products.mono_eq_prod_lt`.

`liftP j p` moves every variable of `p` up by `j` (`eval_liftP`); `below n p` says that `p`
uses only the variables below `n`, so that its value depends only on those (`eval_below`).
`unitPoint A ω I y` is the evaluation point for the conic tests, with `A, A⁻¹, ω, ω⁻¹, I` at
`x 0, …, x 4`, then the entries of `y`. -/

@[expose] public section

namespace QS.Products

open QS.Cert

export QS.RowLift (mono_eq_prod_lt)

/-- Every variable index raised by `j`. -/
def liftP (j : ℕ) (p : CPoly) : CPoly := p.map fun t => (t.1, 256 ^ j * t.2)

/-- All codes below `256 ^ n`: only the variables `0, …, n - 1` occur. -/
def below (n : ℕ) (p : CPoly) : Bool := p.all fun t => Nat.blt t.2 (256 ^ n)

section Codes

variable {A : Type*} [CommMonoid A]

private theorem digit_lo (a b j i : ℕ) (hi : i < j) : digit (a + 256 ^ j * b) i = digit a i := by
  unfold digit
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
  have h : 256 ^ (i + k + 1) * b = 256 ^ i * (256 * (256 ^ k * b)) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

private theorem digit_hi (a b j k : ℕ) (ha : a < 256 ^ j) : digit (a + 256 ^ j * b) (j + k) = digit b k := by
  unfold digit
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha,
    zero_add]

/-- `mono_eq_prod_lt` for codes in eight variables, in a form `simp` can use. -/
theorem mono_eq_prod8 (x : ℕ → A) {m : ℕ} (h : m < 256 ^ 8) :
    mono x m = ∏ i ∈ Finset.range 8, x i ^ digit m i :=
  mono_eq_prod_lt x h

/-- A code below `256` is a power of the first variable. -/
theorem mono_lt_256 (x : ℕ → A) {k : ℕ} (hk : k < 256) : mono x k = x 0 ^ k := by
  rw [mono_eq_prod_lt x (n := 1) (by simpa using hk)]
  simp [digit, Nat.mod_eq_of_lt hk]

/-- Splitting a code at variable `j`. -/
theorem mono_split (x : ℕ → A) (a b j : ℕ) (ha : a < 256 ^ j) :
    mono x (a + 256 ^ j * b) = mono x a * mono (fun k => x (j + k)) b := by
  have hb : b ≤ a + 256 ^ j * b := le_add_left (Nat.le_mul_of_pos_left b (by positivity))
  rw [mono_eq_prod x (Nat.le_add_left (a + 256 ^ j * b) j), Finset.prod_range_add, mono_eq_prod_lt x ha,
    mono_eq_prod (fun k => x (j + k)) hb]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by rw [digit_lo a b j i (Finset.mem_range.1 hi)]
  · exact Finset.prod_congr rfl fun k _ => by rw [digit_hi a b j k ha]

end Codes

section Eval

variable {R : Type*} [CommRing R]

theorem eval_liftP (x : ℕ → R) (j : ℕ) (p : CPoly) :
    eval x (liftP j p) = eval (fun k => x (j + k)) p := by
  induction p with
  | nil => simp [liftP]
  | cons t p ih =>
    simp only [liftP, List.map_cons, eval_cons] at ih ⊢
    rw [ih]
    have h := mono_split x 0 t.2 j (by positivity)
    rw [zero_add, mono_zero, one_mul] at h
    rw [h]

theorem eval_below (x x' : ℕ → R) (n : ℕ) (p : CPoly) (h : below n p = true)
    (hx : ∀ i < n, x i = x' i) : eval x p = eval x' p := by
  induction p with
  | nil => simp
  | cons t p ih =>
    simp only [below, List.all_cons, Bool.and_eq_true, Nat.blt_eq] at h
    rw [eval_cons, eval_cons, ih h.2, mono_eq_prod_lt x h.1, mono_eq_prod_lt x' h.1]
    congr 2
    exact Finset.prod_congr rfl fun i hi => by rw [hx i (Finset.mem_range.1 hi)]

end Eval

section Point

variable {K : Type*} [Field K]

/-- The evaluation point for the conic tests has `A, A⁻¹, ω, ω⁻¹, I` at `x 0, …, x 4`, then the
entries of `y`, zero beyond. The raw tests use `y = [V]`. The conversions append their
certificate variables. A `simp` lemma, so that `simp [pt1]` evaluates the coordinates of a
point defined through it. -/
@[simp] def unitPoint (A ω I : K) (y : List K) : ℕ → K
  | 0 => A
  | 1 => A⁻¹
  | 2 => ω
  | 3 => ω⁻¹
  | 4 => I
  | n + 5 => y.getD n 0

/-- Two points of the ending agree on the variables of the raw tests. -/
theorem unitPoint_agree (A ω I : K) (y y' : List K) :
    ∀ i < 5, unitPoint A ω I y i = unitPoint A ω I y' i
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl

/-- The two unit pairs of the ending. -/
theorem unitPoint_units {A ω : K} (I : K) (y : List K) (hA : A ≠ 0) (hω : ω ≠ 0) :
    unitPoint A ω I y 0 * unitPoint A ω I y 1 = 1 ∧ unitPoint A ω I y 2 * unitPoint A ω I y 3 = 1 :=
  ⟨mul_inv_cancel₀ hA, mul_inv_cancel₀ hω⟩

end Point

end QS.Products
