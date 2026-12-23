module

public import QS.Lib.CertDeriv
import Mathlib.Tactic.Ring

/-! The meaning of the generated reduced-row certificates (`rowlift_cert.py`, files
`QS/Lib/RowLift*`).

A certificate for a reduced row consists of jets `J(l, j)` and a list of pairs whose products
sum to zero. Here:
- `suppOk`: a kernel check that every variable of a code lies in a given list;
- `derivStep`: if `checkDeriv 0 0 rates P Q` and the variables of `P` are rate variables or
  constants, then `eval Q = δ (eval P)` for every derivation `δ` with
  `δ (x v) = eval (rate v)` and `δ (x c) = 0` on the constants. Nothing is assumed about
  variables that do not occur in `P` (the top of a jet chain). -/

@[expose] public section

namespace QS.RowLift

open QS.Cert

/-- `true` iff `j` is in the list. -/
def memB (j : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a _ r => Nat.beq a j || r) l

/-- `true` iff every digit `j < n` of `N` is zero or `j` lies in `allowed`. -/
def suppAll (allowed : List ℕ) (N : ℕ) (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun j r => (Nat.beq (Nat.mod (Nat.div N (Nat.pow 256 j)) 256) 0 || memB j allowed) && r) n

/-- `true` iff `N < 256 ^ n` and every nonzero digit of `N` has its index in `allowed`. -/
def suppOk (allowed : List ℕ) (n N : ℕ) : Bool :=
  Nat.blt N (Nat.pow 256 n) && suppAll allowed N n

theorem memB_spec {j : ℕ} {l : List ℕ} (h : memB j l = true) : j ∈ l := by
  induction l with
  | nil => exact absurd h (by simp [memB])
  | cons a l ih =>
    have h' : (Nat.beq a j || memB j l) = true := h
    rw [Bool.or_eq_true] at h'
    rcases h' with h1 | h1
    · rw [Nat.eq_of_beq_eq_true h1]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h1)

theorem suppAll_spec (allowed : List ℕ) (N : ℕ) :
    ∀ n, suppAll allowed N n = true → ∀ j < n, digit N j = 0 ∨ j ∈ allowed := by
  intro n
  induction n with
  | zero => intro _ j hj; omega
  | succ n ih =>
    intro h j hj
    have h' : ((Nat.beq (Nat.mod (Nat.div N (Nat.pow 256 n)) 256) 0 || memB n allowed) &&
        suppAll allowed N n) = true := h
    rw [Bool.and_eq_true, Bool.or_eq_true] at h'
    obtain ⟨h1, h2⟩ := h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact ih h2 j hj
    · rcases h1 with h1 | h1
      · exact Or.inl (Nat.eq_of_beq_eq_true h1)
      · exact Or.inr (memB_spec h1)

/-- Every nonzero digit of `N` has its index in `allowed`. -/
theorem suppOk_spec {allowed : List ℕ} {n N : ℕ} (h : suppOk allowed n N = true) (j : ℕ)
    (hj : digit N j ≠ 0) : j ∈ allowed := by
  have h' : (Nat.blt N (Nat.pow 256 n) && suppAll allowed N n) = true := h
  rw [Bool.and_eq_true] at h'
  obtain ⟨hlt, hall⟩ := h'
  have hlt' : N < 256 ^ n := Nat.blt_eq.mp hlt
  by_cases hjn : j < n
  · rcases suppAll_spec allowed N n hall j hjn with h0 | h0
    · exact absurd h0 hj
    · exact h0
  · exfalso
    apply hj
    have : N < 256 ^ j := lt_of_lt_of_le hlt' (Nat.pow_le_pow_right (by norm_num) (by omega))
    simp [digit, Nat.div_eq_of_lt this]

theorem dropVar_zero (j : ℕ) : dropVar 0 j = 0 := by
  simp [dropVar, digit_zero_left]

/-- A monomial whose code is below `256 ^ n` is the product over its first `n` digits. -/
theorem mono_eq_prod_lt {M : Type*} [CommMonoid M] (x : ℕ → M) {m n : ℕ} (h : m < 256 ^ n) :
    mono x m = ∏ i ∈ Finset.range n, x i ^ digit m i := by
  rw [mono_eq_prod x (le_max_left m n)]
  refine (Finset.prod_subset (Finset.range_subset_range.mpr (le_max_right m n)) fun i _ hi => ?_).symm
  have hlt : m < 256 ^ i :=
    lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by simpa using hi))
  simp [digit, Nat.div_eq_of_lt hlt]

variable {A : Type*} [CommRing A]

/-- **One jet step.** The checked derivative of `P` is the value of `δ` at `P`, for every derivation `δ` that
acts on the rate variables by `rates` and kills the constants. -/
theorem derivStep (rates : List (ℕ × CPoly)) (consts : List ℕ) (n : ℕ) {P Q : CPoly}
    (hc : checkDeriv 0 0 rates P Q = true) (hs : suppOk (consts ++ rates.map Prod.fst) n (orAll P) = true)
    (x : ℕ → A) (δ : Derivation ℤ A A)
    (hrate : ∀ c ∈ rates, eval x c.2 = δ (x c.1)) (hconst : ∀ j ∈ consts, δ (x j) = 0) :
    eval x Q = δ (eval x P) := by
  have h := checkDeriv_sound_supp 0 0 rates P Q hc x δ
    (fun c hc' => by rw [hrate c hc', dropVar_zero, mono_zero, one_mul]) (fun j hj hd => ?_)
  · simpa [mono_zero] using h
  · have hd' : digit (orAll P) j ≠ 0 := by simpa [digit_zero_left] using hd
    rcases List.mem_append.mp (suppOk_spec hs j hd') with h | h
    · exact hconst j h
    · exact absurd h hj

end QS.RowLift
