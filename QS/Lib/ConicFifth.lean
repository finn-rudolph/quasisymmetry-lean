module

public import QS.Lib.ConicSlots
public import QS.Lib.CertLayout
public import QS.Defs.ConicFifthValues
public import QS.Defs.PressureFifthSlots
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.IntervalCases

/-! The two speed tests use the same fifth-order coefficients.

The first six coordinates of the fifth tests are also the arithmetic
chain's coordinates. The next sixteen are U and the lower profiles.
Move their digits to the slots of the P5 recurrence, so the pivots
can be applied to the polynomials of `ConicFifthSlots` without another table of coefficients.
Uniqueness uses the same conic independence as the P5 rows. -/

@[expose] public section

namespace QS.Conic

open QS.Cert QS.Products QS.Pressure

noncomputable section

/-- Slot of a fifth-test variable in the P5 coefficient point. -/
def fifthIndex : ℕ → ℕ
  | 5 => 8    -- V
  | 6 => 7    -- U
  | 7 => 13   -- I₄
  | 8 => 16   -- pp
  | 9 => 17   -- pp₂
  | 10 => 14  -- j₂
  | 11 => 32  -- B₂₀
  | 12 => 27  -- B₁₁
  | 13 => 22  -- B₀₂
  | 14 => 38  -- B₃₀
  | 15 => 33  -- B₂₁
  | 16 => 28  -- B₁₂
  | 17 => 44  -- B₄₀
  | 18 => 39  -- B₃₁
  | 19 => 34  -- B₂₂
  | 20 => 29  -- B₁₃
  | 21 => 24  -- B₀₄
  | i => i

/-- Replace the first n base-256 digits by the same digits in new slots. -/
def remapCode (f : ℕ → ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => remapCode f m n + digit m n * 256 ^ f n

private theorem unit_pow (x : ℕ → ℝ) (j r : ℕ) (hr : r < 256) :
    mono x (r * 256 ^ j) = x j ^ r ∧
    ∀ i, digit (r * 256 ^ j) i = if i = j then r else 0 := by
  induction r with
  | zero => simp [mono_zero, digit_zero_left]
  | succ r ih =>
    obtain ⟨hm, hd⟩ := ih (by omega)
    rw [Nat.succ_mul, mono_add_unit x _ j (by rw [hd, ite_eq_left rfl]; omega), hm, pow_succ]
    refine ⟨rfl, fun i => ?_⟩
    rw [digit_add _ _ (by intro k; rw [hd, digit_unit]; split <;> omega), hd, digit_unit]
    split <;> simp

theorem mono_remap (x : ℕ → ℝ) (m : ℕ) (f : ℕ → ℕ) (n : ℕ)
    (hf : ∀ i < n, ∀ j < n, f i = f j → i = j) :
    mono x (remapCode f m n) = ∏ i ∈ Finset.range n, x (f i) ^ digit m i ∧
    ∀ k, (∀ i < n, k ≠ f i) → digit (remapCode f m n) k = 0 := by
  induction n with
  | zero => simp [remapCode, mono_zero, digit_zero_left]
  | succ n ih =>
    obtain ⟨hm, hd⟩ := ih fun i hi j hj => hf i (by omega) j (by omega)
    obtain ⟨hu, he⟩ := unit_pow x (f n) _ (digit_lt m n)
    have h : ∀ i, digit (remapCode f m n) i + digit (digit m n * 256 ^ f n) i < 256 := by
      intro i
      rw [he]
      split
      · subst i
        rw [hd _ fun j hj h => (Nat.ne_of_lt hj) (hf j (Nat.lt_succ_of_lt hj) n (by omega) h.symm), zero_add]
        exact digit_lt _ _
      · exact digit_lt _ _
    rw [remapCode, mono_add _ _ _ h, hm, hu, Finset.prod_range_succ]
    refine ⟨rfl, fun k hk => ?_⟩
    rw [digit_add _ _ h, hd k fun i hi => hk i (Nat.lt_succ_of_lt hi), he, ite_eq_right (hk n (by omega)), zero_add]

/-- Multiplication by one merges the shifted singletons in increasing
code order, as required by the sum checker. -/
def fifthPoly (p : CPoly) : CPoly :=
  mulP (p.map fun t => (t.1, remapCode fifthIndex t.2 22)) [(1, 0)]

variable {d : PressureData} {J : Set ℝ} {s : Speed} {A w l₀ U V : ℝ}

private theorem fifth_mono (d : PressureData) (A w U V : ℝ) (m : ℕ) (hm : m < 256 ^ 22) :
    mono (base d A w U V) (remapCode fifthIndex m 22) =
      mono (FifthValues.point d.profiles A w U V) m := by
  have inj : ∀ i j : Fin 22, fifthIndex i = fifthIndex j → i = j := by decide +kernel
  rw [(mono_remap _ _ _ _ (fun i hi j hj he =>
    congrArg Fin.val (inj ⟨i, hi⟩ ⟨j, hj⟩ he))).1, mono_eq_prod_lt _ hm]
  apply Finset.prod_congr rfl
  intro i hi
  replace hi := Finset.mem_range.mp hi
  interval_cases i <;> rfl

theorem eval_fifthPoly (_h : Arc d J s A w l₀ U V) {p : CPoly} (hb : below 22 p = true) :
    eval (base d A w U V) (fifthPoly p) =
      eval (FifthValues.point d.profiles A w U V) p := by
  have hc (q : CPoly) : noCarry (orAll q) (orAll [(1, 0)]) = true := by
    change noCarryN (255 + 1) _ 0 = true
    rw [noCarryN_succ]
    simp
  rw [fifthPoly, eval_mulP _ _ _ (hc _), eval_cons, eval_nil, mono_zero, Int.cast_one,
    add_zero, one_mul, mul_one]
  induction p with
  | nil => simp
  | cons t p ih =>
    simp only [below, List.all_cons, Bool.and_eq_true, Nat.blt_eq] at hb
    rw [List.map_cons, eval_cons, eval_cons, ih hb.2, fifth_mono _ _ _ _ _ _ hb.1]

/-- The two polynomials in a representation are unique even on a short
interval containing a turning point. -/
theorem Orbit.expansion_unique (ho : Orbit d J A w) (hi : (d.kSq '' J).Infinite)
    {F : ℝ → ℝ} (t t' : ConicExpansion d J w F) : t = t' := by
  have he := ho.independent hi (p := t.p - t'.p) (q := t.q - t'.q) (by
    intro l hl
    rw [Polynomial.eval_sub, Polynomial.eval_sub, mul_sub, sub_add_sub_comm]
    exact sub_eq_zero.mpr ((t.holds l hl).symm.trans (t'.holds l hl)))
  obtain ⟨hp, hq⟩ := And.intro (sub_eq_zero.mp he.1) (sub_eq_zero.mp he.2)
  cases t
  cases t'
  simp_all only

theorem Orbit.fifth_unique (ho : Orbit d J A w) (hi : (d.kSq '' J).Infinite)
    (t t' : FifthSlots d J w) : t = t' := by
  cases t with
  | mk q r s =>
    cases t' with
    | mk q' r' s' =>
      rw [ho.expansion_unique hi q q', ho.expansion_unique hi r r', ho.expansion_unique hi s s']

end

end QS.Conic
