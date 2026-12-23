module

public import QS.Lib.CertCheck
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Soundness of the sum check `QS.Cert.checkSum_sound`. The proof covers digits and monomials,
merging terms, products without carry and the balanced sum. Each checker function unfolds by its
`rfl` equations. -/

public section

namespace QS.Cert

/-! ### Digits and monomials -/

theorem digit_zero (m : ℕ) : digit m 0 = m % 256 := by simp [digit]

theorem digit_succ (m i : ℕ) : digit m (i + 1) = digit (m / 256) i := by
  simp only [digit, pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem digit_lt (m i : ℕ) : digit m i < 256 := Nat.mod_lt _ (by norm_num)

theorem digit_zero_left (i : ℕ) : digit 0 i = 0 := by simp [digit]

theorem digit_eq_zero_of_le {m i : ℕ} (h : m ≤ i) : digit m i = 0 := by
  have h1 : i < 256 ^ i := Nat.lt_pow_self (by norm_num)
  simp [digit, Nat.div_eq_of_lt (lt_of_le_of_lt h h1)]

theorem mono_eq_prod {A : Type*} [CommMonoid A] (x : ℕ → A) {m N : ℕ} (h : m ≤ N) :
    mono x m = ∏ i ∈ Finset.range N, x i ^ digit m i := by
  unfold mono
  apply Finset.prod_subset (Finset.range_subset_range.mpr h)
  intro i _ hi
  rw [digit_eq_zero_of_le (by simpa using hi), pow_zero]

/-- Adding codes adds digits when no digit sum reaches 256. -/
theorem digit_add (a b : ℕ) (h : ∀ i, digit a i + digit b i < 256) (i : ℕ) :
    digit (a + b) i = digit a i + digit b i := by
  induction i generalizing a b with
  | zero =>
    have h0 := h 0
    simp only [digit_zero] at h0 ⊢
    omega
  | succ i ih =>
    have h0 := h 0
    simp only [digit_zero] at h0
    rw [digit_succ, digit_succ, digit_succ]
    have hdiv : (a + b) / 256 = a / 256 + b / 256 := by omega
    rw [hdiv]
    exact ih (a / 256) (b / 256) (fun j => by simpa [digit_succ] using h (j + 1))

theorem mono_add {A : Type*} [CommMonoid A] (x : ℕ → A) (a b : ℕ)
    (h : ∀ i, digit a i + digit b i < 256) : mono x (a + b) = mono x a * mono x b := by
  rw [mono_eq_prod x (le_refl (a + b)), mono_eq_prod x (Nat.le_add_right a b),
    mono_eq_prod x (Nat.le_add_left b a), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [digit_add a b h i, pow_add]

theorem mono_zero {A : Type*} [CommMonoid A] (x : ℕ → A) : mono x 0 = 1 := by simp [mono]

/-! ### The carry check -/

theorem noCarryN_succ (n a b : ℕ) : noCarryN (n + 1) a b =
    (Nat.beq a 0 || Nat.beq b 0 ||
      (Nat.blt (Nat.add (Nat.mod a 256) (Nat.mod b 256)) 256 && noCarryN n (Nat.div a 256) (Nat.div b 256))) :=
  rfl

theorem noCarryN_zero (a b : ℕ) : noCarryN 0 a b = (Nat.beq a 0 || Nat.beq b 0) := rfl

private theorem digits_ok_of_zero {a b : ℕ} (h : a = 0 ∨ b = 0) (i : ℕ) : digit a i + digit b i < 256 := by
  rcases h with rfl | rfl
  · simpa [digit_zero_left] using digit_lt b i
  · simpa [digit_zero_left] using digit_lt a i

theorem noCarryN_spec (n : ℕ) : ∀ a b, noCarryN n a b = true → ∀ i, digit a i + digit b i < 256 := by
  induction n with
  | zero =>
    intro a b h
    rw [noCarryN_zero] at h
    simp only [Bool.or_eq_true, Nat.beq_eq] at h
    exact digits_ok_of_zero h
  | succ n ih =>
    intro a b h i
    rw [noCarryN_succ] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    rcases h with (h | h) | ⟨h0, hr⟩
    · exact digits_ok_of_zero (Or.inl h) i
    · exact digits_ok_of_zero (Or.inr h) i
    · cases i with
      | zero => rw [digit_zero, digit_zero]; exact h0
      | succ i => rw [digit_succ, digit_succ]; exact ih _ _ hr i

theorem noCarry_spec {a b : ℕ} (h : noCarry a b = true) (i : ℕ) : digit a i + digit b i < 256 :=
  noCarryN_spec 256 a b h i

/-! ### The bitwise or of the codes bounds every digit -/

private theorem pow256 (i : ℕ) : (256 : ℕ) ^ i = 2 ^ (8 * i) := by
  rw [pow_mul]; norm_num

theorem digit_le_of_testBit {m M : ℕ} (h : ∀ j, m.testBit j = true → M.testBit j = true) (i : ℕ) :
    digit m i ≤ digit M i := by
  unfold digit
  rw [pow256, show (256 : ℕ) = 2 ^ 8 by norm_num]
  apply Nat.le_of_testBit
  intro j hj
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at hj ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
  exact ⟨hj.1, h _ hj.2⟩

theorem orAll_cons (t : ℤ × ℕ) (p : CPoly) : orAll (t :: p) = Nat.lor t.2 (orAll p) := rfl

theorem testBit_orAll {p : CPoly} {t : ℤ × ℕ} (ht : t ∈ p) (j : ℕ) (hj : t.2.testBit j = true) :
    (orAll p).testBit j = true := by
  induction p with
  | nil => simp at ht
  | cons s p ih =>
    rw [orAll_cons]
    show (s.2 ||| orAll p).testBit j = true
    rw [Nat.testBit_or]
    rcases List.mem_cons.mp ht with rfl | ht
    · simp [hj]
    · simp [ih ht]

theorem digit_le_orAll {p : CPoly} {t : ℤ × ℕ} (ht : t ∈ p) (i : ℕ) : digit t.2 i ≤ digit (orAll p) i :=
  digit_le_of_testBit (testBit_orAll ht) i

/-- If the ors of two polynomials pass the carry check, every pair of their codes adds without carry. -/
theorem noCarry_terms {q p : CPoly} (h : noCarry (orAll q) (orAll p) = true) {s t : ℤ × ℕ}
    (hs : s ∈ q) (ht : t ∈ p) (i : ℕ) : digit s.2 i + digit t.2 i < 256 :=
  lt_of_le_of_lt (Nat.add_le_add (digit_le_orAll hs i) (digit_le_orAll ht i)) (noCarry_spec h i)

/-! ### Evaluation -/

variable {A : Type*} [CommRing A] (x : ℕ → A)

@[simp] theorem eval_nil : eval x [] = 0 := by simp [eval]

@[simp] theorem eval_cons (t : ℤ × ℕ) (p : CPoly) : eval x (t :: p) = (t.1 : A) * mono x t.2 + eval x p := by
  simp [eval]

theorem eval_append (p q : CPoly) : eval x (p ++ q) = eval x p + eval x q := by
  simp [eval]

/-! ### The merge -/

theorem intIsZero_iff (z : ℤ) : intIsZero z = true ↔ z = 0 := by
  cases z with
  | ofNat n =>
    show Nat.beq n 0 = true ↔ _
    simp [Nat.beq_eq]
  | negSucc n =>
    show false = true ↔ _
    simp

theorem addAux_nil (t : ℤ × ℕ) (k : CPoly → CPoly) : addAux t k [] = t :: k [] := rfl

theorem addAux_cons (t : ℤ × ℕ) (k : CPoly → CPoly) (y : ℤ × ℕ) (ys : CPoly) :
    addAux t k (y :: ys) =
      bif Nat.blt t.2 y.2 then t :: k (y :: ys)
      else bif Nat.beq t.2 y.2 then
        (bif intIsZero (Int.add t.1 y.1) then k ys else (Int.add t.1 y.1, t.2) :: k ys)
      else y :: addAux t k ys := rfl

theorem eval_addAux (t : ℤ × ℕ) (k : CPoly → CPoly) (base : A)
    (hk : ∀ zs, eval x (k zs) = base + eval x zs) :
    ∀ ys, eval x (addAux t k ys) = (t.1 : A) * mono x t.2 + base + eval x ys := by
  intro ys
  induction ys with
  | nil => rw [addAux_nil, eval_cons, hk]; simp
  | cons y ys ih =>
    rw [addAux_cons]
    cases h1 : Nat.blt t.2 y.2
    · cases h2 : Nat.beq t.2 y.2
      · simp only [Bool.cond_false, eval_cons, ih]
        ring
      · have hty : t.2 = y.2 := Nat.eq_of_beq_eq_true h2
        cases h3 : intIsZero (Int.add t.1 y.1)
        · simp only [Bool.cond_false, Bool.cond_true, eval_cons, hk, hty]
          show ((t.1 + y.1 : ℤ) : A) * mono x y.2 + (base + eval x ys) = _
          push_cast
          ring
        · have h0 : t.1 + y.1 = 0 := (intIsZero_iff _).mp h3
          simp only [Bool.cond_false, Bool.cond_true, eval_cons, hk, hty]
          have h0' : (t.1 : A) + (y.1 : A) = 0 := by rw [← Int.cast_add, h0, Int.cast_zero]
          linear_combination (-(mono x y.2)) * h0'
    · simp only [Bool.cond_true, eval_cons, hk]
      ring

theorem addP_nil (ys : CPoly) : addP [] ys = ys := rfl

theorem addP_cons (t : ℤ × ℕ) (xs ys : CPoly) : addP (t :: xs) ys = addAux t (addP xs) ys := rfl

theorem eval_addP (xs ys : CPoly) : eval x (addP xs ys) = eval x xs + eval x ys := by
  induction xs generalizing ys with
  | nil => simp [addP_nil]
  | cons t xs ih =>
    rw [addP_cons, eval_addAux x t (addP xs) (eval x xs) (fun zs => ih zs) ys, eval_cons]

/-! ### Shift, negation, product -/

theorem shiftP_cons (c : ℤ) (m : ℕ) (t : ℤ × ℕ) (p : CPoly) :
    shiftP c m (t :: p) = (Int.mul c t.1, Nat.add m t.2) :: shiftP c m p := rfl

theorem eval_shiftP (c : ℤ) (m : ℕ) (p : CPoly) (h : ∀ t ∈ p, ∀ i, digit m i + digit t.2 i < 256) :
    eval x (shiftP c m p) = (c : A) * mono x m * eval x p := by
  induction p with
  | nil => simp [shiftP]
  | cons t p ih =>
    rw [shiftP_cons, eval_cons, eval_cons, ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]
    show ((c * t.1 : ℤ) : A) * mono x (m + t.2) + _ = _
    rw [mono_add x m t.2 (h t List.mem_cons_self)]
    push_cast
    ring

theorem eval_negP (p : CPoly) : eval x (negP p) = - eval x p := by
  induction p with
  | nil => simp [negP]
  | cons t p ih =>
    show eval x ((Int.neg t.1, t.2) :: negP p) = _
    rw [eval_cons, eval_cons, ih]
    show ((-t.1 : ℤ) : A) * _ + _ = _
    push_cast
    ring

/-- The sum of the values of a list of polynomials. -/
def sumEval (ps : List CPoly) : A := (ps.map (eval x)).sum

@[simp] theorem sumEval_nil : sumEval x [] = 0 := by simp [sumEval]

@[simp] theorem sumEval_cons (p : CPoly) (ps : List CPoly) : sumEval x (p :: ps) = eval x p + sumEval x ps := by
  simp [sumEval]

private noncomputable def pairUpF (ps : List CPoly) : Option CPoly → List CPoly :=
  List.rec (motive := fun _ => Option CPoly → List CPoly)
    (fun o => Option.rec (motive := fun _ => List CPoly) [] (fun p => [p]) o)
    (fun p _ r o => Option.rec (motive := fun _ => List CPoly) (r (some p)) (fun q => addP q p :: r none) o) ps

private theorem pairUp_eq (ps : List CPoly) : pairUp ps = pairUpF ps none := rfl

private theorem sumEval_pairUpF (ps : List CPoly) :
    ∀ o, sumEval x (pairUpF ps o) = (Option.rec (motive := fun _ => A) 0 (fun p => eval x p) o) + sumEval x ps := by
  induction ps with
  | nil =>
    intro o
    cases o with
    | none => simp [pairUpF]
    | some p => simp [pairUpF]
  | cons p ps ih =>
    intro o
    cases o with
    | none =>
      show sumEval x (pairUpF ps (some p)) = _
      rw [ih]; simp
    | some q =>
      show sumEval x (addP q p :: pairUpF ps none) = _
      rw [sumEval_cons, ih, eval_addP]; simp; ring

theorem sumEval_pairUp (ps : List CPoly) : sumEval x (pairUp ps) = sumEval x ps := by
  rw [pairUp_eq, sumEval_pairUpF]; simp

private theorem eval_foldAdd (ps : List CPoly) :
    eval x (List.rec (motive := fun _ => CPoly) [] (fun p _ r => addP p r) ps) = sumEval x ps := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    show eval x (addP p (List.rec (motive := fun _ => CPoly) [] (fun p _ r => addP p r) ps)) = _
    rw [eval_addP, ih, sumEval_cons]

theorem eval_sumRounds (n : ℕ) : ∀ ps, eval x (sumRounds n ps) = sumEval x ps := by
  induction n with
  | zero => intro ps; exact eval_foldAdd x ps
  | succ n ih =>
    intro ps
    match ps with
    | [] => rfl
    | [p] => simp; rfl
    | p :: q :: rest =>
      show eval x (sumRounds n (pairUp (p :: q :: rest))) = _
      rw [ih, sumEval_pairUp]

theorem eval_sumAll (ps : List CPoly) : eval x (sumAll ps) = sumEval x ps := eval_sumRounds x _ ps

private theorem sumEval_shifts (q p : CPoly) (h : noCarry (orAll q) (orAll p) = true) :
    ∀ q', (∀ s ∈ q', s ∈ q) →
      sumEval x (List.rec (motive := fun _ => List CPoly) [] (fun t _ r => shiftP t.1 t.2 p :: r) q') =
        eval x q' * eval x p := by
  intro q' hq'
  induction q' with
  | nil => simp
  | cons s q' ih =>
    show sumEval x (shiftP s.1 s.2 p :: _) = _
    rw [sumEval_cons, ih (fun r hr => hq' r (List.mem_cons_of_mem _ hr)),
      eval_shiftP x s.1 s.2 p (fun t ht i => noCarry_terms h (hq' s List.mem_cons_self) ht i), eval_cons]
    ring

theorem eval_mulP (q p : CPoly) (h : noCarry (orAll q) (orAll p) = true) :
    eval x (mulP q p) = eval x q * eval x p := by
  unfold mulP
  rw [eval_sumAll, sumEval_shifts x q p h q (fun _ hs => hs)]

theorem isNil_eq_true {p : CPoly} (h : isNil p = true) : p = [] := by
  cases p with
  | nil => rfl
  | cons t p => exact absurd h (by simp [isNil])

/-! ### The sum check -/

private theorem pairsOk_spec (cs : List (CPoly × CPoly)) (h : pairsOk cs = true) :
    ∀ c ∈ cs, noCarry (orAll c.1) (orAll c.2) = true := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have h' : (noCarry (orAll c.1) (orAll c.2) && pairsOk cs) = true := h
    rw [Bool.and_eq_true] at h'
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h'.1
    · exact ih h'.2 d hd

private theorem sumEval_products (cs : List (CPoly × CPoly)) (h : ∀ c ∈ cs, noCarry (orAll c.1) (orAll c.2) = true) :
    sumEval x (List.rec (motive := fun _ => List CPoly) [] (fun c _ r => mulP c.1 c.2 :: r) cs) =
      (cs.map fun c => eval x c.1 * eval x c.2).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    show sumEval x (mulP c.1 c.2 :: _) = _
    rw [sumEval_cons, ih (fun d hd => h d (List.mem_cons_of_mem _ hd)),
      eval_mulP x c.1 c.2 (h c List.mem_cons_self)]
    simp

/-- **Soundness of the sum check.** -/
theorem checkSum_sound (cs : List (CPoly × CPoly)) (h : checkSum cs = true) :
    (cs.map fun c => eval x c.1 * eval x c.2).sum = 0 := by
  have h' : (pairsOk cs && isNil (sumAll (List.rec (motive := fun _ => List CPoly) []
      (fun c _ r => mulP c.1 c.2 :: r) cs))) = true := h
  rw [Bool.and_eq_true] at h'
  rw [← sumEval_products x cs (pairsOk_spec cs h'.1), ← eval_sumAll, isNil_eq_true h'.2, eval_nil]

end QS.Cert
