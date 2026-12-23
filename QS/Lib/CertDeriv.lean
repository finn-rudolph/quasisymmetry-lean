module

public import QS.Lib.CertCheck
public import QS.Lib.CertSum
public import QS.Lib.CertUnit
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Soundness of the derivation check. The product rule for encoded monomials gives the partial
derivative and Euler operator of `derivP`, then the derivative at depth `k`.

The variant `checkDeriv_sound_supp` requires `δ (x j) = 0` only for the constant variables `j`
occurring in `P` or `B`. Thus the top of a jet chain may move. -/

public section

namespace QS.Cert

/-! ### Removing one unit from a code -/

theorem unit_le_of_digit {m j : ℕ} (h : digit m j ≠ 0) : 256 ^ j ≤ m := by
  by_contra hlt
  exact h (by unfold digit; rw [Nat.div_eq_of_lt (Nat.lt_of_not_le hlt)])

theorem sub_unit_add {m j : ℕ} (h : digit m j ≠ 0) : m - 256 ^ j + 256 ^ j = m :=
  Nat.sub_add_cancel (unit_le_of_digit h)

theorem digit_sub_lt {m j : ℕ} (h : digit m j ≠ 0) : digit (m - 256 ^ j) j < 255 := by
  have h1 := digit_add_unit (m - 256 ^ j) j
  rw [sub_unit_add h] at h1
  have h2 := digit_lt (m - 256 ^ j) j
  by_contra h3
  have h4 : digit (m - 256 ^ j) j = 255 := by omega
  rw [h4] at h1
  exact h h1

theorem digit_sub_unit {m j : ℕ} (h : digit m j ≠ 0) (i : ℕ) :
    digit (m - 256 ^ j) i = if i = j then digit m j - 1 else digit m i := by
  have hd := digit_sub_lt h
  have hnc : ∀ i, digit (m - 256 ^ j) i + digit (256 ^ j) i < 256 := fun i => by
    rw [digit_unit]
    split_ifs with hi
    · subst hi; omega
    · simpa using digit_lt _ i
  have h1 := digit_add (m - 256 ^ j) (256 ^ j) hnc i
  rw [sub_unit_add h, digit_unit] at h1
  split_ifs at h1 ⊢ with hi
  · subst hi; omega
  · omega

theorem mono_sub_unit {A : Type*} [CommMonoid A] (x : ℕ → A) {m j : ℕ} (h : digit m j ≠ 0) :
    mono x m = mono x (m - 256 ^ j) * x j := by
  conv_lhs => rw [← sub_unit_add h]
  exact mono_add_unit x _ j (digit_sub_lt h)

/-! ### The product rule -/

variable {A : Type*} [CommRing A]

theorem deriv_prod_pow (δ : Derivation ℤ A A) (x : ℕ → A) (e : ℕ → ℕ) (N : ℕ) :
    δ (∏ i ∈ Finset.range N, x i ^ e i) =
      ∑ j ∈ Finset.range N,
        (e j : A) * (∏ i ∈ Finset.range N, x i ^ (if i = j then e i - 1 else e i)) * δ (x j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : ∀ j ∈ Finset.range N,
        (e j : A) * (∏ i ∈ Finset.range (N + 1), x i ^ (if i = j then e i - 1 else e i)) * δ (x j) =
          x N ^ e N * ((e j : A) * (∏ i ∈ Finset.range N, x i ^ (if i = j then e i - 1 else e i)) *
            δ (x j)) := by
      intro j hj
      rw [Finset.prod_range_succ, ite_eq_right (by simp at hj; omega)]
      ring
    have h2 : (∏ i ∈ Finset.range (N + 1), x i ^ (if i = N then e i - 1 else e i)) =
        (∏ i ∈ Finset.range N, x i ^ e i) * x N ^ (e N - 1) := by
      rw [Finset.prod_range_succ, ite_eq_left rfl]
      congr 1
      exact Finset.prod_congr rfl (fun i hi => by rw [ite_eq_right (by simp at hi; omega)])
    rw [Finset.prod_range_succ, Derivation.leibniz, Derivation.leibniz_pow, ih, Finset.sum_range_succ,
      Finset.sum_congr rfl h1, ← Finset.mul_sum, h2, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
    ring

/-- The product rule for the monomial of a code. -/
theorem deriv_mono (δ : Derivation ℤ A A) (x : ℕ → A) (m : ℕ) :
    δ (mono x m) = ∑ j ∈ Finset.range m, (digit m j : A) * mono x (dropVar m j) * δ (x j) := by
  rw [show mono x m = ∏ i ∈ Finset.range m, x i ^ digit m i from rfl, deriv_prod_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hd : digit m j = 0
  · simp [hd]
  · rw [dropVar, ite_eq_right hd, mono_eq_prod x (N := m) (Nat.sub_le _ _)]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [digit_sub_unit hd]
    split_ifs with hi
    · subst hi; rfl
    · rfl

/-- The product rule over any range that contains every nonzero digit. -/
theorem deriv_mono_of_le (δ : Derivation ℤ A A) (x : ℕ → A) {m : ℕ} {T : Finset ℕ}
    (hT : Finset.range m ⊆ T) :
    δ (mono x m) = ∑ j ∈ T, (digit m j : A) * mono x (dropVar m j) * δ (x j) := by
  rw [deriv_mono]
  refine Finset.sum_subset hT fun j _ hj => ?_
  rw [digit_eq_zero_of_le (by simpa using hj)]
  simp

/-! ### One component -/

/-- The bias of `derivVar` for variable `j`: `0` if digit `j` of `B` is zero, else `k` times it. -/
def biasOf (B k j : ℕ) : ℕ := if digit B j = 0 then 0 else k * digit B j

/-- The shift of `derivVar` for variable `j`: `256 ^ j` if digit `j` of `B` is zero, else `0`. -/
def subOf (B j : ℕ) : ℕ := if digit B j = 0 then 256 ^ j else 0

theorem derivVar_eq (B k j : ℕ) (p : CPoly) :
    derivVar B k j p = derivP (256 ^ j) (biasOf B k j) (subOf B j) p := by
  show (bif Nat.beq (digit B j) 0 then derivP (256 ^ j) 0 (256 ^ j) p
    else derivP (256 ^ j) (k * digit B j) 0 p) = _
  unfold biasOf subOf
  cases hB : Nat.beq (digit B j) 0
  · rw [Bool.cond_false, ite_eq_right (Nat.ne_of_beq_eq_false hB), ite_eq_right (Nat.ne_of_beq_eq_false hB)]
  · rw [Bool.cond_true, ite_eq_left (Nat.eq_of_beq_eq_true hB), ite_eq_left (Nat.eq_of_beq_eq_true hB)]

theorem derivP_cons (u b sub : ℕ) (t : ℤ × ℕ) (p : CPoly) :
    derivP u b sub (t :: p) =
      bif Nat.beq (Nat.mod (Nat.div t.2 u) 256) b then derivP u b sub p
      else (Int.mul t.1 (Int.subNatNat (Nat.mod (Nat.div t.2 u) 256) b), Nat.sub t.2 sub) ::
        derivP u b sub p := rfl

theorem eval_derivP (x : ℕ → A) (u b sub : ℕ) (p : CPoly) :
    eval x (derivP u b sub p) =
      (p.map fun t => (t.1 : A) * (((t.2 / u % 256 : ℕ) : A) - (b : A)) * mono x (t.2 - sub)).sum := by
  induction p with
  | nil => simp [derivP]
  | cons t p ih =>
    rw [derivP_cons, List.map_cons, List.sum_cons]
    cases hb : Nat.beq (Nat.mod (Nat.div t.2 u) 256) b
    · rw [Bool.cond_false, eval_cons, ih]
      rw [show ((Int.mul t.1 (Int.subNatNat (Nat.mod (Nat.div t.2 u) 256) b), Nat.sub t.2 sub).1 : ℤ) =
        t.1 * ((t.2 / u % 256 : ℕ) - (b : ℤ)) from by rw [← Int.subNatNat_eq_coe]; rfl,
        Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      rfl
    · have hb' : t.2 / u % 256 = b := Nat.eq_of_beq_eq_true hb
      rw [Bool.cond_true, ih, hb', sub_self, mul_zero, zero_mul, zero_add]

theorem mem_derivP {u b sub : ℕ} {p : CPoly} {s : ℤ × ℕ} (hs : s ∈ derivP u b sub p) :
    ∃ t ∈ p, s.2 = t.2 - sub ∧ t.2 / u % 256 ≠ b := by
  induction p with
  | nil => simp [derivP] at hs
  | cons t p ih =>
    rw [derivP_cons] at hs
    cases hb : Nat.beq (Nat.mod (Nat.div t.2 u) 256) b
    · rw [hb, Bool.cond_false] at hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨t, List.mem_cons_self, rfl, Nat.ne_of_beq_eq_false hb⟩
      · obtain ⟨t', ht', h1, h2⟩ := ih hs
        exact ⟨t', List.mem_cons_of_mem _ ht', h1, h2⟩
    · rw [hb, Bool.cond_true] at hs
      obtain ⟨t', ht', h1, h2⟩ := ih hs
      exact ⟨t', List.mem_cons_of_mem _ ht', h1, h2⟩

/-- Every code of the derivative part is digitwise at most a code of `p`. -/
theorem digit_le_of_mem_derivVar {B k j : ℕ} {p : CPoly} {s : ℤ × ℕ} (hs : s ∈ derivVar B k j p) :
    ∃ t ∈ p, ∀ i, digit s.2 i ≤ digit t.2 i := by
  rw [derivVar_eq] at hs
  obtain ⟨t, ht, h1, h2⟩ := mem_derivP hs
  refine ⟨t, ht, fun i => ?_⟩
  rw [h1]
  unfold subOf biasOf at *
  split_ifs at h2 ⊢ with hB
  · have hd : digit t.2 j ≠ 0 := h2
    rw [digit_sub_unit hd]
    split_ifs with hi
    · subst hi; omega
    · exact le_refl _
  · simp

/-- The value of one component's part at one code: `(d - bias) * mono (m - sub) * F`. -/
theorem term_identity (δ : Derivation ℤ A A) (x : ℕ → A) (B k j m : ℕ) (Fv : A)
    (hF : Fv = mono x (dropVar B j) * δ (x j)) :
    (((m / 256 ^ j % 256 : ℕ) : A) - (biasOf B k j : A)) * mono x (m - subOf B j) * Fv =
      ((digit m j : A) * mono x B * mono x (dropVar m j) -
        (k : A) * (digit B j : A) * mono x m * mono x (dropVar B j)) * δ (x j) := by
  rw [show m / 256 ^ j % 256 = digit m j from rfl, hF]
  unfold biasOf subOf dropVar
  by_cases hB : digit B j = 0
  · rw [ite_eq_left hB, ite_eq_left hB, ite_eq_left hB, hB]
    by_cases hm : digit m j = 0
    · rw [hm]; simp
    · rw [ite_eq_right hm]; push_cast; ring
  · rw [ite_eq_right hB, ite_eq_right hB, ite_eq_right hB, Nat.sub_zero]
    by_cases hm : digit m j = 0
    · rw [hm]; push_cast; ring
    · rw [ite_eq_right hm, mono_sub_unit x hB, mono_sub_unit x hm]
      push_cast
      ring

/-! ### The components -/

private theorem compsOk_spec (p : CPoly) (comps : List (ℕ × CPoly)) :
    ∀ lo, compsOk p comps lo = true →
      (∀ c ∈ comps, lo ≤ c.1) ∧ (comps.map Prod.fst).Pairwise (· < ·) ∧
        ∀ c ∈ comps, noCarry (orAll p) (orAll c.2) = true := by
  induction comps with
  | nil => intro lo _; simp
  | cons c comps ih =>
    intro lo h
    have h' : (Nat.ble lo c.1 && noCarry (orAll p) (orAll c.2) && compsOk p comps (Nat.succ c.1)) = true := h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    obtain ⟨g1, g2, g3⟩ := ih _ h3
    refine ⟨fun d hd => ?_, ?_, fun d hd => ?_⟩
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact h1
      · have := g1 d hd; omega
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun a ha => ?_, g2⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
      have := g1 d hd; omega
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact h2
      · exact g3 d hd

/-- The value of `derivD`: the sum over the components of the part times the component. -/
private theorem eval_derivD (x : ℕ → A) (B k : ℕ) (comps : List (ℕ × CPoly)) (p : CPoly)
    (hc : ∀ c ∈ comps, noCarry (orAll p) (orAll c.2) = true) :
    eval x (derivD B k comps p) = (comps.map fun c => eval x (derivVar B k c.1 p) * eval x c.2).sum := by
  unfold derivD
  rw [eval_sumAll]
  induction comps with
  | nil => simp
  | cons c comps ih =>
    rw [List.map_cons, List.sum_cons, ← ih (fun d hd => hc d (List.mem_cons_of_mem _ hd))]
    show sumEval x (List.rec (motive := fun _ => List CPoly) _
      (fun t _ r' => shiftP t.1 t.2 (derivVar B k c.1 p) :: r') c.2) = _
    have key : ∀ F : CPoly, (∀ f ∈ F, f ∈ c.2) → ∀ rest : List CPoly,
        sumEval x (List.rec (motive := fun _ => List CPoly) rest
          (fun t _ r' => shiftP t.1 t.2 (derivVar B k c.1 p) :: r') F) =
          eval x (derivVar B k c.1 p) * eval x F + sumEval x rest := by
      intro F hF rest
      induction F with
      | nil => simp
      | cons f F ihF =>
        show sumEval x (shiftP f.1 f.2 (derivVar B k c.1 p) :: _) = _
        rw [sumEval_cons, ihF (fun g hg => hF g (List.mem_cons_of_mem _ hg)), eval_cons]
        rw [eval_shiftP x f.1 f.2 _ (fun s hs i => ?_)]
        · ring
        · obtain ⟨t, ht, hle⟩ := digit_le_of_mem_derivVar hs
          have h1 := noCarry_terms (hc c List.mem_cons_self) ht (hF f List.mem_cons_self) i
          have h2 := hle i
          omega
    exact key c.2 (fun f hf => hf) _

/-- The derivative of a value of a polynomial: `δ (eval p)` is the sum of its coefficients times the
derivatives of its monomials. -/
private theorem deriv_eval (δ : Derivation ℤ A A) (x : ℕ → A) (p : CPoly) :
    δ (eval x p) = (p.map fun t => (t.1 : A) * δ (mono x t.2)).sum := by
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [eval_cons, map_add, ih, List.map_cons, List.sum_cons, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have : δ (t.1 : A) = 0 := by
      rw [← map_intCast (algebraMap ℤ A)]
      exact δ.map_algebraMap t.1
    rw [this, mul_zero, add_zero]

/-- The identity for one monomial: the sum over the components equals `β δ(mono m) - k mono m δ β`. -/
private theorem monomial_identity (δ : Derivation ℤ A A) (x : ℕ → A) (B k : ℕ) (comps : List (ℕ × CPoly))
    (hnd : (comps.map Prod.fst).Nodup)
    (hF : ∀ c ∈ comps, eval x c.2 = mono x (dropVar B c.1) * δ (x c.1))
    (hz : ∀ j, j ∉ comps.map Prod.fst → δ (x j) = 0) (m : ℕ) :
    (comps.map fun c => (((m / 256 ^ c.1 % 256 : ℕ) : A) - (biasOf B k c.1 : A)) *
        mono x (m - subOf B c.1) * eval x c.2).sum =
      mono x B * δ (mono x m) - (k : A) * mono x m * δ (mono x B) := by
  set g : ℕ → A := fun j => ((digit m j : A) * mono x B * mono x (dropVar m j) -
    (k : A) * (digit B j : A) * mono x m * mono x (dropVar B j)) * δ (x j) with hg
  have hl : (comps.map fun c => (((m / 256 ^ c.1 % 256 : ℕ) : A) - (biasOf B k c.1 : A)) *
      mono x (m - subOf B c.1) * eval x c.2).sum = ((comps.map Prod.fst).map g).sum := by
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    exact term_identity δ x B k c.1 m (eval x c.2) (hF c hc)
  set S := (comps.map Prod.fst).toFinset
  set T := Finset.range (m + B)
  have hS : ((comps.map Prod.fst).map g).sum = ∑ j ∈ S, g j := (List.sum_toFinset g hnd).symm
  have hT : mono x B * δ (mono x m) - (k : A) * mono x m * δ (mono x B) = ∑ j ∈ T, g j := by
    rw [deriv_mono_of_le δ x (T := T) (Finset.range_subset_range.mpr (Nat.le_add_right m B)),
      deriv_mono_of_le δ x (T := T) (Finset.range_subset_range.mpr (Nat.le_add_left B m)),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hg]
    ring
  have hST : ∑ j ∈ S, g j = ∑ j ∈ S ∪ T, g j := by
    refine Finset.sum_subset Finset.subset_union_left fun j _ hj => ?_
    have : δ (x j) = 0 := hz j (by simpa [S] using hj)
    simp [hg, this]
  have hTS : ∑ j ∈ T, g j = ∑ j ∈ S ∪ T, g j := by
    refine Finset.sum_subset Finset.subset_union_right fun j _ hj => ?_
    have hj' : m + B ≤ j := by simpa [T] using hj
    rw [hg]
    simp only
    rw [digit_eq_zero_of_le (by omega : m ≤ j), digit_eq_zero_of_le (by omega : B ≤ j)]
    simp
  rw [hl, hS, hT, hST, hTS]

/-- The derivative parts summed over the components, term by term of `p`. -/
private theorem sum_derivVar (x : ℕ → A) (B k : ℕ) (comps : List (ℕ × CPoly)) (p : CPoly) :
    (comps.map fun c => eval x (derivVar B k c.1 p) * eval x c.2).sum =
      (p.map fun t => (t.1 : A) * (comps.map fun c => (((t.2 / 256 ^ c.1 % 256 : ℕ) : A) -
        (biasOf B k c.1 : A)) * mono x (t.2 - subOf B c.1) * eval x c.2).sum).sum := by
  induction p with
  | nil =>
    simp only [derivVar_eq, eval_derivP, List.map_nil, List.sum_nil, zero_mul]
    induction comps with
    | nil => rfl
    | cons c comps ih => rw [List.map_cons, List.sum_cons, ih, add_zero]
  | cons t p ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [derivVar_eq, eval_derivP, List.map_cons, List.sum_cons]
    clear ih
    induction comps with
    | nil => simp
    | cons c comps ihc =>
      simp only [List.map_cons, List.sum_cons]
      rw [ihc]
      ring

private theorem sum_terms (δ : Derivation ℤ A A) (x : ℕ → A) (β dβ : A) (k : ℕ) (p : CPoly) :
    (p.map fun t => (t.1 : A) * (β * δ (mono x t.2) - (k : A) * mono x t.2 * dβ)).sum =
      β * δ (eval x p) - (k : A) * eval x p * dβ := by
  rw [deriv_eval]
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, eval_cons]
    ring

/-- **Soundness of the derivation check.** -/
theorem checkDeriv_sound (B k : ℕ) (comps : List (ℕ × CPoly)) (P Q : CPoly)
    (h : checkDeriv B k comps P Q = true) (x : ℕ → A) (δ : Derivation ℤ A A)
    (hF : ∀ c ∈ comps, eval x c.2 = mono x (dropVar B c.1) * δ (x c.1))
    (hz : ∀ j, j ∉ comps.map Prod.fst → δ (x j) = 0) :
    eval x Q = mono x B * δ (eval x P) - (k : A) * eval x P * δ (mono x B) := by
  have h' : (compsOk P comps 0 && isNil (addP (derivD B k comps P) (negP Q))) = true := h
  rw [Bool.and_eq_true] at h'
  obtain ⟨_, hpw, hnc⟩ := compsOk_spec P comps 0 h'.1
  have hnd : (comps.map Prod.fst).Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  have h0 := congrArg (eval x) (isNil_eq_true h'.2)
  rw [eval_addP, eval_negP, eval_nil, eval_derivD x B k comps P hnc, sum_derivVar] at h0
  simp only [monomial_identity δ x B k comps hnd hF hz] at h0
  rw [sum_terms δ x (mono x B) (δ (mono x B)) k P] at h0
  linear_combination -h0

/-! ### Restricting the hypothesis on constant variables to the support -/

/-- `monomial_identity` with `δ (x j) = 0` required only where digit `j` of `m` or of `B` is nonzero. -/
private theorem monomial_identity_supp (δ : Derivation ℤ A A) (x : ℕ → A) (B k : ℕ)
    (comps : List (ℕ × CPoly)) (hnd : (comps.map Prod.fst).Nodup)
    (hF : ∀ c ∈ comps, eval x c.2 = mono x (dropVar B c.1) * δ (x c.1)) (m : ℕ)
    (hz : ∀ j, j ∉ comps.map Prod.fst → (digit m j ≠ 0 ∨ digit B j ≠ 0) → δ (x j) = 0) :
    (comps.map fun c => (((m / 256 ^ c.1 % 256 : ℕ) : A) - (biasOf B k c.1 : A)) *
        mono x (m - subOf B c.1) * eval x c.2).sum =
      mono x B * δ (mono x m) - (k : A) * mono x m * δ (mono x B) := by
  set g : ℕ → A := fun j => ((digit m j : A) * mono x B * mono x (dropVar m j) -
    (k : A) * (digit B j : A) * mono x m * mono x (dropVar B j)) * δ (x j) with hg
  have hl : (comps.map fun c => (((m / 256 ^ c.1 % 256 : ℕ) : A) - (biasOf B k c.1 : A)) *
      mono x (m - subOf B c.1) * eval x c.2).sum = ((comps.map Prod.fst).map g).sum := by
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    exact term_identity δ x B k c.1 m (eval x c.2) (hF c hc)
  set S := (comps.map Prod.fst).toFinset
  set T := Finset.range (m + B)
  have hS : ((comps.map Prod.fst).map g).sum = ∑ j ∈ S, g j := (List.sum_toFinset g hnd).symm
  have hT : mono x B * δ (mono x m) - (k : A) * mono x m * δ (mono x B) = ∑ j ∈ T, g j := by
    rw [deriv_mono_of_le δ x (T := T) (Finset.range_subset_range.mpr (Nat.le_add_right m B)),
      deriv_mono_of_le δ x (T := T) (Finset.range_subset_range.mpr (Nat.le_add_left B m)),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hg]
    ring
  have hST : ∑ j ∈ S, g j = ∑ j ∈ S ∪ T, g j := by
    refine Finset.sum_subset Finset.subset_union_left fun j _ hj => ?_
    have hjS : j ∉ comps.map Prod.fst := by simpa [S] using hj
    by_cases hd : digit m j = 0 ∧ digit B j = 0
    · simp [hg, hd.1, hd.2]
    · have : δ (x j) = 0 := hz j hjS (by omega)
      simp [hg, this]
  have hTS : ∑ j ∈ T, g j = ∑ j ∈ S ∪ T, g j := by
    refine Finset.sum_subset Finset.subset_union_right fun j _ hj => ?_
    have hj' : m + B ≤ j := by simpa [T] using hj
    rw [hg]
    simp only
    rw [digit_eq_zero_of_le (by omega : m ≤ j), digit_eq_zero_of_le (by omega : B ≤ j)]
    simp
  rw [hl, hS, hT, hST, hTS]

/-- **Soundness of the derivation check, with constants only where they occur.** As `checkDeriv_sound`,
but `δ (x j) = 0` is needed only for the variables `j` outside the components that occur in `P` or in `B`
(digit `j` of `orAll P` or of `B` nonzero). The other variables may have any derivative, as the top variable
of a truncated jet chain does. -/
theorem checkDeriv_sound_supp (B k : ℕ) (comps : List (ℕ × CPoly)) (P Q : CPoly)
    (h : checkDeriv B k comps P Q = true) (x : ℕ → A) (δ : Derivation ℤ A A)
    (hF : ∀ c ∈ comps, eval x c.2 = mono x (dropVar B c.1) * δ (x c.1))
    (hz : ∀ j, j ∉ comps.map Prod.fst → (digit (orAll P) j ≠ 0 ∨ digit B j ≠ 0) → δ (x j) = 0) :
    eval x Q = mono x B * δ (eval x P) - (k : A) * eval x P * δ (mono x B) := by
  have h' : (compsOk P comps 0 && isNil (addP (derivD B k comps P) (negP Q))) = true := h
  rw [Bool.and_eq_true] at h'
  obtain ⟨_, hpw, hnc⟩ := compsOk_spec P comps 0 h'.1
  have hnd : (comps.map Prod.fst).Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  have h0 := congrArg (eval x) (isNil_eq_true h'.2)
  rw [eval_addP, eval_negP, eval_nil, eval_derivD x B k comps P hnc, sum_derivVar] at h0
  have hmap : (P.map fun t => (t.1 : A) * (comps.map fun c => (((t.2 / 256 ^ c.1 % 256 : ℕ) : A) -
      (biasOf B k c.1 : A)) * mono x (t.2 - subOf B c.1) * eval x c.2).sum) =
      P.map fun t => (t.1 : A) * (mono x B * δ (mono x t.2) - (k : A) * mono x t.2 * δ (mono x B)) := by
    refine List.map_congr_left fun t ht => ?_
    rw [monomial_identity_supp δ x B k comps hnd hF t.2 fun j hj hd => hz j hj ?_]
    have := digit_le_orAll ht j
    omega
  rw [hmap, sum_terms δ x (mono x B) (δ (mono x B)) k P] at h0
  linear_combination -h0

end QS.Cert
