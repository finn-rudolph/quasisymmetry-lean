module

public import QS.Lib.MomentFieldOrder
public import QS.Lib.MomentFieldDeriv
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import QS.Lib.MomentFieldPlace
import QS.Lib.MomentFieldValuationPole
import QS.Lib.MomentFieldPowerCore
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The power rule on `ℂ(τ)`

Let `ord` be an order of `K` trivial on `ℝ(i)` with `σ = ord τ > 0`. On the rational function
field `ℝ(i, τ)`, every nonzero `a` is `τ^m b` with `ord b = 0` and `ord (D b) ≥ ord (D τ)`
(`exists_zpow_mul_unit`): `a = r(τ)/s(τ)`, `r, s ∈ ℂ[X]`, and a polynomial with nonzero constant
term is a unit whose derivative `q'(τ) Dτ` has order `≥ ord Dτ`.

`powerRule_of_structure` turns such a decomposition on any intermediate field `F` into the three
facts used by `ordGe_deriv_of_relation`: orders in `σℤ`, the weak power rule
`ord (D a) ≥ ord a + ord Dτ - σ`, and `ord (D a) ≥ ord Dτ` for `ord a ≥ 0`.
-/

@[expose] public section

namespace QS.MomentField

open Polynomial

variable {K : Type*} [Field K] [Algebra ℝ K]

/-- The elements of `ℝ(I, τ)` are the quotients `r(τ)/s(τ)` with `r, s ∈ ℝ(I)[X]`. -/
theorem mem_adjoin_pair_iff {I τ : K} (a : K) :
    a ∈ IntermediateField.adjoin ℝ ({I, τ} : Set K) ↔
      ∃ r s : (IntermediateField.adjoin ℝ ({I} : Set K))[X], a = aeval τ r / aeval τ s := by
  have h := IntermediateField.adjoin_adjoin_left ℝ ({I} : Set K) ({τ} : Set K)
  rw [Set.singleton_union] at h
  rw [← h, IntermediateField.mem_restrictScalars]
  exact IntermediateField.mem_adjoin_simple_iff _ a

variable {D : K → K} {ord : K → ℚ} {I : K}

/-- A polynomial over `ℝ(I)` at an element of order `≥ 0` has order `≥ 0`. -/
theorem ge_aeval_zero (ho : IsOrder ord)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({I} : Set K), c ≠ 0 → ord c = 0) {τ : K}
    (hτ0 : τ ≠ 0) (hσ : 0 ≤ ord τ) (p : (IntermediateField.adjoin ℝ ({I} : Set K))[X]) :
    OrdGe ord (aeval τ p) 0 := by
  rw [aeval_eq_sum_range]
  refine ho.ge_sum _ _ fun i _ => ?_
  rw [Algebra.smul_def]
  by_cases hc : p.coeff i = 0
  · rw [hc, map_zero, zero_mul]
    exact OrdGe.zero _
  · have hc' : algebraMap _ K (p.coeff i) ≠ 0 := (_root_.map_ne_zero _).mpr hc
    refine Or.inr ?_
    rw [ho.mul _ _ hc' (pow_ne_zero _ hτ0), ho.pow hτ0, IntermediateField.algebraMap_apply,
      hk _ (p.coeff i).2 (by simpa using hc')]
    have : (0 : ℚ) ≤ i * ord τ := mul_nonneg (Nat.cast_nonneg i) hσ
    linarith

/-- A polynomial with nonzero constant term, at `τ` of positive order: a unit whose derivative
has order `≥ ord Dτ`. -/
theorem aeval_unit (hD : IsRealDeriv D) (hDI : D I = 0) (ho : IsOrder ord)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({I} : Set K), c ≠ 0 → ord c = 0) {τ : K}
    (hτ0 : τ ≠ 0) (hσ : 0 < ord τ) {q : (IntermediateField.adjoin ℝ ({I} : Set K))[X]}
    (hq : q.coeff 0 ≠ 0) :
    aeval τ q ≠ 0 ∧ ord (aeval τ q) = 0 ∧ OrdGe ord (D (aeval τ q)) (ord (D τ)) := by
  have e : aeval τ q = algebraMap _ K (q.coeff 0) + aeval τ (divX q) * τ := by
    conv_lhs => rw [← divX_mul_X_add q]
    rw [map_add, map_mul, aeval_X, aeval_C, add_comm]
  have hc0 : algebraMap _ K (q.coeff 0) ≠ 0 := (_root_.map_ne_zero _).mpr hq
  have hco : ord (algebraMap _ K (q.coeff 0)) = 0 := by
    rw [IntermediateField.algebraMap_apply]
    exact hk _ (q.coeff 0).2 (by simpa using hc0)
  have hrest : OrdGe ord (aeval τ (divX q) * τ) (ord τ) :=
    (ho.ge_mul (ge_aeval_zero ho hk hτ0 hσ.le _) (OrdGe.of_eq rfl)).mono (by linarith)
  obtain ⟨h1, h2⟩ := ho.add_exact hc0 hco hrest hσ
  rw [← e] at h1 h2
  refine ⟨h1, h2, ?_⟩
  have hC : ∀ c ∈ IntermediateField.adjoin ℝ ({I} : Set K), D c = 0 := fun c hc =>
    hD.eq_zero_of_mem_adjoin (fun s hs => by rw [Set.mem_singleton_iff.mp hs]; exact hDI) hc
  rw [hD.aeval_of_const hC q τ]
  exact (ho.ge_mul (ge_aeval_zero ho hk hτ0 hσ.le _) (Or.inr le_rfl)).mono (by linarith)

/-- `q(τ) = τ^t q₁(τ)` with `q₁(0) ≠ 0`. -/
theorem exists_aeval_eq_pow_mul {τ : K} {q : (IntermediateField.adjoin ℝ ({I} : Set K))[X]}
    (hq : q ≠ 0) :
    ∃ (t : ℕ) (q1 : (IntermediateField.adjoin ℝ ({I} : Set K))[X]),
      q1.coeff 0 ≠ 0 ∧ aeval τ q = τ ^ t * aeval τ q1 := by
  obtain ⟨q1, h1, h2⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq 0
  refine ⟨rootMultiplicity 0 q, q1, ?_, ?_⟩
  · rw [map_zero, sub_zero, X_dvd_iff] at h2
    exact h2
  · conv_lhs => rw [h1]
    simp

/-- **`ℂ(τ)` at `τ = 0`.** Every nonzero element of `ℝ(I, τ)` is `τ^m b` with `ord b = 0` and
`ord (D b) ≥ ord (D τ)`. -/
theorem exists_zpow_mul_unit (hD : IsRealDeriv D) (hDI : D I = 0) (ho : IsOrder ord)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({I} : Set K), c ≠ 0 → ord c = 0) {τ : K}
    (hτ0 : τ ≠ 0) (hσ : 0 < ord τ) {a : K} (ha : a ∈ IntermediateField.adjoin ℝ ({I, τ} : Set K))
    (ha0 : a ≠ 0) :
    ∃ (m : ℤ) (b : K), a = τ ^ m * b ∧ b ≠ 0 ∧ ord b = 0 ∧ OrdGe ord (D b) (ord (D τ)) := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_pair_iff a).mp ha
  have hs : aeval τ s ≠ 0 := fun h => ha0 (by rw [h, div_zero])
  have hr : aeval τ r ≠ 0 := fun h => ha0 (by rw [h, zero_div])
  have hr' : r ≠ 0 := by
    rintro rfl
    exact hr (map_zero _)
  have hs' : s ≠ 0 := by
    rintro rfl
    exact hs (map_zero _)
  obtain ⟨tr, r1, hr1, er⟩ := exists_aeval_eq_pow_mul (τ := τ) hr'
  obtain ⟨ts, s1, hs1, es⟩ := exists_aeval_eq_pow_mul (τ := τ) hs'
  obtain ⟨P0, Po, PD⟩ := aeval_unit hD hDI ho hk hτ0 hσ hr1
  obtain ⟨Q0, Qo, QD⟩ := aeval_unit hD hDI ho hk hτ0 hσ hs1
  refine ⟨(tr : ℤ) - ts, aeval τ r1 / aeval τ s1, ?_, div_ne_zero P0 Q0, ?_, ?_⟩
  · rw [er, es, zpow_sub₀ hτ0, zpow_natCast, zpow_natCast]
    field_simp
  · rw [ho.div P0 Q0, Po, Qo]
    ring
  · rw [hD.div Q0]
    have h1 : OrdGe ord (D (aeval τ r1) * aeval τ s1) (ord (D τ)) :=
      (ho.ge_mul PD (OrdGe.of_eq Qo)).mono (by linarith)
    have h2 : OrdGe ord (aeval τ r1 * D (aeval τ s1)) (ord (D τ)) :=
      (ho.ge_mul (OrdGe.of_eq Po) QD).mono (by linarith)
    refine (ho.ge_div (ho.ge_sub h1 h2) (pow_ne_zero 2 Q0)).mono ?_
    rw [ho.pow Q0, Qo]
    simp

/-- **From the decomposition `a = τ^m b` to the power rule facts on `F`.** -/
theorem powerRule_of_structure (hD : IsRealDeriv D) (ho : IsOrder ord) {τ : K} (hτ0 : τ ≠ 0)
    (hσ : 0 < ord τ) {F : Set K}
    (hst : ∀ a ∈ F, a ≠ 0 →
      ∃ (m : ℤ) (b : K), a = τ ^ m * b ∧ b ≠ 0 ∧ ord b = 0 ∧ OrdGe ord (D b) (ord (D τ))) :
    (∀ a ∈ F, a ≠ 0 → ∃ k : ℤ, ord a = k * ord τ) ∧
      (∀ a ∈ F, a ≠ 0 → OrdGe ord (D a) (ord a + ord (D τ) - ord τ)) ∧
      (∀ a ∈ F, OrdGe ord a 0 → OrdGe ord (D a) (ord (D τ))) := by
  have hord : ∀ (m : ℤ) (b : K), b ≠ 0 → ord b = 0 → ord (τ ^ m * b) = m * ord τ :=
    fun m b hb hbo => by rw [ho.mul _ _ (zpow_ne_zero m hτ0) hb, ho.zpow hτ0, hbo, add_zero]
  have hint : ∀ m : ℤ, OrdGe ord (m : K) 0 := fun m => by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · simpa using ho.ge_natCast n
    · simpa using ho.ge_neg (ho.ge_natCast n)
  -- `D (τ^m b) = m τ^m/τ Dτ b + τ^m Db`
  have hDa : ∀ (m : ℤ) (b : K), D (τ ^ m * b) = (m : K) * (τ ^ m / τ) * D τ * b + τ ^ m * D b :=
    fun m b => by
      rw [hD.mul, hD.zpow hτ0]
      ring
  have hsecond : ∀ (m : ℤ) (b : K), OrdGe ord (D b) (ord (D τ)) →
      OrdGe ord (τ ^ m * D b) (m * ord τ + ord (D τ)) := fun m b hb =>
    ho.ge_mul (OrdGe.of_eq (ho.zpow hτ0 m)) hb
  have hfirst : ∀ (m : ℤ) (b : K), ord b = 0 →
      OrdGe ord ((m : K) * (τ ^ m / τ) * D τ * b) ((m - 1) * ord τ + ord (D τ)) :=
    fun m b hbo => by
      have h1 : ord (τ ^ m / τ) = (m - 1) * ord τ := by
        rw [ho.div (zpow_ne_zero m hτ0) hτ0, ho.zpow hτ0]
        ring
      exact (ho.ge_mul (ho.ge_mul (ho.ge_mul (hint m) (OrdGe.of_eq h1)) (Or.inr le_rfl))
        (OrdGe.of_eq hbo)).mono (by linarith)
  refine ⟨fun a ha ha0 => ?_, fun a ha ha0 => ?_, fun a ha ha0 => ?_⟩
  · obtain ⟨m, b, rfl, hb, hbo, -⟩ := hst a ha ha0
    exact ⟨m, hord m b hb hbo⟩
  · obtain ⟨m, b, rfl, hb, hbo, hDb⟩ := hst a ha ha0
    rw [hDa, hord m b hb hbo]
    exact ho.ge_add ((hfirst m b hbo).mono (by linarith))
      ((hsecond m b hDb).mono (by linarith))
  · by_cases hz : a = 0
    · rw [hz, hD.zero]
      exact OrdGe.zero _
    obtain ⟨m, b, rfl, hb, hbo, hDb⟩ := hst a ha hz
    have hm : (0 : ℚ) ≤ m := by
      rcases ha0 with h | h
      · exact absurd h hz
      · rw [hord m b hb hbo] at h
        exact nonneg_of_mul_nonneg_left h hσ
    rw [hDa]
    by_cases hm0 : m = 0
    · subst hm0
      simpa using hsecond 0 b hDb
    · have hm1 : (1 : ℚ) ≤ m := by
        have : (0 : ℤ) ≤ m := by exact_mod_cast hm
        have : (1 : ℤ) ≤ m := by omega
        exact_mod_cast this
      have hσ' : 0 ≤ ((m : ℚ) - 1) * ord τ := mul_nonneg (by linarith) hσ.le
      have hσ'' : 0 ≤ (m : ℚ) * ord τ := mul_nonneg hm hσ.le
      exact ho.ge_add ((hfirst m b hbo).mono (by linarith)) ((hsecond m b hDb).mono (by linarith))

end QS.MomentField
