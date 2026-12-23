module

public import QS.Lib.MomentFieldOrder
public import QS.Lib.MomentFieldDeriv
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Basic
import QS.Lib.MomentFieldPlace
import QS.Lib.MomentFieldValuationPole
import QS.Lib.MomentFieldValuationBridge
import QS.Lib.MomentFieldPowerCore
import QS.Lib.MomentFieldPowerRational
import QS.Lib.MomentFieldPowerField
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The power rule at a place of a function field of one variable over `ℂ`

`exists_power_rule_data` proves the content of `exists_power_rule` (`MomentFieldLocal`), in a
form that does not mention `IsPowerRule` (this file is imported by `MomentFieldLocal`).

Route (no completion, no Puiseux series):
1. `exists_uniformizer`: the orders of `L` are `σℤ`, `σ = ord τ > 0`, `τ ∈ L` (finite generation
   enters here, through the degree bound of `exists_minpoly_natDegree_le`).
2. `exists_residue`: residue field `ℂ`.
3. `ℝ(i, τ) ≤ L` is a rational function field with the power rule (`exists_zpow_mul_unit`),
   and `L` is algebraic over it (exchange).
4. For `g ∈ L` of order `0`, a separable relation over `ℝ(i, τ)` (`exists_relation`) and the
   approximations of `exists_trunc` give `ord (D g) ≥ ord (D τ)` (`ordGe_deriv_of_relation`).
5. `D τ ≠ 0` since `z` is algebraic over `ℝ(i, τ)` and `D z ≠ 0`.
6. `powerRule_of_uniformizer`.
-/

@[expose] public section

namespace QS.MomentField

open Polynomial Finset

variable {K : Type*} [Field K] [Algebra ℝ K] {D : K → K} {ord : K → ℚ}

/-- **Discreteness.** Some `τ ∈ L` of positive order divides every order of `L`. -/
theorem exists_uniformizer (hD : IsRealDeriv D) {I : K} (hDI : D I = 0)
    {L : IntermediateField ℝ K} (hIL : I ∈ L)
    (hfg : ∃ S : Set K, S.Finite ∧ L = IntermediateField.adjoin ℝ S) {z : K}
    (halg : ∀ f ∈ L, IsAlgebraic (IntermediateField.adjoin ℝ ({I, z} : Set K)) f)
    (ho : IsOrder ord)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({I} : Set K), c ≠ 0 → ord c = 0)
    (hnt : ∃ f ∈ L, f ≠ 0 ∧ ord f ≠ 0) :
    ∃ τ ∈ L, τ ≠ 0 ∧ 0 < ord τ ∧ ∀ f ∈ L, f ≠ 0 → ∃ k : ℤ, ord f = k * ord τ := by
  classical
  -- an element of positive order
  obtain ⟨t, htL, ht0, htpos⟩ : ∃ t ∈ L, t ≠ 0 ∧ 0 < ord t := by
    obtain ⟨f, hf, hf0, hfo⟩ := hnt
    rcases lt_or_gt_of_ne hfo with h | h
    · exact ⟨f⁻¹, inv_mem hf, inv_ne_zero hf0, by rw [ho.inv hf0]; linarith⟩
    · exact ⟨f, hf, hf0, h⟩
  set E := IntermediateField.adjoin ℝ ({I, t} : Set K) with hE
  have hEL : E ≤ L := by
    rw [hE, IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with rfl | hx
    · exact hIL
    · rw [Set.mem_singleton_iff.mp hx]
      exact htL
  have htr := not_isAlgebraic_of_ord_ne ho hk ht0 htpos.ne'
  have halgE : ∀ y ∈ L, IsAlgebraic E y := fun y hy =>
    isAlgebraic_exchange htr (halg t htL) (halg y hy)
  obtain ⟨n, hn⟩ := exists_minpoly_natDegree_le hEL hfg halgE
  have hEint : ∀ c ∈ E, c ≠ 0 → ∃ k : ℤ, ord c = k * ord t :=
    (powerRule_of_structure hD ho ht0 htpos
      (fun a ha ha0 => exists_zpow_mul_unit hD hDI ho hk ht0 htpos ha ha0)).1
  -- every order is in `(ord t / n!) ℤ`
  have hkey : ∀ y ∈ L, y ≠ 0 → ∃ k : ℤ, (n.factorial : ℚ) * ord y = k * ord t := by
    intro y hy hy0
    have hint := (halgE y hy).isIntegral
    set p := minpoly E y
    have hp0 : p ≠ 0 := minpoly.ne_zero hint
    have hsum : ∑ i ∈ range (p.natDegree + 1), (p.coeff i : K) * y ^ i = 0 := by
      have := minpoly.aeval E y
      rw [aeval_eq_sum_range] at this
      simpa [Algebra.smul_def] using this
    have hne : ∃ i ∈ range (p.natDegree + 1), (p.coeff i : K) * y ^ i ≠ 0 := by
      refine ⟨p.natDegree, Finset.self_mem_range_succ _, mul_ne_zero ?_ (pow_ne_zero _ hy0)⟩
      have : p.coeff p.natDegree ≠ 0 := by
        rw [coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr hp0
      exact fun h => this (Subtype.ext h)
    obtain ⟨i, hi, j, hj, hij, hbi, hbj, hord⟩ := ho.exists_tie _ _ hsum hne
    have hci : (p.coeff i : K) ≠ 0 := left_ne_zero_of_mul hbi
    have hcj : (p.coeff j : K) ≠ 0 := left_ne_zero_of_mul hbj
    obtain ⟨ki, hki⟩ := hEint _ (p.coeff i).2 hci
    obtain ⟨kj, hkj⟩ := hEint _ (p.coeff j).2 hcj
    rw [ho.mul _ _ hci (pow_ne_zero _ hy0), ho.mul _ _ hcj (pow_ne_zero _ hy0), ho.pow hy0,
      ho.pow hy0, hki, hkj] at hord
    have hi' : i ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans (hn y hy)
    have hj' : j ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (hn y hy)
    set d : ℤ := (i : ℤ) - j with hd
    have hd0 : d ≠ 0 := by omega
    have hdvd : d ∣ (n.factorial : ℤ) := by
      rw [← Int.natAbs_dvd]
      exact Int.natCast_dvd_natCast.mpr
        (Nat.dvd_factorial (Int.natAbs_pos.mpr hd0) (by omega))
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨m * (kj - ki), ?_⟩
    have hm' : (n.factorial : ℚ) = (d : ℚ) * m := by exact_mod_cast hm
    have hdq : (d : ℚ) = (i : ℚ) - j := by rw [hd]; push_cast; ring
    rw [hm', hdq]
    push_cast
    linear_combination (m : ℚ) * hord
  -- the least positive order
  have hδ : 0 < ord t / n.factorial := div_pos htpos (by exact_mod_cast n.factorial_pos)
  set δ := ord t / n.factorial with hδdef
  have hfac : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hmul : ∀ y ∈ L, y ≠ 0 → ∃ k : ℤ, ord y = k * δ := fun y hy hy0 => by
    obtain ⟨k, hk'⟩ := hkey y hy hy0
    refine ⟨k, ?_⟩
    rw [hδdef]
    field_simp
    linarith
  have hex : ∃ k : ℕ, 0 < k ∧ ∃ y ∈ L, y ≠ 0 ∧ ord y = k * δ :=
    ⟨n.factorial, n.factorial_pos, t, htL, ht0, by rw [hδdef]; field_simp⟩
  set k0 := Nat.find hex with hk0
  obtain ⟨hk0pos, τ, hτL, hτ0, hτo⟩ := Nat.find_spec hex
  have hσ : 0 < ord τ := by
    rw [hτo]
    exact mul_pos (by exact_mod_cast hk0pos) hδ
  refine ⟨τ, hτL, hτ0, hσ, fun f hf hf0 => ?_⟩
  obtain ⟨k, hk'⟩ := hmul f hf hf0
  have hk0z : (0 : ℤ) < k0 := by exact_mod_cast hk0pos
  set q := k / (k0 : ℤ)
  set r := k % (k0 : ℤ)
  have hqr : k = (k0 : ℤ) * q + r := (Int.mul_ediv_add_emod k k0).symm
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hk0z.ne'
  have hrk : r < k0 := Int.emod_lt_of_pos _ hk0z
  have hτq : τ ^ q ≠ 0 := zpow_ne_zero q hτ0
  have hgo : ord (f / τ ^ q) = r * δ := by
    rw [ho.div hf0 hτq, ho.zpow hτ0, hk', hτo, hqr]
    push_cast
    ring
  have hr : r = 0 := by
    by_contra hr
    have hrpos : 0 < r.toNat := by omega
    have hlt : r.toNat < k0 := by omega
    refine Nat.find_min hex hlt ⟨hrpos, f / τ ^ q, div_mem hf (zpow_mem hτL q),
      div_ne_zero hf0 hτq, ?_⟩
    rw [hgo]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hr0).symm
  refine ⟨q, ?_⟩
  rw [hk', hτo, hqr, hr]
  push_cast
  ring

/-- **The residue field is `ℂ`.** Every `g ∈ L` of order `≥ 0` is congruent to a constant modulo
`τ`. Otherwise every nonzero `q ∈ ℂ[X]` has `ord q(g) = 0` (split `q`), `ord` is trivial on
`ℝ(i, g)`, and `τ`, algebraic over `ℝ(i, g)` by exchange, would have order `0`. -/
theorem exists_residue {I : K} (hI : I ^ 2 = -1) {L : IntermediateField ℝ K} (hIL : I ∈ L)
    {z : K} (halg : ∀ f ∈ L, IsAlgebraic (IntermediateField.adjoin ℝ ({I, z} : Set K)) f)
    (ho : IsOrder ord)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({I} : Set K), c ≠ 0 → ord c = 0) {τ : K}
    (hτL : τ ∈ L) (hτ0 : τ ≠ 0) (hσ : 0 < ord τ)
    (hdisc : ∀ f ∈ L, f ≠ 0 → ∃ k : ℤ, ord f = k * ord τ) :
    ∀ g ∈ L, OrdGe ord g 0 →
      ∃ c ∈ IntermediateField.adjoin ℝ ({I} : Set K), OrdGe ord (g - c) (ord τ) := by
  set A := IntermediateField.adjoin ℝ ({I} : Set K) with hA
  have hAL : A ≤ L := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hIL)
  intro g hg hg0
  by_contra hcon
  push Not at hcon
  have hc0 : ∀ c ∈ A, OrdGe ord c 0 := fun c hc => by
    by_cases h : c = 0
    · exact Or.inl h
    · exact Or.inr (hk c hc h).ge
  have hunit : ∀ c ∈ A, g - c ≠ 0 ∧ ord (g - c) = 0 := by
    intro c hc
    have h1 := hcon c hc
    have hne : g - c ≠ 0 := fun h => h1 (Or.inl h)
    refine ⟨hne, le_antisymm ?_ ?_⟩
    · by_contra hpos
      push Not at hpos
      obtain ⟨k, hk'⟩ := hdisc (g - c) (sub_mem hg (hAL hc)) hne
      rw [hk'] at hpos
      have hk1 : (0 : ℚ) < k := by
        by_contra h
        push Not at h
        nlinarith
      have hk1' : (1 : ℚ) ≤ k := by
        have : (0 : ℤ) < k := by exact_mod_cast hk1
        have : (1 : ℤ) ≤ k := by omega
        exact_mod_cast this
      exact h1 (Or.inr (by rw [hk']; nlinarith))
    · rcases ho.ge_sub hg0 (hc0 c hc) with h | h
      · exact absurd h hne
      · exact h
  -- the polynomials in `g`
  have hAC := isAlgClosed_adjoin_I hI
  have hpoly : ∀ (m : ℕ) (Q : A[X]), Q.natDegree = m → Q ≠ 0 →
      aeval g Q ≠ 0 ∧ ord (aeval g Q) = 0 := by
    intro m
    induction m with
    | zero =>
      intro Q hQd hQ0
      have hc : Q.coeff 0 ≠ 0 := by
        intro h
        apply hQ0
        rw [eq_C_of_natDegree_eq_zero hQd, h, map_zero]
      have hc' : (Q.coeff 0 : K) ≠ 0 := fun h => hc (Subtype.ext h)
      rw [eq_C_of_natDegree_eq_zero hQd, aeval_C, IntermediateField.algebraMap_apply]
      exact ⟨hc', hk _ (Q.coeff 0).2 hc'⟩
    | succ m ih =>
      intro Q hQd hQ0
      have hdeg : Q.degree ≠ 0 := by
        rw [degree_eq_natDegree hQ0, hQd]
        exact_mod_cast Nat.succ_ne_zero m
      obtain ⟨r, hr⟩ := @IsAlgClosed.exists_root A _ hAC Q hdeg
      set Q1 := Q /ₘ (X - Polynomial.C r) with hQ1
      have hQ : (X - Polynomial.C r) * Q1 = Q := mul_divByMonic_eq_iff_isRoot.mpr hr
      have hQ1d : Q1.natDegree = m := by
        rw [hQ1, natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C, hQd]
        rfl
      have hQ10 : Q1 ≠ 0 := by
        intro h
        rw [h, mul_zero] at hQ
        exact hQ0 hQ.symm
      obtain ⟨h1, h2⟩ := ih Q1 hQ1d hQ10
      obtain ⟨h3, h4⟩ := hunit r r.2
      have e : aeval g Q = (g - r) * aeval g Q1 := by
        conv_lhs => rw [← hQ]
        rw [map_mul, map_sub, aeval_X, aeval_C, IntermediateField.algebraMap_apply]
      rw [e]
      exact ⟨mul_ne_zero h3 h1, by rw [ho.mul _ _ h3 h1, h4, h2, add_zero]⟩
  have htrans : ¬IsAlgebraic A g := by
    rintro ⟨Q, hQ0, hQ⟩
    exact (hpoly _ Q rfl hQ0).1 hQ
  have hkE : ∀ c ∈ IntermediateField.adjoin ℝ ({I, g} : Set K), c ≠ 0 → ord c = 0 := by
    intro c hc hc0'
    obtain ⟨r, s, rfl⟩ := (mem_adjoin_pair_iff c).mp hc
    have hs : aeval g s ≠ 0 := fun h => hc0' (by rw [h, div_zero])
    have hr : aeval g r ≠ 0 := fun h => hc0' (by rw [h, zero_div])
    have hr' : r ≠ 0 := by
      rintro rfl
      exact hr (map_zero _)
    have hs' : s ≠ 0 := by
      rintro rfl
      exact hs (map_zero _)
    rw [ho.div hr hs, (hpoly _ r rfl hr').2, (hpoly _ s rfl hs').2, sub_zero]
  have hτalg := isAlgebraic_exchange htrans (halg g hg) (halg τ hτL)
  have := ho.ord_eq_zero_of_isAlgebraic_of_mem hkE hτ0 hτalg
  linarith

/-- **A separable relation with coefficients of order `≥ 0`.** The minimal polynomial over `F`,
divided by a coefficient of least order. -/
theorem exists_relation [CharZero K] (ho : IsOrder ord) {F : IntermediateField ℝ K} {g : K}
    (hg : IsAlgebraic F g) :
    ∃ (n : ℕ) (a : ℕ → K), (∀ i, a i ∈ F) ∧ (∀ i, OrdGe ord (a i) 0) ∧
      ∑ i ∈ range n, a i * g ^ i = 0 ∧ ∑ i ∈ range n, (i : K) * a i * g ^ (i - 1) ≠ 0 := by
  classical
  have hint := hg.isIntegral
  have hsep : (minpoly F g).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  set P := (minpoly F g).map (algebraMap F K) with hPdef
  have hP0 : P ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have hPe : P.eval g = 0 := by
    rw [hPdef, eval_map_algebraMap]
    exact minpoly.aeval F g
  have hPd : P.derivative.eval g ≠ 0 := by
    rw [hPdef, derivative_map, eval_map_algebraMap]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval F g)
  have hcoef : ∀ i, P.coeff i ∈ F := fun i => by
    rw [hPdef, coeff_map, IntermediateField.algebraMap_apply]
    exact ((minpoly F g).coeff i).2
  set n := P.natDegree + 1 with hn
  have hsum : ∑ i ∈ range n, P.coeff i * g ^ i = 0 := by
    rw [← eval_eq_sum_range]
    exact hPe
  have hsum' : ∑ i ∈ range n, (i : K) * P.coeff i * g ^ (i - 1) ≠ 0 := by
    have e : P.derivative.eval g = ∑ i ∈ range n, (i : K) * P.coeff i * g ^ (i - 1) := by
      rw [derivative_eval, sum_over_range]
      · exact Finset.sum_congr rfl fun i _ => by ring
      · intro i
        simp
    rw [← e]
    exact hPd
  have hlead : P.coeff P.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hP0
  obtain ⟨i0, hi0, hmin⟩ := ((range n).filter fun i => P.coeff i ≠ 0).exists_min_image
    (fun i => ord (P.coeff i)) ⟨P.natDegree, Finset.mem_filter.mpr
      ⟨Finset.self_mem_range_succ _, hlead⟩⟩
  rw [Finset.mem_filter] at hi0
  set c0 := P.coeff i0 with hc0def
  have hc0 : c0 ≠ 0 := hi0.2
  refine ⟨n, fun i => P.coeff i / c0, fun i => div_mem (hcoef i) (hcoef i0), fun i => ?_, ?_, ?_⟩
  · show OrdGe ord (P.coeff i / c0) 0
    by_cases hci : P.coeff i = 0
    · rw [hci, zero_div]
      exact OrdGe.zero _
    · have hin : i ∈ range n := by
        rw [Finset.mem_range]
        by_contra h
        exact hci (coeff_eq_zero_of_natDegree_lt (by omega))
      refine Or.inr ?_
      rw [ho.div hci hc0]
      linarith [hmin i (Finset.mem_filter.mpr ⟨hin, hci⟩)]
  · have e : ∑ i ∈ range n, P.coeff i / c0 * g ^ i = (∑ i ∈ range n, P.coeff i * g ^ i) / c0 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    show ∑ i ∈ range n, P.coeff i / c0 * g ^ i = 0
    rw [e, hsum, zero_div]
  · have e : ∑ i ∈ range n, (i : K) * (P.coeff i / c0) * g ^ (i - 1) =
        (∑ i ∈ range n, (i : K) * P.coeff i * g ^ (i - 1)) / c0 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    show ∑ i ∈ range n, (i : K) * (P.coeff i / c0) * g ^ (i - 1) ≠ 0
    rw [e]
    exact div_ne_zero hsum' hc0

/-- If `z` is algebraic over `ℝ(I, τ)`, `D I = 0` and `D z ≠ 0`, then `D τ ≠ 0`. -/
theorem deriv_ne_zero_of_isAlgebraic [CharZero K] (hD : IsRealDeriv D) {I τ z : K}
    (hDI : D I = 0) (hz : IsAlgebraic (IntermediateField.adjoin ℝ ({I, τ} : Set K)) z)
    (hDz : D z ≠ 0) : D τ ≠ 0 := by
  intro hDτ
  set E := IntermediateField.adjoin ℝ ({I, τ} : Set K)
  have hkill : ∀ c ∈ E, D c = 0 := fun c hc => hD.eq_zero_of_mem_adjoin (fun s hs => by
      rcases hs with rfl | hs
      · exact hDI
      · rw [Set.mem_singleton_iff.mp hs]
        exact hDτ) hc
  have hint := hz.isIntegral
  have hsep : (minpoly E z).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have e := hD.aeval_of_const hkill (minpoly E z) z
  rw [minpoly.aeval, hD.zero] at e
  exact hDz ((mul_eq_zero.mp e.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval E z)))

/-- The hypothesis `D I = 0` of `exists_power_rule` is redundant: `2 I · D I = D(I²) = D(-1) = 0`. -/
theorem IsRealDeriv.deriv_eq_zero_of_sq_eq_neg_one [CharZero K] (hD : IsRealDeriv D) {I : K}
    (hI : I ^ 2 = -1) : D I = 0 := by
  have h := hD.sq I
  rw [hI, hD.neg, hD.one, neg_zero] at h
  have hI0 : I ≠ 0 := by
    rintro rfl
    norm_num at hI
  exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero two_ne_zero hI0)

/-- **The power rule at a place** (the content of `exists_power_rule`). -/
theorem exists_power_rule_data [CharZero K] (hD : IsRealDeriv D) {I : K} (hI : I ^ 2 = -1)
    (hDI : D I = 0) {L : IntermediateField ℝ K} (hIL : I ∈ L)
    (hfg : ∃ S : Set K, S.Finite ∧ L = IntermediateField.adjoin ℝ S) {z : K}
    (hzL : z ∈ L) (hDz : D z ≠ 0)
    (halg : ∀ f ∈ L, IsAlgebraic (IntermediateField.adjoin ℝ ({I, z} : Set K)) f)
    (ho : IsOrder ord)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({I} : Set K), c ≠ 0 → ord c = 0)
    (hnt : ∃ f ∈ L, f ≠ 0 ∧ ord f ≠ 0) :
    ∃ (u : K) (θ σ : ℚ), 0 < σ ∧ u ≠ 0 ∧ ord u = -θ ∧
      ∀ f ∈ L, f ≠ 0 → OrdGe ord (D f - (ord f : K) * u * f) (ord f - θ + σ) := by
  obtain ⟨τ, hτL, hτ0, hσ, hdisc⟩ := exists_uniformizer hD hDI hIL hfg halg ho hk hnt
  set E := IntermediateField.adjoin ℝ ({I, τ} : Set K) with hE
  have hEL : E ≤ L := by
    rw [hE, IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with rfl | hx
    · exact hIL
    · rw [Set.mem_singleton_iff.mp hx]
      exact hτL
  have hτE : τ ∈ E := IntermediateField.subset_adjoin ℝ _ (by simp)
  obtain ⟨-, hF, hF0⟩ := powerRule_of_structure hD ho hτ0 hσ (F := (E : Set K))
    (fun a ha ha0 => exists_zpow_mul_unit hD hDI ho hk hτ0 hσ ha ha0)
  have htr := not_isAlgebraic_of_ord_ne ho hk hτ0 hσ.ne'
  have halgE : ∀ y ∈ L, IsAlgebraic E y := fun y hy =>
    isAlgebraic_exchange htr (halg τ hτL) (halg y hy)
  have hDτ : D τ ≠ 0 := deriv_ne_zero_of_isAlgebraic hD hDI (halgE z hzL) hDz
  have hAE : IntermediateField.adjoin ℝ ({I} : Set K) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (IntermediateField.subset_adjoin ℝ _ (by simp)))
  have hres' : ∀ g ∈ L, OrdGe ord g 0 → ∃ c ∈ E, OrdGe ord c 0 ∧ OrdGe ord (g - c) (ord τ) := by
    intro g hg hg0
    obtain ⟨c, hc, hgc⟩ := exists_residue hI hIL halg ho hk hτL hτ0 hσ hdisc g hg hg0
    refine ⟨c, hAE hc, ?_, hgc⟩
    by_cases h : c = 0
    · exact Or.inl h
    · exact Or.inr (hk c hc h).ge
  have htr' := exists_trunc ho hEL hτE hτ0 hσ hres'
  have hcont : ∀ g ∈ L, g ≠ 0 → ord g = 0 → OrdGe ord (D g) (ord (D τ)) := by
    intro g hg _ hgo
    obtain ⟨n, a, haF, ha0, hP, hP'⟩ := exists_relation ho (halgE g hg)
    exact ordGe_deriv_of_relation hD ho hσ hF hF0 (fun N => htr' N g hg (Or.inr hgo.ge)) haF ha0
      hP hP'
  have hσK : ord ((ord τ : ℚ) : K) = 0 := by
    have e : ((ord τ : ℚ) : K) = algebraMap ℝ K (ord τ : ℝ) := by rw [map_ratCast]
    exact hk _ (by rw [e]; exact IntermediateField.algebraMap_mem _ _)
      (Rat.cast_ne_zero.mpr hσ.ne')
  obtain ⟨h1, h2, h3, h4⟩ := powerRule_of_uniformizer hD ho hτL hτ0 hσ hDτ hσK hdisc hcont
  exact ⟨_, _, _, h1, h2, h3, h4⟩

end QS.MomentField
