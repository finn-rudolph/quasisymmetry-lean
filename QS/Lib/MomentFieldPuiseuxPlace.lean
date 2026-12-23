module

public import QS.Lib.MomentFieldPuiseuxExtend
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import QS.Lib.MomentFieldValuationBridge
import QS.Lib.MomentFieldValuationPole
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The place over `z = ∞` of `k̄(z, h)`

For `ordGe_derivOn_core` (`MomentFieldPuiseuxCore`). `ord` is an order of `K` trivial on `k`
with `ord z = -1`, `h` is algebraic over `k(z)`, `k̄` (`algClosure k`) the elements algebraic
over `k`, `E₁ = k̄(z, h)`.

* `acl`: the algebraic closure operator of `K/ℝ` (Mathlib's algebraic matroid), with exchange
  (`acl_exchange`), as in `isAlgebraic_exchange`.
* `exists_uniformizer_core`: `E₁` has a uniformizer `π`, `ord π = 1/e`, all orders multiples of
  `ord π` (`exists_uniformizer`: ties in minimal polynomials of bounded degree over
  `k̄(z)`, whose orders are integers).
* `exists_residue_core` (`K` algebraically closed): the residue field of `E₁` is `k̄`
  (`exists_residue`: otherwise `ord` is trivial on `k̄(g)`, over which `z` is algebraic).
* `exists_relation_core`: a separable relation over `k(π)` with coefficients of order `≥ 0`
  (exchange: `z` is algebraic over `k(π)`; `exists_relation`).
-/

@[expose] public section

namespace QS.MomentField.Puiseux

open Polynomial Finset

variable {K : Type*} [Field K] [Algebra ℝ K]

/-- The elements of `K` algebraic over `k`. -/
noncomputable abbrev algClosure (k : IntermediateField ℝ K) : IntermediateField ℝ K :=
  (algebraicClosure k K).restrictScalars ℝ

theorem mem_algClosure {k : IntermediateField ℝ K} {x : K} :
    x ∈ algClosure k ↔ IsAlgebraic k x := by
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

theorem le_algClosure (k : IntermediateField ℝ K) : k ≤ algClosure k := fun x hx =>
  mem_algClosure.mpr (by simpa using isAlgebraic_algebraMap (R := k) (A := K) ⟨x, hx⟩)

theorem isAlgebraic_of_le {k L : IntermediateField ℝ K} (hle : k ≤ L) {x : K}
    (hx : IsAlgebraic k x) : IsAlgebraic L x := by
  obtain ⟨p, hp0, hpx⟩ := hx
  refine ⟨p.map (IntermediateField.inclusion hle).toRingHom,
    (Polynomial.map_ne_zero_iff (IntermediateField.inclusion hle).toRingHom.injective).mpr hp0, ?_⟩
  rw [aeval_def, eval₂_map]
  exact hpx

omit [Algebra ℝ K] in
theorem ord_zpow {ord : K → ℚ} (ho : IsOrder ord) {a : K} (ha : a ≠ 0) (j : ℤ) :
    ord (a ^ j) = j * ord a := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · rw [zpow_natCast, ho.pow ha]
    push_cast
    ring
  · rw [zpow_neg, zpow_natCast, ho.inv (pow_ne_zero _ ha), ho.pow ha]
    push_cast
    ring

/-! ### The algebraic closure operator -/

/-- `x ∈ acl s` iff `x` is algebraic over `ℝ(s)`. -/
noncomputable abbrev acl (s : Set K) : Set K := (AlgebraicIndependent.matroid ℝ K).closure s

theorem mem_acl (s : Set K) (x : K) : x ∈ acl s ↔ IsAlgebraic (IntermediateField.adjoin ℝ s) x := by
  rw [acl, AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe,
    Subalgebra.mem_algebraicClosure, IntermediateField.isAlgebraic_adjoin_iff]

theorem subset_acl (s : Set K) : s ⊆ acl s :=
  (AlgebraicIndependent.matroid ℝ K).subset_closure s (Set.subset_univ _)

theorem acl_mono {s t : Set K} (h : s ⊆ t) : acl s ⊆ acl t :=
  (AlgebraicIndependent.matroid ℝ K).closure_subset_closure h

theorem acl_subset_of_subset {s t : Set K} (h : s ⊆ acl t) : acl s ⊆ acl t :=
  Matroid.closure_subset_closure_of_subset_closure h

theorem acl_exchange {s : Set K} {e f : K} (he : e ∈ acl (insert f s)) (hne : e ∉ acl s) :
    f ∈ acl (insert e s) :=
  (Matroid.closure_exchange ⟨he, hne⟩).1

theorem adjoin_subset_acl (s : Set K) : (IntermediateField.adjoin ℝ s : Set K) ⊆ acl s :=
  fun x hx => (mem_acl s x).mpr (by
    simpa using isAlgebraic_algebraMap (R := IntermediateField.adjoin ℝ s) (A := K) ⟨x, hx⟩)

theorem mem_acl_coe_iff {k : IntermediateField ℝ K} {x : K} :
    x ∈ acl (k : Set K) ↔ x ∈ algClosure k := by
  rw [mem_acl, IntermediateField.adjoin_self, mem_algClosure]

theorem acl_algClosure {k : IntermediateField ℝ K} : acl (algClosure k : Set K) ⊆ acl k :=
  acl_subset_of_subset fun _ hc => mem_acl_coe_iff.mpr hc

/-- `k̄(z, h)` is algebraic over `k(z)`. -/
theorem adjoin_subset_acl_of_isAlgebraic {k : IntermediateField ℝ K} {z h : K}
    (halg : IsAlgebraic (IntermediateField.adjoin ℝ (insert z (k : Set K))) h) :
    (IntermediateField.adjoin ℝ (insert h (insert z (algClosure k : Set K))) : Set K) ⊆
      acl (insert z (k : Set K)) := by
  intro y hy
  refine acl_subset_of_subset ?_ (adjoin_subset_acl _ hy)
  rintro x (rfl | rfl | hx)
  · exact (mem_acl _ _).mpr halg
  · exact subset_acl _ (Set.mem_insert _ _)
  · exact acl_mono (Set.subset_insert _ _) (mem_acl_coe_iff.mpr hx)

/-! ### Ties and relations -/

omit [Algebra ℝ K] in
/-- **Tie** (`IsOrder.exists_tie`). A vanishing finite sum with a nonzero term has two
distinct nonzero terms of equal order. -/
theorem exists_tie {ord : K → ℚ} (ho : IsOrder ord) {ι : Type*} (s : Finset ι) (b : ι → K)
    (hsum : ∑ i ∈ s, b i = 0) (hne : ∃ i ∈ s, b i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ b i ≠ 0 ∧ b j ≠ 0 ∧ ord (b i) = ord (b j) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i1, hi1, hb1⟩ := hne
  obtain ⟨i0, hi0, hmin⟩ := (s.filter fun i => b i ≠ 0).exists_min_image (fun i => ord (b i))
    ⟨i1, Finset.mem_filter.mpr ⟨hi1, hb1⟩⟩
  rw [Finset.mem_filter] at hi0
  have hsplit : ∑ i ∈ s, b i = b i0 + ∑ i ∈ s.erase i0, b i :=
    (Finset.add_sum_erase s b hi0.1).symm
  set others := (s.erase i0).filter fun i => b i ≠ 0
  by_cases hoth : others.Nonempty
  · obtain ⟨j0, hj0, hjmin⟩ := others.exists_min_image (fun i => ord (b i)) hoth
    rw [Finset.mem_filter, Finset.mem_erase] at hj0
    have hlt : ord (b i0) < ord (b j0) := by
      have hle := hmin j0 (Finset.mem_filter.mpr ⟨hj0.1.2, hj0.2⟩)
      have hne := hcon i0 hi0.1 j0 hj0.1.2 (Ne.symm hj0.1.1) hi0.2 hj0.2
      exact lt_of_le_of_ne hle hne
    have hrest : OrdGe ord (∑ i ∈ s.erase i0, b i) (ord (b j0)) := by
      refine ho.ge_sum _ _ fun i hi => ?_
      by_cases hbi : b i = 0
      · exact Or.inl hbi
      · exact Or.inr (hjmin i (Finset.mem_filter.mpr ⟨hi, hbi⟩))
    have := (ho.add_exact hi0.2 rfl hrest hlt).1
    rw [← hsplit] at this
    exact this hsum
  · have hz : ∑ i ∈ s.erase i0, b i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      by_contra hbi
      exact hoth ⟨i, Finset.mem_filter.mpr ⟨hi, hbi⟩⟩
    rw [hsplit, hz, add_zero] at hsum
    exact hi0.2 hsum

/-- **A separable relation with coefficients of order `≥ 0`** (`exists_relation`). -/
theorem exists_relation' [CharZero K] {ord : K → ℚ} (ho : IsOrder ord)
    {F : IntermediateField ℝ K} {g : K} (hg : IsAlgebraic F g) :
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

/-! ### The three properties of the place -/

/-- **A separable relation over `k(π)`.** `π` is transcendental over `k` (positive order), so by
exchange `z`, hence all of `k̄(z, h)`, is algebraic over `k(π)`. -/
theorem exists_relation_core [CharZero K] {k : IntermediateField ℝ K} {z h : K}
    (halg : IsAlgebraic (IntermediateField.adjoin ℝ (insert z (k : Set K))) h)
    {ord : K → ℚ} (ho : IsOrder ord) (hk : ∀ c ∈ k, c ≠ 0 → ord c = 0) {π : K}
    (hπ : π ∈ IntermediateField.adjoin ℝ (insert h (insert z (algClosure k : Set K))))
    (hπ0 : π ≠ 0) (hσ : 0 < ord π) :
    ∀ g ∈ IntermediateField.adjoin ℝ (insert h (insert z (algClosure k : Set K))),
      ∃ (n : ℕ) (a : ℕ → K), (∀ i, a i ∈ IntermediateField.adjoin ℝ (insert π (k : Set K))) ∧
        (∀ i, OrdGe ord (a i) 0) ∧ ∑ i ∈ range n, a i * g ^ i = 0 ∧
        ∑ i ∈ range n, (i : K) * a i * g ^ (i - 1) ≠ 0 := by
  intro g hg
  have hE₁ := adjoin_subset_acl_of_isAlgebraic halg
  have hπk : π ∉ acl (k : Set K) := fun h' =>
    hσ.ne' (ho.ord_eq_zero_of_isAlgebraic_of_mem hk hπ0
      (mem_algClosure.mp (mem_acl_coe_iff.mp h')))
  have hz : z ∈ acl (insert π (k : Set K)) := acl_exchange (hE₁ hπ) hπk
  have hsub : insert z (k : Set K) ⊆ acl (insert π (k : Set K)) := by
    rintro x (rfl | hx)
    · exact hz
    · exact subset_acl _ (Set.mem_insert_of_mem _ hx)
  have hg' : g ∈ acl (insert π (k : Set K)) := acl_subset_of_subset hsub (hE₁ hg)
  exact exists_relation' ho ((mem_acl _ _).mp hg')

/-- **The residue field of `k̄(z, h)` is `k̄`** (`K` algebraically closed; `exists_residue`).
Otherwise `ord (g - c) = 0` for all `c ∈ k̄`, so `ord Q(g) = 0` for every
nonzero `Q ∈ k̄[X]` (`Q` splits over `k̄`), `ord` is trivial on `k̄(g)`, and `z`, algebraic over
`k̄(g)` by exchange, would have order `0`. -/
theorem exists_residue_core [IsAlgClosed K] [CharZero K] {k : IntermediateField ℝ K} {z h : K}
    (halg : IsAlgebraic (IntermediateField.adjoin ℝ (insert z (k : Set K))) h)
    {ord : K → ℚ} (ho : IsOrder ord) (hk : ∀ c ∈ k, c ≠ 0 → ord c = 0) (hz : ord z = -1)
    (hz0 : z ≠ 0) :
    ∀ g ∈ IntermediateField.adjoin ℝ (insert h (insert z (algClosure k : Set K))),
      OrdGe ord g 0 → ∃ c ∈ algClosure k, g - c = 0 ∨ 0 < ord (g - c) := by
  intro g hg hg0
  set kb := algClosure k with hkbdef
  by_contra hcon
  push Not at hcon
  have hkb : ∀ c ∈ kb, c ≠ 0 → ord c = 0 := fun c hc hc0 =>
    ho.ord_eq_zero_of_isAlgebraic_of_mem hk hc0 (mem_algClosure.mp hc)
  have hc0 : ∀ c ∈ kb, OrdGe ord c 0 := fun c hc => by
    by_cases h0 : c = 0
    · exact Or.inl h0
    · exact Or.inr (hkb c hc h0).ge
  have hunit : ∀ c ∈ kb, g - c ≠ 0 ∧ ord (g - c) = 0 := by
    intro c hc
    obtain ⟨hne, hle⟩ := hcon c hc
    refine ⟨hne, le_antisymm hle ?_⟩
    rcases ho.ge_sub hg0 (hc0 c hc) with h0 | h0
    · exact absurd h0 hne
    · exact h0
  -- roots of polynomials over `k̄` lie in `k̄`
  have hroot : ∀ Q : kb[X], Q ≠ 0 → Q.degree ≠ 0 → ∃ r : kb, Q.IsRoot r := by
    intro Q hQ0 hQ
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Q.map (algebraMap kb K)) (by rwa [degree_map])
    have hr' : aeval r Q = 0 := by
      rw [aeval_def, ← eval_map]
      exact hr
    have h1 : r ∈ acl (kb : Set K) := (mem_acl _ _).mpr (by
      rw [IntermediateField.adjoin_self]
      exact ⟨Q, hQ0, hr'⟩)
    have hrkb : r ∈ kb := mem_acl_coe_iff.mp (acl_algClosure h1)
    refine ⟨⟨r, hrkb⟩, ?_⟩
    have e : aeval r Q = algebraMap kb K (Q.eval ⟨r, hrkb⟩) := by
      rw [aeval_def]
      exact eval₂_at_apply (algebraMap kb K) (⟨r, hrkb⟩ : kb)
    rw [e] at hr'
    exact (algebraMap kb K).injective (by rw [hr', map_zero])
  have hpoly : ∀ (m : ℕ) (Q : kb[X]), Q.natDegree = m → Q ≠ 0 →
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
      exact ⟨hc', hkb _ (Q.coeff 0).2 hc'⟩
    | succ m ih =>
      intro Q hQd hQ0
      have hdeg : Q.degree ≠ 0 := by
        rw [degree_eq_natDegree hQ0, hQd]
        exact_mod_cast Nat.succ_ne_zero m
      obtain ⟨r, hr⟩ := hroot Q hQ0 hdeg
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
  -- `ord` is trivial on `k̄(g)`
  have hkE : ∀ c ∈ IntermediateField.adjoin ℝ (insert g (kb : Set K)), c ≠ 0 → ord c = 0 := by
    intro c hc hc0'
    obtain ⟨p, q, hq, rfl⟩ := exists_rep_of_mem_adjoin_insert hc
    have hp : p ≠ 0 := by
      rintro rfl
      exact hc0' (by rw [map_zero, zero_div])
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hq (map_zero _)
    rw [ho.div (hpoly _ p rfl hp).1 hq, (hpoly _ p rfl hp).2, (hpoly _ q rfl hq0).2, sub_zero]
  -- exchange
  have hgkb : g ∉ acl (kb : Set K) := fun h' =>
    (hcon g (mem_acl_coe_iff.mp (acl_algClosure h'))).1 (sub_self g)
  have hgz : g ∈ acl (insert z (kb : Set K)) :=
    acl_mono (Set.insert_subset_insert (le_algClosure k)) (adjoin_subset_acl_of_isAlgebraic halg hg)
  have hzg : z ∈ acl (insert g (kb : Set K)) := acl_exchange hgz hgkb
  have := ho.ord_eq_zero_of_isAlgebraic_of_mem hkE hz0 ((mem_acl _ _).mp hzg)
  rw [hz] at this
  norm_num at this

/-- **Discreteness at the place** (`exists_uniformizer`). Orders on `k̄(z)` are integers
(`IsOrder.ord_aeval`); every `y ∈ E₁ = k̄(z)(h)` has a minimal polynomial over `k̄(z)` of degree
`≤ n = [E₁ : k̄(z)]`, whose tie gives `n! · ord y ∈ ℤ`; the least positive order is `ord π`, and
`ord z⁻¹ = 1` forces `ord π = 1/e`. -/
theorem exists_uniformizer_core [CharZero K] {k : IntermediateField ℝ K} {z h : K}
    (halg : IsAlgebraic (IntermediateField.adjoin ℝ (insert z (k : Set K))) h)
    {ord : K → ℚ} (ho : IsOrder ord) (hk : ∀ c ∈ k, c ≠ 0 → ord c = 0) (hz : ord z = -1)
    (hz0 : z ≠ 0) :
    ∃ π ∈ IntermediateField.adjoin ℝ (insert h (insert z (algClosure k : Set K))), π ≠ 0 ∧
      ∃ e : ℕ, 0 < e ∧ ord π = 1 / e ∧
        ∀ g ∈ IntermediateField.adjoin ℝ (insert h (insert z (algClosure k : Set K))), g ≠ 0 →
          ∃ j : ℤ, ord g = j * ord π := by
  classical
  set kb := algClosure k with hkbdef
  set E₁ := IntermediateField.adjoin ℝ (insert h (insert z (kb : Set K))) with hE₁
  set B := IntermediateField.adjoin ℝ (insert z (kb : Set K)) with hB
  have hkb : ∀ c ∈ kb, c ≠ 0 → ord c = 0 := fun c hc hc0 =>
    ho.ord_eq_zero_of_isAlgebraic_of_mem hk hc0 (mem_algClosure.mp hc)
  -- orders on `k̄(z)` are integers
  have hBint : ∀ b ∈ B, b ≠ 0 → ∃ j : ℤ, ord b = j := by
    intro b hb hb0
    obtain ⟨p, q, hq, rfl⟩ := exists_rep_of_mem_adjoin_insert hb
    have hp : p ≠ 0 := by
      rintro rfl
      exact hb0 (by rw [map_zero, zero_div])
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hq (map_zero _)
    have hk' : ∀ c : kb, c ≠ 0 → ord (algebraMap kb K c) = 0 := fun c hc =>
      hkb c c.2 (fun h' => hc (Subtype.ext h'))
    obtain ⟨hp1, hp2⟩ := ho.ord_aeval hk' hz0 hz hp
    obtain ⟨hq1, hq2⟩ := ho.ord_aeval hk' hz0 hz hq0
    refine ⟨(q.natDegree : ℤ) - p.natDegree, ?_⟩
    rw [ho.div hp1 hq1, hp2, hq2]
    push_cast
    ring
  -- `E₁ ⊆ k̄(z)(h)`, finite over `k̄(z)`
  have hhB : IsAlgebraic B h := isAlgebraic_of_le
    (IntermediateField.adjoin.mono _ _ _ (Set.insert_subset_insert (le_algClosure k))) halg
  set M := IntermediateField.adjoin B ({h} : Set K) with hM
  set n := Module.finrank B M with hn
  have hE₁M : ∀ y ∈ E₁, y ∈ M := by
    intro y hy
    have hle : E₁ ≤ M.restrictScalars ℝ := by
      rw [hE₁, IntermediateField.adjoin_le_iff]
      rintro x (rfl | hx)
      · exact IntermediateField.subset_adjoin B _ (Set.mem_singleton _)
      · exact M.algebraMap_mem ⟨x, IntermediateField.subset_adjoin ℝ _ hx⟩
    exact hle hy
  -- every order is in `(1 / n!) ℤ`
  have hkey : ∀ y ∈ E₁, y ≠ 0 → ∃ j : ℤ, (n.factorial : ℚ) * ord y = j := by
    intro y hy hy0
    have hyM := hE₁M y hy
    have hint : IsIntegral B y := ((mem_acl _ _).mp (acl_mono
      (Set.insert_subset_insert (le_algClosure k)) (adjoin_subset_acl_of_isAlgebraic halg hy))).isIntegral
    have hn' : (minpoly B y).natDegree ≤ n := by
      rw [← IntermediateField.minpoly_eq (⟨y, hyM⟩ : M)]
      exact @minpoly.natDegree_le B M _ _ _
        (IntermediateField.adjoin.finiteDimensional hhB.isIntegral) _ _
    set p := minpoly B y
    have hp0 : p ≠ 0 := minpoly.ne_zero hint
    have hsum : ∑ i ∈ range (p.natDegree + 1), (p.coeff i : K) * y ^ i = 0 := by
      have := minpoly.aeval B y
      rw [aeval_eq_sum_range] at this
      simpa [Algebra.smul_def] using this
    have hne : ∃ i ∈ range (p.natDegree + 1), (p.coeff i : K) * y ^ i ≠ 0 := by
      refine ⟨p.natDegree, Finset.self_mem_range_succ _, mul_ne_zero ?_ (pow_ne_zero _ hy0)⟩
      have : p.coeff p.natDegree ≠ 0 := by
        rw [coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr hp0
      exact fun h => this (Subtype.ext h)
    obtain ⟨i, hi, j, hj, hij, hbi, hbj, hord⟩ := exists_tie ho _ _ hsum hne
    have hci : (p.coeff i : K) ≠ 0 := left_ne_zero_of_mul hbi
    have hcj : (p.coeff j : K) ≠ 0 := left_ne_zero_of_mul hbj
    obtain ⟨ki, hki⟩ := hBint _ (p.coeff i).2 hci
    obtain ⟨kj, hkj⟩ := hBint _ (p.coeff j).2 hcj
    rw [ho.mul _ _ hci (pow_ne_zero _ hy0), ho.mul _ _ hcj (pow_ne_zero _ hy0), ho.pow hy0,
      ho.pow hy0, hki, hkj] at hord
    have hi' : i ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hn'
    have hj' : j ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hn'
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
  have hfac : (0 : ℚ) < n.factorial := by exact_mod_cast n.factorial_pos
  set δ : ℚ := 1 / n.factorial with hδdef
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hmul : ∀ y ∈ E₁, y ≠ 0 → ∃ j : ℤ, ord y = j * δ := fun y hy hy0 => by
    obtain ⟨j, hj⟩ := hkey y hy hy0
    refine ⟨j, ?_⟩
    rw [hδdef, ← hj]
    field_simp
  have hzE : z ∈ E₁ := IntermediateField.subset_adjoin ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hzi : ord z⁻¹ = 1 := by rw [ho.inv hz0, hz]; norm_num
  have hex : ∃ j : ℕ, 0 < j ∧ ∃ y ∈ E₁, y ≠ 0 ∧ ord y = j * δ :=
    ⟨n.factorial, n.factorial_pos, z⁻¹, inv_mem hzE, inv_ne_zero hz0, by
      rw [hzi, hδdef]; field_simp⟩
  set k0 := Nat.find hex with hk0
  obtain ⟨hk0pos, π, hπE, hπ0, hπo⟩ := Nat.find_spec hex
  have hσ : 0 < ord π := by
    rw [hπo]
    exact mul_pos (by exact_mod_cast hk0pos) hδ
  have hdiv : ∀ f ∈ E₁, f ≠ 0 → ∃ j : ℤ, ord f = j * ord π := by
    intro f hf hf0
    obtain ⟨j, hj⟩ := hmul f hf hf0
    have hk0z : (0 : ℤ) < k0 := by exact_mod_cast hk0pos
    set q := j / (k0 : ℤ)
    set r := j % (k0 : ℤ)
    have hqr : j = (k0 : ℤ) * q + r := (Int.mul_ediv_add_emod j k0).symm
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hk0z.ne'
    have hrk : r < k0 := Int.emod_lt_of_pos _ hk0z
    have hπq : π ^ q ≠ 0 := zpow_ne_zero q hπ0
    have hgo : ord (f / π ^ q) = r * δ := by
      rw [ho.div hf0 hπq, ord_zpow ho hπ0, hj, hπo, hqr]
      push_cast
      ring
    have hr : r = 0 := by
      by_contra hr
      have hrpos : 0 < r.toNat := by omega
      have hlt : r.toNat < k0 := by omega
      refine Nat.find_min hex hlt ⟨hrpos, f / π ^ q, div_mem hf (zpow_mem hπE q),
        div_ne_zero hf0 hπq, ?_⟩
      rw [hgo]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg hr0).symm
    refine ⟨q, ?_⟩
    rw [hj, hπo, hqr, hr]
    push_cast
    ring
  -- `ord z⁻¹ = 1` is a multiple of `ord π`
  obtain ⟨e, he⟩ := hdiv z⁻¹ (inv_mem hzE) (inv_ne_zero hz0)
  rw [hzi] at he
  have hepos : 0 < e := by
    by_contra hneg
    have : (e : ℚ) ≤ 0 := by exact_mod_cast not_lt.mp hneg
    nlinarith
  refine ⟨π, hπE, hπ0, e.toNat, by omega, ?_, hdiv⟩
  have : ((e.toNat : ℕ) : ℚ) = (e : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hepos.le
  rw [this]
  have he0 : (e : ℚ) ≠ 0 := by exact_mod_cast hepos.ne'
  field_simp
  linarith

end QS.MomentField.Puiseux
