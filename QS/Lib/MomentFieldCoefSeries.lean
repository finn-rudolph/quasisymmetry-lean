module

public import QS.Lib.MomentFieldOrder
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import QS.Lib.MomentFieldValuationPole
import QS.Lib.MomentFieldPowerCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Coefficients of expansions in a uniformizer

For `exists_puiseux_coef` (`MomentFieldDependenceSeries`). Let `ord` be an order of a field `Ω`,
`C` an intermediate field on whose nonzero elements `ord` vanishes (the coefficient field), and
`t ≠ 0` with `ord t = σ > 0`. No completion and no series type: coefficients are read off from
approximations by Laurent polynomials in `t` over `C`.

* `lowSpan C t n`: the `C`-span of `t^i`, `i < n`. A nonzero element has order
  `(min exponent) σ`, so an element of `lowSpan C t n` of order `≥ n σ` is `0`
  (`lowSpan_eq_zero`).
* `IsCoefAt g j c`: `c ∈ C` and `g - P - c t^j` has order `≥ (j + 1) σ` for some
  `P ∈ lowSpan C t j`; `c` is unique (`IsCoefAt.unique`), and `coefAt g j` is that `c`
  (`coefAt_eq`).
* Existence (`exists_isCoefAt`): for every `g` in an intermediate field `E ⊇ C ∪ {t}` whose
  elements of order `≥ 0` have a residue in `C` up to order `σ` (`hres`).
* The laws: `add`, `mul` at lower bounds, `ne_zero` at the order, `zero_of_ordGe` below it,
  `const`, `zpow`, and `deriv`: a derivation `D` of `E` with `D C ⊆ C`, `D t = 0`, not
  lowering orders, acts on **every** coefficient (`IsCoefAt g j c → IsCoefAt (D g) j (D c)`),
  not only on leading ones.
-/

@[expose] public section

namespace QS.MomentField.CoefSeries

variable {Ω : Type*} [Field Ω] [Algebra ℝ Ω]

/-- Laurent polynomials in `t` over `C` with exponents `< n`. -/
noncomputable def lowSpan (C : IntermediateField ℝ Ω) (t : Ω) (n : ℤ) : Submodule C Ω :=
  Submodule.span C ((fun i : ℤ => t ^ i) '' Set.Iio n)

/-- `c ∈ C` is the coefficient of `t^j` in `g`: `g - P - c t^j` has order `≥ (j + 1) σ` for a
Laurent polynomial `P` with exponents `< j`. -/
def IsCoefAt (ord : Ω → ℚ) (C : IntermediateField ℝ Ω) (t : Ω) (σ : ℚ) (g : Ω) (j : ℤ)
    (c : Ω) : Prop :=
  c ∈ C ∧ ∃ P ∈ lowSpan C t j, OrdGe ord (g - P - c * t ^ j) ((j + 1) * σ)

open Classical in
/-- The coefficient of `t^j` in `g` (`0` if there is none). -/
noncomputable def coefAt (ord : Ω → ℚ) (C : IntermediateField ℝ Ω) (t : Ω) (σ : ℚ) (g : Ω)
    (j : ℤ) : Ω :=
  if h : ∃ c, IsCoefAt ord C t σ g j c then h.choose else 0

variable {C : IntermediateField ℝ Ω} {t : Ω}

theorem smul_def' (c : C) (x : Ω) : c • x = (c : Ω) * x := by
  rw [Algebra.smul_def]
  rfl

theorem lowSpan_mono {m n : ℤ} (h : m ≤ n) : lowSpan C t m ≤ lowSpan C t n :=
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))

theorem zpow_mem_lowSpan {i n : ℤ} (h : i < n) : t ^ i ∈ lowSpan C t n :=
  Submodule.subset_span ⟨i, h, rfl⟩

theorem mul_zpow_mem_lowSpan {c : Ω} (hc : c ∈ C) {i n : ℤ} (h : i < n) :
    c * t ^ i ∈ lowSpan C t n := by
  have := Submodule.smul_mem (lowSpan C t n) (⟨c, hc⟩ : C) (zpow_mem_lowSpan (t := t) h)
  rwa [smul_def'] at this

section Order

variable {ord : Ω → ℚ} (ho : IsOrder ord) (hC : ∀ c ∈ C, c ≠ 0 → ord c = 0) {σ : ℚ}
  (ht0 : t ≠ 0) (ht : ord t = σ)
include ho ht0 ht

theorem ord_zpow_t (i : ℤ) : ord (t ^ i) = i * σ := by
  rw [ho.zpow ht0 i, ht]

include hC

theorem ordGe_mul_zpow {c : Ω} (hc : c ∈ C) (i : ℤ) : OrdGe ord (c * t ^ i) (i * σ) := by
  by_cases hc0 : c = 0
  · exact Or.inl (by rw [hc0, zero_mul])
  · exact Or.inr (by rw [ho.mul _ _ hc0 (zpow_ne_zero i ht0), hC c hc hc0, ord_zpow_t ho ht0 ht,
      zero_add])

variable (hσ : 0 < σ)
include hσ

/-- A Laurent polynomial with exponents `< n` and order `≥ n σ` is `0`. -/
theorem lowSpan_eq_zero {n : ℤ} {P : Ω} (hP : P ∈ lowSpan C t n) (hPo : OrdGe ord P (n * σ)) :
    P = 0 := by
  classical
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination C).mp hP
  by_contra hne
  have hl0 : l ≠ 0 := by
    rintro rfl
    exact hne (map_zero _)
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hl0
  set j := l.support.min' hs with hjdef
  have hj : j ∈ l.support := Finset.min'_mem _ _
  have hjn : j < n := hl hj
  rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.add_sum_erase _ _ hj] at hne hPo
  have hlj : ((l j : C) : Ω) ≠ 0 := by
    have := Finsupp.mem_support_iff.mp hj
    exact fun h0 => this (Subtype.ext h0)
  have hord : ord (l j • t ^ j) = j * σ := by
    rw [smul_def', ho.mul _ _ hlj (zpow_ne_zero j ht0), hC _ (l j).2 hlj, ord_zpow_t ho ht0 ht,
      zero_add]
  have hrest : OrdGe ord (∑ i ∈ l.support.erase j, l i • t ^ i) ((j + 1 : ℤ) * σ) := by
    refine ho.ge_sum _ _ fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    have hji : j ≤ i := Finset.min'_le _ _ (Finset.mem_of_mem_erase hi)
    have hji' : ((j + 1 : ℤ) : ℚ) ≤ i := by exact_mod_cast (by omega : j + 1 ≤ i)
    rw [smul_def']
    exact (ordGe_mul_zpow ho hC ht0 ht (l i).2 i).mono (mul_le_mul_of_nonneg_right hji' hσ.le)
  have hlt : (j : ℚ) * σ < (j + 1 : ℤ) * σ := by
    push_cast
    linarith
  obtain ⟨hne', hord'⟩ := ho.add_exact
    (by rw [smul_def']; exact mul_ne_zero hlj (zpow_ne_zero j ht0)) hord hrest hlt
  have hjn' : (j : ℚ) * σ < n * σ := by
    have : (j : ℚ) < n := by exact_mod_cast hjn
    nlinarith
  exact OrdGe.false_of_exact hPo hne' hord' hjn'

/-- The coefficient is unique. -/
theorem IsCoefAt.unique {g : Ω} {j : ℤ} {c c' : Ω} (h : IsCoefAt ord C t σ g j c)
    (h' : IsCoefAt ord C t σ g j c') : c = c' := by
  obtain ⟨hc, P, hP, hR⟩ := h
  obtain ⟨hc', P', hP', hR'⟩ := h'
  have hQ : OrdGe ord ((P' - P) + (c' - c) * t ^ j) ((j + 1 : ℤ) * σ) := by
    have := ho.ge_sub hR hR'
    push_cast
    convert this using 1
    ring
  have hQmem : (P' - P) + (c' - c) * t ^ j ∈ lowSpan C t (j + 1) :=
    add_mem (sub_mem (lowSpan_mono (by omega) hP') (lowSpan_mono (by omega) hP))
      (mul_zpow_mem_lowSpan (sub_mem hc' hc) (by omega))
  have hQ0 := lowSpan_eq_zero ho hC ht0 ht hσ hQmem hQ
  have e : (c' - c) * t ^ j = P - P' := by linear_combination hQ0
  have h2 : (c' - c) * t ^ j = 0 :=
    lowSpan_eq_zero ho hC ht0 ht hσ (by rw [e]; exact sub_mem hP hP')
      (ordGe_mul_zpow ho hC ht0 ht (sub_mem hc' hc) j)
  rcases mul_eq_zero.mp h2 with h3 | h3
  · linear_combination -h3
  · exact absurd h3 (zpow_ne_zero j ht0)

/-- `coefAt` is the coefficient whenever there is one. -/
theorem coefAt_eq {g : Ω} {j : ℤ} {c : Ω} (h : IsCoefAt ord C t σ g j c) :
    coefAt ord C t σ g j = c := by
  have hex : ∃ c, IsCoefAt ord C t σ g j c := ⟨c, h⟩
  rw [coefAt, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.unique ho hC ht0 ht hσ h

/-- At a lower bound of the order, the Laurent part below `j` vanishes. -/
theorem IsCoefAt.rem {g : Ω} {j : ℤ} {c : Ω} (h : IsCoefAt ord C t σ g j c)
    (hg : OrdGe ord g (j * σ)) : OrdGe ord (g - c * t ^ j) ((j + 1) * σ) := by
  obtain ⟨hc, P, hP, hR⟩ := h
  have hP' : OrdGe ord P (j * σ) := by
    have h1 := ho.ge_sub (ho.ge_sub hg (ordGe_mul_zpow ho hC ht0 ht hc j))
      (hR.mono (by linarith))
    convert h1 using 1
    ring
  have hP0 := lowSpan_eq_zero ho hC ht0 ht hσ hP hP'
  rw [hP0, sub_zero] at hR
  exact hR

/-- The coefficient at the order of a nonzero element is nonzero. -/
theorem IsCoefAt.ne_zero {g : Ω} {j : ℤ} {c : Ω} (h : IsCoefAt ord C t σ g j c) (hg0 : g ≠ 0)
    (hg : ord g = j * σ) : c ≠ 0 := by
  intro hc0
  have := h.rem ho hC ht0 ht hσ (OrdGe.of_eq hg)
  rw [hc0, zero_mul, sub_zero] at this
  exact OrdGe.false_of_exact this hg0 hg (by linarith)

/-- Coefficients at lower bounds multiply. -/
theorem IsCoefAt.mul {f g : Ω} {i j : ℤ} {c c' : Ω} (hf : IsCoefAt ord C t σ f i c)
    (hg : IsCoefAt ord C t σ g j c') (hfo : OrdGe ord f (i * σ)) (hgo : OrdGe ord g (j * σ)) :
    IsCoefAt ord C t σ (f * g) (i + j) (c * c') := by
  have hR := hf.rem ho hC ht0 ht hσ hfo
  have hR' := hg.rem ho hC ht0 ht hσ hgo
  refine ⟨mul_mem hf.1 hg.1, 0, zero_mem _, ?_⟩
  have e : f * g - 0 - c * c' * t ^ (i + j) =
      f * (g - c' * t ^ j) + (f - c * t ^ i) * g - (f - c * t ^ i) * (g - c' * t ^ j) := by
    rw [zpow_add₀ ht0]
    ring
  rw [e]
  have h1 := ho.ge_mul hfo hR'
  have h2 := ho.ge_mul hR hgo
  have h3 := ho.ge_mul hR hR'
  push_cast
  refine ho.ge_sub (ho.ge_add (h1.mono (by linarith)) (h2.mono (by linarith))) (h3.mono ?_)
  nlinarith

end Order

section Laws

variable {ord : Ω → ℚ} {σ : ℚ}

theorem IsCoefAt.add {g g' : Ω} {j : ℤ} {c c' : Ω} (ho : IsOrder ord)
    (h : IsCoefAt ord C t σ g j c) (h' : IsCoefAt ord C t σ g' j c') :
    IsCoefAt ord C t σ (g + g') j (c + c') := by
  obtain ⟨hc, P, hP, hR⟩ := h
  obtain ⟨hc', P', hP', hR'⟩ := h'
  refine ⟨add_mem hc hc', P + P', add_mem hP hP', ?_⟩
  have := ho.ge_add hR hR'
  convert this using 1
  ring

/-- Below the order the coefficient is `0`. -/
theorem isCoefAt_zero_of_ordGe {g : Ω} {j : ℤ} (hg : OrdGe ord g ((j + 1) * σ)) :
    IsCoefAt ord C t σ g j 0 :=
  ⟨zero_mem C, 0, zero_mem _, by rwa [sub_zero, zero_mul, sub_zero]⟩

theorem isCoefAt_const {c : Ω} (hc : c ∈ C) : IsCoefAt ord C t σ c 0 c :=
  ⟨hc, 0, zero_mem _, by rw [zpow_zero, mul_one, sub_zero, sub_self]; exact OrdGe.zero _⟩

theorem isCoefAt_zpow (j : ℤ) : IsCoefAt ord C t σ (t ^ j) j 1 :=
  ⟨one_mem C, 0, zero_mem _, by rw [one_mul, sub_zero, sub_self]; exact OrdGe.zero _⟩

/-- A derivation of `E` with `D C ⊆ C`, `D t = 0` and not lowering orders acts on every
coefficient. -/
theorem IsCoefAt.deriv {E : IntermediateField ℝ Ω} (hCE : C ≤ E) (htE : t ∈ E) (ht0 : t ≠ 0)
    {D : Ω → Ω} (hD : IsDerivOn E D) (hDC : ∀ c ∈ C, D c ∈ C) (hDt : D t = 0)
    (hDo : ∀ f ∈ E, ∀ q : ℚ, OrdGe ord f q → OrdGe ord (D f) q) {g : Ω} (hg : g ∈ E) {j : ℤ}
    {c : Ω} (h : IsCoefAt ord C t σ g j c) : IsCoefAt ord C t σ (D g) j (D c) := by
  obtain ⟨hc, P, hP, hR⟩ := h
  have hnp : ∀ n : ℕ, D (t ^ n) = 0 := fun n => by
    rcases n with _ | n
    · rw [pow_zero, hD.one]
    · rw [hD.pow htE n, hDt, mul_zero]
  have hzp : ∀ i : ℤ, D (t ^ i) = 0 := fun i => by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
    · rw [zpow_natCast, hnp]
    · rw [zpow_neg, zpow_natCast, hD.inv (pow_mem htE n) (pow_ne_zero _ ht0), hnp, neg_zero,
        zero_mul]
  have hspan : ∀ n : ℤ, ∀ x ∈ lowSpan C t n, x ∈ E ∧ D x ∈ lowSpan C t n := by
    intro n x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact ⟨zpow_mem htE i, by rw [hzp]; exact zero_mem _⟩
    | zero => exact ⟨zero_mem E, by rw [hD.zero]; exact zero_mem _⟩
    | add x y _ _ hx hy =>
      exact ⟨add_mem hx.1 hy.1, by rw [hD.add _ hx.1 _ hy.1]; exact add_mem hx.2 hy.2⟩
    | smul a x hxs hx =>
      rw [smul_def']
      refine ⟨mul_mem (hCE a.2) hx.1, ?_⟩
      rw [hD.mul _ (hCE a.2) _ hx.1]
      refine add_mem ?_ ?_
      · have := Submodule.smul_mem (lowSpan C t n) (⟨D a, hDC a a.2⟩ : C) hxs
        rwa [smul_def'] at this
      · have := Submodule.smul_mem (lowSpan C t n) a hx.2
        rwa [smul_def'] at this
  obtain ⟨hPE, hDP⟩ := hspan j P hP
  refine ⟨hDC c hc, D P, hDP, ?_⟩
  have hcE : c * t ^ j ∈ E := mul_mem (hCE hc) (zpow_mem htE j)
  have hR' := hDo _ (sub_mem (sub_mem hg hPE) hcE) _ hR
  rwa [hD.sub (sub_mem hg hPE) hcE, hD.sub hg hPE, hD.mul _ (hCE hc) _ (zpow_mem htE j), hzp,
    mul_zero, add_zero] at hR'

end Laws

section Exists

variable {ord : Ω → ℚ} (ho : IsOrder ord) (hC : ∀ c ∈ C, c ≠ 0 → ord c = 0) {σ : ℚ}
  (ht0 : t ≠ 0) (ht : ord t = σ) (hσ : 0 < σ) {E : IntermediateField ℝ Ω} (hCE : C ≤ E)
  (htE : t ∈ E) (hres : ∀ g ∈ E, OrdGe ord g 0 → ∃ c ∈ C, OrdGe ord (g - c) σ)
include ho hC ht0 ht hσ hCE htE hres

theorem exists_approx_aux (N : ℕ) : ∀ (n m : ℤ) (g : Ω), g ∈ E → OrdGe ord g (m * σ) →
    n - m ≤ N → ∃ P ∈ lowSpan C t n, OrdGe ord (g - P) (n * σ) := by
  induction N with
  | zero =>
    intro n m g _ hgm hnm
    refine ⟨0, zero_mem _, ?_⟩
    rw [sub_zero]
    have : (n : ℚ) ≤ m := by exact_mod_cast (by omega : n ≤ m)
    exact hgm.mono (by nlinarith)
  | succ N ih =>
    intro n m g hg hgm hnm
    by_cases hmn : n ≤ m
    · refine ⟨0, zero_mem _, ?_⟩
      rw [sub_zero]
      have : (n : ℚ) ≤ m := by exact_mod_cast hmn
      exact hgm.mono (by nlinarith)
    push Not at hmn
    have hu : OrdGe ord (g * t ^ (-m)) 0 := by
      have := ho.ge_mul hgm (OrdGe.of_eq (ord_zpow_t ho ht0 ht (-m)))
      exact this.mono (by push_cast; linarith)
    obtain ⟨c, hc, hcu⟩ := hres _ (mul_mem hg (zpow_mem htE _)) hu
    have htm : t ^ m * t ^ (-m) = 1 := by rw [← zpow_add₀ ht0, add_neg_cancel, zpow_zero]
    have e : g - c * t ^ m = t ^ m * (g * t ^ (-m) - c) := by
      linear_combination (-g) * htm
    have hg' : OrdGe ord (g - c * t ^ m) ((m + 1 : ℤ) * σ) := by
      rw [e]
      exact (ho.ge_mul (OrdGe.of_eq (ord_zpow_t ho ht0 ht m)) hcu).mono (by push_cast; linarith)
    obtain ⟨P, hP, hPo⟩ :=
      ih n (m + 1) _ (sub_mem hg (mul_mem (hCE hc) (zpow_mem htE m))) hg' (by omega)
    refine ⟨c * t ^ m + P, add_mem (mul_zpow_mem_lowSpan hc hmn) hP, ?_⟩
    rw [show g - (c * t ^ m + P) = g - c * t ^ m - P by ring]
    exact hPo

/-- Every element of `E` has Laurent approximations to every order. -/
theorem exists_approx {g : Ω} (hg : g ∈ E) (n : ℤ) :
    ∃ P ∈ lowSpan C t n, OrdGe ord (g - P) (n * σ) := by
  by_cases hg0 : g = 0
  · exact ⟨0, zero_mem _, by rw [hg0, sub_zero]; exact OrdGe.zero _⟩
  have hgm : OrdGe ord g ((⌊ord g / σ⌋ : ℤ) * σ) :=
    Or.inr ((le_div_iff₀ hσ).mp (Int.floor_le (ord g / σ)))
  exact exists_approx_aux ho hC ht0 ht hσ hCE htE hres (n - ⌊ord g / σ⌋).toNat n _ g hg hgm
    (Int.self_le_toNat _)

/-- Every element of `E` has a coefficient at every exponent. -/
theorem exists_isCoefAt {g : Ω} (hg : g ∈ E) (j : ℤ) : ∃ c, IsCoefAt ord C t σ g j c := by
  obtain ⟨P, hP, hPo⟩ := exists_approx ho hC ht0 ht hσ hCE htE hres hg (j + 1)
  have e : (fun i : ℤ => t ^ i) '' Set.Iio (j + 1) =
      insert (t ^ j) ((fun i : ℤ => t ^ i) '' Set.Iio j) := by
    rw [← Set.image_insert_eq]
    congr 1
    ext i
    simp only [Set.mem_Iio, Set.mem_insert_iff]
    omega
  rw [lowSpan, e, Submodule.mem_span_insert] at hP
  obtain ⟨a, P', hP', rfl⟩ := hP
  refine ⟨a, a.2, P', hP', ?_⟩
  rw [smul_def'] at hPo
  push_cast at hPo
  convert hPo using 1
  ring

theorem isCoefAt_coefAt {g : Ω} (hg : g ∈ E) (j : ℤ) :
    IsCoefAt ord C t σ g j (coefAt ord C t σ g j) := by
  obtain ⟨c, hc⟩ := exists_isCoefAt ho hC ht0 ht hσ hCE htE hres hg j
  rwa [coefAt_eq ho hC ht0 ht hσ hc]

omit hCE in
/-- The orders of nonzero elements of `E` are multiples of `σ`. -/
theorem exists_ord_eq {g : Ω} (hg : g ∈ E) (hg0 : g ≠ 0) : ∃ j : ℤ, ord g = j * σ := by
  set m := ⌊ord g / σ⌋
  have h1 : (m : ℚ) * σ ≤ ord g := (le_div_iff₀ hσ).mp (Int.floor_le _)
  have h2 : ord g < (m + 1) * σ := (div_lt_iff₀ hσ).mp (Int.lt_floor_add_one (ord g / σ))
  refine ⟨m, ?_⟩
  by_contra hne
  have hlt : (m : ℚ) * σ < ord g := lt_of_le_of_ne h1 (Ne.symm hne)
  set u := g * t ^ (-m) with hudef
  have hu0 : u ≠ 0 := mul_ne_zero hg0 (zpow_ne_zero _ ht0)
  have huo : ord u = ord g - m * σ := by
    rw [hudef, ho.mul _ _ hg0 (zpow_ne_zero _ ht0), ord_zpow_t ho ht0 ht]
    push_cast
    ring
  obtain ⟨c, hc, hcu⟩ := hres u (mul_mem hg (zpow_mem htE _)) (Or.inr (by linarith))
  by_cases hc0 : c = 0
  · rw [hc0, sub_zero] at hcu
    exact OrdGe.false_of_exact hcu hu0 huo (by linarith)
  · have hcord : ord (-c) = 0 := by rw [ho.neg hc0]; exact hC c hc hc0
    have hex := ho.add_exact (neg_ne_zero.mpr hc0) hcord (OrdGe.of_eq rfl : OrdGe ord u (ord u))
      (by linarith : (0 : ℚ) < ord u)
    rw [show -c + u = u - c by ring] at hex
    exact OrdGe.false_of_exact hcu hex.1 hex.2 hσ

end Exists

section Rat

/-- The coefficient of order `q` for `σ = 1/e`: the coefficient of `t^{e q}` (`0` unless
`e q ∈ ℤ`). With `t^e z = 1` it is the coefficient of `z^{-q}`. -/
noncomputable def coefQ (ord : Ω → ℚ) (C : IntermediateField ℝ Ω) (t : Ω) (e : ℕ) (g : Ω)
    (q : ℚ) : Ω :=
  if (q * e).den = 1 then coefAt ord C t (1 / e) g (q * e).num else 0

theorem num_mul_inv {e : ℕ} (he : 0 < e) {q : ℚ} (hq : (q * e).den = 1) :
    ((q * e).num : ℚ) * (1 / e) = q := by
  rw [(Rat.den_eq_one_iff _).mp hq]
  have : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  field_simp

theorem sigma_pos {e : ℕ} (he : 0 < e) : (0 : ℚ) < 1 / e := by
  have : (0 : ℚ) < e := by exact_mod_cast he
  positivity

theorem den_of_int {e : ℕ} (he : 0 < e) {q : ℚ} {j : ℤ} (hq : q = j * (1 / e)) :
    (q * e).den = 1 ∧ (q * e).num = j := by
  have : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have e1 : q * e = j := by rw [hq]; field_simp
  rw [e1]
  exact ⟨Rat.den_intCast j, Rat.num_intCast j⟩

variable {ord : Ω → ℚ} (ho : IsOrder ord) (hC : ∀ c ∈ C, c ≠ 0 → ord c = 0) {e : ℕ} (he : 0 < e)
  (ht0 : t ≠ 0) (ht : ord t = 1 / e) {E : IntermediateField ℝ Ω} (hCE : C ≤ E)
  (htE : t ∈ E) (hres : ∀ g ∈ E, OrdGe ord g 0 → ∃ c ∈ C, OrdGe ord (g - c) (1 / e))
include ho hC he ht0 ht hCE htE hres

theorem coefQ_mem {g : Ω} (hg : g ∈ E) (q : ℚ) : coefQ ord C t e g q ∈ C := by
  unfold coefQ
  split_ifs
  · exact (isCoefAt_coefAt ho hC ht0 ht (sigma_pos he) hCE htE hres hg _).1
  · exact zero_mem C

theorem coefQ_add {g g' : Ω} (hg : g ∈ E) (hg' : g' ∈ E) (q : ℚ) :
    coefQ ord C t e (g + g') q = coefQ ord C t e g q + coefQ ord C t e g' q := by
  have hσ := sigma_pos he
  unfold coefQ
  split_ifs
  · exact coefAt_eq ho hC ht0 ht hσ
      ((isCoefAt_coefAt ho hC ht0 ht hσ hCE htE hres hg _).add ho
        (isCoefAt_coefAt ho hC ht0 ht hσ hCE htE hres hg' _))
  · ring

theorem coefQ_zero (q : ℚ) : coefQ ord C t e 0 q = 0 := by
  have hσ := sigma_pos he
  unfold coefQ
  split_ifs
  · exact coefAt_eq ho hC ht0 ht hσ (isCoefAt_zero_of_ordGe (OrdGe.zero _))
  · rfl

/-- Below the order the coefficient vanishes. -/
theorem coefQ_eq_zero_of_lt {g : Ω} (hg : g ∈ E) (hg0 : g ≠ 0) {q : ℚ} (hq : q < ord g) :
    coefQ ord C t e g q = 0 := by
  have hσ := sigma_pos he
  unfold coefQ
  split_ifs with hd
  · obtain ⟨i, hi⟩ := exists_ord_eq ho hC ht0 ht hσ htE hres hg hg0
    have hq' := num_mul_inv he hd
    set j := (q * e).num
    have hji : j < i := by
      have : (j : ℚ) * (1 / e) < i * (1 / e) := by rw [hq', ← hi]; exact hq
      exact_mod_cast lt_of_mul_lt_mul_right this hσ.le
    refine coefAt_eq ho hC ht0 ht hσ (isCoefAt_zero_of_ordGe (Or.inr ?_))
    rw [hi]
    have : ((j : ℚ) + 1) ≤ i := by exact_mod_cast (by omega : j + 1 ≤ i)
    exact mul_le_mul_of_nonneg_right this hσ.le
  · rfl

/-- The coefficient at the order is nonzero. -/
theorem coefQ_ne_zero {g : Ω} (hg : g ∈ E) (hg0 : g ≠ 0) : coefQ ord C t e g (ord g) ≠ 0 := by
  have hσ := sigma_pos he
  obtain ⟨i, hi⟩ := exists_ord_eq ho hC ht0 ht hσ htE hres hg hg0
  obtain ⟨hd, hn⟩ := den_of_int he hi
  unfold coefQ
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd), hn]
  exact (isCoefAt_coefAt ho hC ht0 ht hσ hCE htE hres hg i).ne_zero ho hC ht0 ht hσ hg0 hi

/-- Coefficients at lower bounds multiply. -/
theorem coefQ_mul {g g' : Ω} (hg : g ∈ E) (hg' : g' ∈ E) {a b : ℚ} (hga : OrdGe ord g a)
    (hgb : OrdGe ord g' b) :
    coefQ ord C t e (g * g') (a + b) = coefQ ord C t e g a * coefQ ord C t e g' b := by
  have hσ := sigma_pos he
  by_cases hab : (a * e).den = 1 ∧ (b * e).den = 1
  · obtain ⟨ha, hb⟩ := hab
    have hai := num_mul_inv he ha
    have hbi := num_mul_inv he hb
    obtain ⟨hd, hn⟩ := den_of_int he (q := a + b) (j := (a * e).num + (b * e).num)
      (by push_cast; rw [add_mul, hai, hbi])
    unfold coefQ
    rw [ite_eq_left_of_eq_true _ _ (eq_true hd), ite_eq_left_of_eq_true _ _ (eq_true ha),
      ite_eq_left_of_eq_true _ _ (eq_true hb), hn]
    exact coefAt_eq ho hC ht0 ht hσ
      ((isCoefAt_coefAt ho hC ht0 ht hσ hCE htE hres hg _).mul ho hC ht0 ht hσ
        (isCoefAt_coefAt ho hC ht0 ht hσ hCE htE hres hg' _) (by rw [hai]; exact hga)
        (by rw [hbi]; exact hgb))
  · have hr : coefQ ord C t e g a * coefQ ord C t e g' b = 0 := by
      rcases not_and_or.mp hab with h | h
      · unfold coefQ; rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul]
      · unfold coefQ; rw [ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero]
    rw [hr]
    by_cases h0 : g = 0 ∨ g' = 0
    · rcases h0 with h0 | h0 <;> rw [h0] <;> simp only [zero_mul, mul_zero] <;>
        exact coefQ_zero ho hC he ht0 ht hCE htE hres _
    push Not at h0
    obtain ⟨hg0, hg0'⟩ := h0
    have hne : ∀ {x : ℚ} {f : Ω}, f ∈ E → f ≠ 0 → OrdGe ord f x → ¬(x * e).den = 1 →
        x < ord f := by
      intro x f hf hf0 hfx hx
      obtain ⟨i, hi⟩ := exists_ord_eq ho hC ht0 ht hσ htE hres hf hf0
      have hle : x ≤ ord f := hfx.resolve_left hf0
      refine lt_of_le_of_ne hle fun hx' => hx ?_
      exact (den_of_int he (hx'.trans hi)).1
    refine coefQ_eq_zero_of_lt ho hC he ht0 ht hCE htE hres (mul_mem hg hg') (mul_ne_zero hg0 hg0')
      ?_
    rw [ho.mul _ _ hg0 hg0']
    rcases not_and_or.mp hab with h | h
    · linarith [hne hg hg0 hga h, hgb.resolve_left hg0']
    · linarith [hne hg' hg0' hgb h, hga.resolve_left hg0]

theorem coefQ_const {c : Ω} (hc : c ∈ C) : coefQ ord C t e c 0 = c := by
  have hσ := sigma_pos he
  obtain ⟨hd, hn⟩ := den_of_int he (q := 0) (j := 0) (by simp)
  unfold coefQ
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd), hn]
  exact coefAt_eq ho hC ht0 ht hσ (isCoefAt_const hc)

theorem coefQ_zpow : coefQ ord C t e (t ^ (-(e : ℤ))) (-1) = 1 := by
  have hσ := sigma_pos he
  have : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  obtain ⟨hd, hn⟩ := den_of_int he (q := -1) (j := -(e : ℤ)) (by push_cast; field_simp)
  unfold coefQ
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd), hn]
  exact coefAt_eq ho hC ht0 ht hσ (isCoefAt_zpow _)

/-- A derivation with `D C ⊆ C`, `D t = 0`, not lowering orders, acts on every coefficient. -/
theorem coefQ_deriv {D : Ω → Ω} (hD : IsDerivOn E D) (hDC : ∀ c ∈ C, D c ∈ C) (hDt : D t = 0)
    (hDo : ∀ f ∈ E, ∀ q : ℚ, OrdGe ord f q → OrdGe ord (D f) q) {g : Ω} (hg : g ∈ E) (q : ℚ) :
    coefQ ord C t e (D g) q = D (coefQ ord C t e g q) := by
  have hσ := sigma_pos he
  unfold coefQ
  split_ifs
  · exact coefAt_eq ho hC ht0 ht hσ
      ((isCoefAt_coefAt ho hC ht0 ht hσ hCE htE hres hg _).deriv hCE htE ht0 hD hDC hDt hDo hg)
  · exact hD.zero.symm

end Rat

end QS.MomentField.CoefSeries
