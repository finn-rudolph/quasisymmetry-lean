module

public import QS.Lib.MomentFieldPuiseuxExtend
import QS.Lib.MomentFieldValuationPole
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local order calculus for derivations at a place

For `ordGe_derivOn_of_isAlgebraic` (`MomentFieldPuiseuxBound`). A derivation `d` is given only on
an intermediate field `E` (`IsDerivOn E d`), not on `K`.

* `ordGe_derivOn_of_relation`: continuity of `d` at the place without completions (the
  argument of `ordGe_deriv_of_relation`, `MomentFieldPowerCore`, for a derivation of `E` and
  one approximation of the needed precision). If `P(g) = 0`, `P'(g) ≠ 0`, `P` with
  coefficients of order `≥ 0` in `F₀ ≤ E`, `d` obeys `ord (d a) ≥ ord a + δ - σ` on `F₀` and
  `ord (d a) ≥ δ` on its elements of order `≥ 0`, and `p ∈ F₀` approximates `g` to order
  `≥ ord P'(g) + σ`, then `ord (d g) ≥ δ`.
* `ordGe_derivOn_base`: these two bounds on `F₀ = k'(π)`, if `ord` is trivial on `k'`,
  `d(k') ⊆ k'`, `ord π = σ > 0` and `ord (d π) ≥ δ`, `δ ≤ 0`: write elements as
  `πⁱ P₁(π) / (πʲ Q₁(π))` with `P₁(0), Q₁(0) ≠ 0`.
-/

@[expose] public section

namespace QS.MomentField.Puiseux

open Finset Polynomial

variable {K : Type*} [Field K]

section Order

variable {ord : K → ℚ} (ho : IsOrder ord)
include ho

theorem ge_natCast (n : ℕ) : OrdGe ord (n : K) 0 := by
  induction n with
  | zero => simpa using OrdGe.zero (ord := ord) (0 : ℚ)
  | succ k ih =>
    push_cast
    exact ho.ge_add ih (OrdGe.of_eq ho.one)

/-- `Σ cᵢ xᵉⁱ - Σ cᵢ yᵉⁱ` has order `≥ q + r` if the `cᵢ` have order `≥ q`, `x, y` order `≥ 0` and
`x - y` order `≥ r`. -/
theorem ge_sum_pow_sub (s : Finset ℕ) (c : ℕ → K) (e : ℕ → ℕ) {x y : K} {q r : ℚ}
    (hc : ∀ i ∈ s, OrdGe ord (c i) q) (hx : OrdGe ord x 0) (hy : OrdGe ord y 0)
    (hxy : OrdGe ord (x - y) r) :
    OrdGe ord (∑ i ∈ s, c i * x ^ e i - ∑ i ∈ s, c i * y ^ e i) (q + r) := by
  rw [← Finset.sum_sub_distrib]
  refine ho.ge_sum _ _ fun i hi => ?_
  have e1 : c i * x ^ e i - c i * y ^ e i =
      c i * ((∑ j ∈ range (e i), x ^ j * y ^ (e i - 1 - j)) * (x - y)) := by
    rw [geom_sum₂_mul]
    ring
  rw [e1]
  have hg : OrdGe ord (∑ j ∈ range (e i), x ^ j * y ^ (e i - 1 - j)) 0 :=
    ho.ge_sum _ _ fun j _ => (ho.ge_mul (ho.ge_pow hx j) (ho.ge_pow hy (e i - 1 - j))).mono
      (by simp)
  exact (ho.ge_mul (hc i hi) (ho.ge_mul hg hxy)).mono (by linarith)

end Order

variable [Algebra ℝ K]

section Deriv

variable {E : IntermediateField ℝ K} {d : K → K} (hd : IsDerivOn E d)
include hd

theorem derivOn_pow' {x : K} (hx : x ∈ E) (i : ℕ) : d (x ^ i) = (i : K) * x ^ (i - 1) * d x := by
  rcases i with _ | i
  · simp [hd.one]
  · rw [hd.pow hx]
    simp

/-- The derivative of a polynomial expression `Σ cᵢ xⁱ` in `E`. -/
theorem derivOn_sum_pow (s : Finset ℕ) {c : ℕ → K} (hc : ∀ i, c i ∈ E) {x : K} (hx : x ∈ E) :
    d (∑ i ∈ s, c i * x ^ i) =
      ∑ i ∈ s, d (c i) * x ^ i + (∑ i ∈ s, (i : K) * c i * x ^ (i - 1)) * d x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hd.zero]
  | insert i s hi ih =>
    have hmem : ∑ j ∈ s, c j * x ^ j ∈ E := sum_mem fun j _ => mul_mem (hc j) (pow_mem hx j)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,
      hd.add _ (mul_mem (hc i) (pow_mem hx i)) _ hmem, ih, hd.mul _ (hc i) _ (pow_mem hx i),
      derivOn_pow' hd hx i]
    ring

/-- The derivative of `p(x)`, `p ∈ L[X]`, `L ≤ E`: `Σ d(pₙ) xⁿ + p'(x) d x`. -/
theorem derivOn_aeval {L : IntermediateField ℝ K} (hLE : L ≤ E) {x : K} (hx : x ∈ E)
    (p : L[X]) : d (aeval x p) = coeffDeriv d x p + aeval x (derivative p) * d x := by
  have hmem : ∀ q : L[X], aeval x q ∈ E := fun q => by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n c =>
      rw [aeval_monomial, IntermediateField.algebraMap_apply]
      exact mul_mem (hLE c.2) (pow_mem hx n)
  have cadd : ∀ p q : L[X], coeffDeriv d x (p + q) = coeffDeriv d x p + coeffDeriv d x q := by
    intro p q
    unfold coeffDeriv
    refine sum_add_index _ _ _ (fun n => by simp [hd.zero]) fun n a b => ?_
    rw [IntermediateField.coe_add, hd.add _ (hLE a.2) _ (hLE b.2)]
    ring
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hd.add _ (hmem p) _ (hmem q), hp, hq, cadd, derivative_add, map_add]
    ring
  | monomial n c =>
    have hc : coeffDeriv d x (monomial n c) = d (c : K) * x ^ n := by
      unfold coeffDeriv
      exact sum_monomial_index _ _ (by simp [hd.zero])
    rw [hc, aeval_monomial, derivative_monomial, aeval_monomial,
      IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply,
      hd.mul _ (hLE c.2) _ (pow_mem hx n), derivOn_pow' hd hx n]
    push_cast
    ring

end Deriv

/-- **Continuity of a derivation at the place** (no completion). See the module docstring. -/
theorem ordGe_derivOn_of_relation {E F₀ : IntermediateField ℝ K} (hF₀E : F₀ ≤ E) {d : K → K}
    (hd : IsDerivOn E d) {ord : K → ℚ} (ho : IsOrder ord) {σ δ : ℚ} (hσ : 0 ≤ σ)
    (hF : ∀ a ∈ F₀, a ≠ 0 → OrdGe ord (d a) (ord a + δ - σ))
    (hF0 : ∀ a ∈ F₀, OrdGe ord a 0 → OrdGe ord (d a) δ) {g : K} (hgE : g ∈ E)
    (hg0 : OrdGe ord g 0) {n : ℕ} {a : ℕ → K} (haF : ∀ i, a i ∈ F₀)
    (ha0 : ∀ i, OrdGe ord (a i) 0) (hP : ∑ i ∈ range n, a i * g ^ i = 0)
    (hP' : ∑ i ∈ range n, (i : K) * a i * g ^ (i - 1) ≠ 0) {p : K} (hpF : p ∈ F₀)
    (hp0 : OrdGe ord p 0) {Q : ℚ} (hgp : OrdGe ord (g - p) Q)
    (hQ : ord (∑ i ∈ range n, (i : K) * a i * g ^ (i - 1)) + σ ≤ Q) :
    OrdGe ord (d g) δ := by
  set s := ∑ i ∈ range n, (i : K) * a i * g ^ (i - 1) with hs
  have hca : ∀ i ∈ range n, OrdGe ord ((i : K) * a i) 0 := fun i _ =>
    (ho.ge_mul (ge_natCast ho i) (ha0 i)).mono (by simp)
  have hpg : OrdGe ord (p - g) Q := by
    have := ho.ge_neg hgp
    rwa [neg_sub] at this
  have hpE : p ∈ E := hF₀E hpF
  -- `P(p)` is small
  set Pp := ∑ i ∈ range n, a i * p ^ i with hPp
  have hPpF : Pp ∈ F₀ := sum_mem fun i _ => mul_mem (haF i) (pow_mem hpF i)
  have hPpo : OrdGe ord Pp Q := by
    have := ge_sum_pow_sub ho (range n) a (fun i => i) (fun i _ => ha0 i) hp0 hg0 hpg
    rw [hP, sub_zero, zero_add] at this
    exact this
  have b1 : OrdGe ord (d Pp) (Q + δ - σ) := by
    by_cases h0 : Pp = 0
    · rw [h0, hd.zero]
      exact OrdGe.zero _
    · refine (hF Pp hPpF h0).mono ?_
      rcases hPpo with h | h
      · exact absurd h h0
      · linarith
  -- `P'(p) - P'(g)` is small
  set sp := ∑ i ∈ range n, (i : K) * a i * p ^ (i - 1) with hsp
  have b2 : OrdGe ord ((sp - s) * d p) (Q + δ - σ) := by
    have h := ge_sum_pow_sub ho (range n) (fun i => (i : K) * a i) (fun i => i - 1) hca hp0 hg0
      hpg
    exact (ho.ge_mul h (hF0 p hpF hp0)).mono (by linarith)
  -- `P^d(g) - P^d(p)` is small
  set PDg := ∑ i ∈ range n, d (a i) * g ^ i with hPDg
  set PDp := ∑ i ∈ range n, d (a i) * p ^ i with hPDp
  have b3 : OrdGe ord (PDg - PDp) (Q + δ - σ) := by
    have := ge_sum_pow_sub ho (range n) (fun i => d (a i)) (fun i => i)
      (fun i _ => hF0 (a i) (haF i) (ha0 i)) hg0 hp0 hgp
    exact this.mono (by linarith)
  -- the identity
  have e1 : (0 : K) = PDg + s * d g := by
    have := derivOn_sum_pow hd (range n) (fun i => hF₀E (haF i)) hgE
    rw [hP, hd.zero] at this
    exact this
  have e2 : d Pp = PDp + sp * d p := derivOn_sum_pow hd (range n) (fun i => hF₀E (haF i)) hpE
  have key : s * (d g - d p) = -(d Pp) + (sp - s) * d p - (PDg - PDp) := by
    linear_combination e2 - e1
  have hs0 : s ≠ 0 := hP'
  have hrhs : OrdGe ord (-(d Pp) + (sp - s) * d p - (PDg - PDp)) (Q + δ - σ) :=
    ho.ge_sub (ho.ge_add (ho.ge_neg b1) b2) b3
  have hdiff : OrdGe ord (d g - d p) (Q + δ - σ - ord s) := by
    have e3 : d g - d p = (-(d Pp) + (sp - s) * d p - (PDg - PDp)) / s := by
      rw [← key]
      field_simp
    rw [e3]
    exact ho.ge_div hrhs hs0
  have := ho.ge_add (hF0 p hpF hp0) (hdiff.mono (by linarith))
  rwa [add_sub_cancel] at this

/-- A nonzero polynomial is `Xⁱ p₁` with `p₁(0) ≠ 0`. -/
theorem exists_X_pow_mul {R : Type*} [CommRing R] [IsDomain R] {p : R[X]} (hp : p ≠ 0) :
    ∃ (i : ℕ) (p₁ : R[X]), p = X ^ i * p₁ ∧ p₁.coeff 0 ≠ 0 := by
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  refine ⟨_, q, by simpa using hq, fun h0 => hdvd ?_⟩
  simpa using X_dvd_iff.mpr h0

section Base

variable {E k' : IntermediateField ℝ K} {d : K → K} (hd : IsDerivOn E d) (hk'E : k' ≤ E)
  (hdk' : ∀ c ∈ k', d c ∈ k') {ord : K → ℚ} (ho : IsOrder ord)
  (hk' : ∀ c ∈ k', c ≠ 0 → ord c = 0) {π : K} (hπE : π ∈ E) (hπ0 : π ≠ 0) (hσ : 0 < ord π)

include hk' in
theorem ge_of_mem {c : K} (hc : c ∈ k') : OrdGe ord c 0 := by
  by_cases h0 : c = 0
  · exact Or.inl h0
  · exact Or.inr (hk' c hc h0).ge

include ho hk' hσ in
theorem ge_aeval_pi (p : k'[X]) : OrdGe ord (aeval π p) 0 := by
  rw [aeval_eq_sum_range]
  refine ho.ge_sum _ _ fun i _ => ?_
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
  exact (ho.ge_mul (ge_of_mem hk' (p.coeff i).2) (ho.ge_pow (Or.inr hσ.le) i)).mono (by simp)

include ho hk' hσ hdk' in
theorem ge_coeffDeriv_pi (p : k'[X]) : OrdGe ord (coeffDeriv d π p) 0 := by
  unfold coeffDeriv Polynomial.sum
  refine ho.ge_sum _ _ fun i _ => ?_
  exact (ho.ge_mul (ge_of_mem hk' (hdk' _ (p.coeff i).2)) (ho.ge_pow (Or.inr hσ.le) i)).mono
    (by simp)

include ho hk' hσ in
/-- A polynomial in `π` with nonzero constant term is a unit at the place. -/
theorem aeval_pi_unit {p : k'[X]} (hp : p.coeff 0 ≠ 0) :
    aeval π p ≠ 0 ∧ ord (aeval π p) = 0 := by
  rw [aeval_eq_sum_range, Finset.sum_range_succ', add_comm]
  have hc0 : (p.coeff 0 : K) ≠ 0 := fun h => hp (Subtype.ext h)
  have h0 : p.coeff 0 • π ^ 0 = (p.coeff 0 : K) := by
    rw [pow_zero, Algebra.smul_def, IntermediateField.algebraMap_apply, mul_one]
  rw [h0]
  refine ho.add_exact hc0 (hk' _ (p.coeff 0).2 hc0) (q' := ord π) ?_ hσ
  refine ho.ge_sum _ _ fun i _ => ?_
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, pow_succ]
  refine (ho.ge_mul (ge_of_mem hk' (p.coeff (i + 1)).2)
    (ho.ge_mul (ho.ge_pow (Or.inr hσ.le) i) (OrdGe.of_eq rfl))).mono ?_
  simp

include hd hk'E hdk' ho hk' hπE hσ in
theorem ge_deriv_aeval_pi {δ : ℚ} (hδ : δ ≤ 0) (hdπ : OrdGe ord (d π) δ) (p : k'[X]) :
    OrdGe ord (d (aeval π p)) δ := by
  rw [derivOn_aeval hd hk'E hπE]
  exact ho.ge_add ((ge_coeffDeriv_pi hdk' ho hk' hσ p).mono hδ)
    ((ho.ge_mul (ge_aeval_pi ho hk' hσ _) hdπ).mono (by simp))

include hd ho hπE hπ0 hσ in
theorem ge_deriv_pow_mul {δ : ℚ} (hdπ : OrdGe ord (d π) δ) {A : K} (hA : A ∈ E)
    (hA0 : OrdGe ord A 0) (hdA : OrdGe ord (d A) δ) (i : ℕ) :
    OrdGe ord (d (π ^ i * A)) (i * ord π - ord π + δ) := by
  rw [hd.mul _ (pow_mem hπE i) _ hA, derivOn_pow' hd hπE i]
  rcases i with _ | i
  · simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul, zero_add]
    exact hdA.mono (by linarith)
  · simp only [Nat.add_sub_cancel]
    refine ho.ge_add ?_ ?_
    · refine (ho.ge_mul (ho.ge_mul (ho.ge_mul (ge_natCast ho (i + 1)) (OrdGe.of_eq
        (ho.pow hπ0 i))) hdπ) hA0).mono ?_
      push_cast
      linarith
    · refine (ho.ge_mul (OrdGe.of_eq (ho.pow hπ0 (i + 1))) hdA).mono ?_
      push_cast
      linarith

include hd hk'E hdk' ho hk' hπE hπ0 hσ in
/-- **The bounds on `k'(π)`.** -/
theorem ordGe_derivOn_base {δ : ℚ} (hδ : δ ≤ 0) (hdπ : OrdGe ord (d π) δ)
    (hF₀E : IntermediateField.adjoin ℝ (insert π (k' : Set K)) ≤ E) :
    ∀ a ∈ IntermediateField.adjoin ℝ (insert π (k' : Set K)),
      (a ≠ 0 → OrdGe ord (d a) (ord a + δ - ord π)) ∧ (OrdGe ord a 0 → OrdGe ord (d a) δ) := by
  intro a ha
  obtain ⟨p, q, hq, rfl⟩ := exists_rep_of_mem_adjoin_insert ha
  by_cases hp : p = 0
  · rw [hp, map_zero, zero_div, hd.zero]
    exact ⟨fun _ => OrdGe.zero _, fun _ => OrdGe.zero _⟩
  have hq0 : q ≠ 0 := by rintro rfl; exact hq (map_zero _)
  obtain ⟨i, p₁, rfl, hp₁⟩ := exists_X_pow_mul hp
  obtain ⟨j, q₁, rfl, hq₁⟩ := exists_X_pow_mul hq0
  simp only [map_mul, map_pow, aeval_X] at hq ⊢
  have hmem : ∀ r : k'[X], aeval π r ∈ E := fun r =>
    hF₀E (aeval_mem_adjoin_insert π r)
  obtain ⟨hP0, hPo⟩ := aeval_pi_unit ho hk' hσ hp₁
  obtain ⟨hQ0, hQo⟩ := aeval_pi_unit ho hk' hσ hq₁
  set P := aeval π p₁
  set Q := aeval π q₁
  have hdP := ge_deriv_aeval_pi hd hk'E hdk' ho hk' hπE hσ hδ hdπ p₁
  have hdQ := ge_deriv_aeval_pi hd hk'E hdk' ho hk' hπE hσ hδ hdπ q₁
  have hA := ge_deriv_pow_mul hd ho hπE hπ0 hσ hdπ (hmem p₁) (Or.inr hPo.ge)
    hdP i
  have hB := ge_deriv_pow_mul hd ho hπE hπ0 hσ hdπ (hmem q₁) (Or.inr hQo.ge)
    hdQ j
  have hA0 : π ^ i * P ≠ 0 := mul_ne_zero (pow_ne_zero _ hπ0) hP0
  have hAo : ord (π ^ i * P) = i * ord π := by
    rw [ho.mul _ _ (pow_ne_zero _ hπ0) hP0, ho.pow hπ0, hPo, add_zero]
  have hBo : ord (π ^ j * Q) = j * ord π := by
    rw [ho.mul _ _ (pow_ne_zero _ hπ0) hQ0, ho.pow hπ0, hQo, add_zero]
  have hao : ord (π ^ i * P / (π ^ j * Q)) = (i - j : ℚ) * ord π := by
    rw [ho.div hA0 hq, hAo, hBo]
    ring
  have hda : d (π ^ i * P / (π ^ j * Q)) =
      (d (π ^ i * P) * (π ^ j * Q) - π ^ i * P * d (π ^ j * Q)) / (π ^ j * Q) ^ 2 :=
    hd.div (mul_mem (pow_mem hπE i) (hmem p₁)) (mul_mem (pow_mem hπE j) (hmem q₁)) hq
  have bound1 : OrdGe ord (d (π ^ i * P / (π ^ j * Q)))
      ((i - j : ℚ) * ord π + δ - ord π) := by
    rw [hda]
    have h1 := ho.ge_mul hA (OrdGe.of_eq hBo)
    have h2 := ho.ge_mul (OrdGe.of_eq hAo) hB
    have h3 := ho.ge_sub (h1.mono (le_refl ((i * ord π - ord π + δ) + j * ord π)))
      (h2.mono (show (i * ord π - ord π + δ) + j * ord π ≤ i * ord π + (j * ord π - ord π + δ)
        by linarith))
    have h4 := ho.ge_div h3 (pow_ne_zero 2 hq)
    refine h4.mono ?_
    rw [ho.pow hq, hBo]
    push_cast
    linarith
  refine ⟨fun _ => by rw [hao]; exact bound1, fun h0 => ?_⟩
  have hij : (j : ℚ) ≤ i := by
    rcases h0 with h0 | h0
    · exact absurd h0 (div_ne_zero hA0 hq)
    · rw [hao] at h0
      by_contra hc
      have : ((i : ℚ) - j) * ord π < 0 := mul_neg_of_neg_of_pos (by linarith) hσ
      linarith
  rcases (Nat.cast_le.mp hij).lt_or_eq with hlt | heq
  · refine bound1.mono ?_
    have : (1 : ℚ) ≤ i - j := by
      have := Nat.cast_le (α := ℚ) |>.mpr (Nat.succ_le_of_lt hlt)
      push_cast at this
      linarith
    nlinarith
  · subst heq
    have e : π ^ j * P / (π ^ j * Q) = P / Q := by
      field_simp
    rw [e, hd.div (hmem p₁) (hmem q₁) hQ0]
    have h1 := ho.ge_mul hdP (OrdGe.of_eq hQo)
    have h2 := ho.ge_mul (OrdGe.of_eq hPo) hdQ
    have h3 := ho.ge_sub (h1.mono (le_refl (δ + 0))) (h2.mono (show δ + 0 ≤ 0 + δ by linarith))
    refine (ho.ge_div h3 (pow_ne_zero 2 hQ0)).mono ?_
    rw [ho.pow hQ0, hQo]
    simp

end Base

end QS.MomentField.Puiseux
