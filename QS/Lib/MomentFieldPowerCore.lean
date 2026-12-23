module

public import QS.Lib.MomentFieldOrder
public import QS.Lib.MomentFieldDeriv
import QS.Lib.MomentFieldValuationPole
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The power rule from a uniformizer: the order calculus

The elementary part of `exists_power_rule` (`MomentFieldLocal`), with no field theory.

* `powerRule_of_uniformizer`: if every order on `L` is a multiple of `σ = ord τ > 0` and
  `ord (D g) ≥ ord (D τ)` for every unit `g` of `L` (`D/Dτ` preserves the valuation ring), the
  power rule holds with `u = Dτ/(στ)`, `θ = σ - ord Dτ`: writing `f = τ^k g`,
  `D f - (ord f) u f = τ^k D g`.
* `ordGe_deriv_of_relation`: the continuity of `D` at the place, without completions. Let `g`
  satisfy `P(g) = 0`, `P'(g) ≠ 0` for a polynomial `P` with coefficients of order `≥ 0` in a
  field `F` on which `D` obeys the power rule, and let `g` be approximable by elements `p ∈ F`
  to any order (`ord (g - p) ≥ Nσ`). Then `ord (D g) ≥ ord (D τ)`: from `P(g) = 0` and
  `P(p) ≈ 0`, `P'(g) (D g - D p) = -D(P(p)) + (P'(p) - P'(g)) D p - (P^D(g) - P^D(p))` has
  order `≥ (N - 1)σ + ord Dτ`, and `N` is chosen above `ord P'(g)/σ`.
* `exists_trunc`: approximations from residues, by induction on `N`.
-/

@[expose] public section

namespace QS.MomentField

open Finset

variable {K : Type*} [Field K]

namespace IsOrder

variable {ord : K → ℚ} (ho : IsOrder ord)
include ho

theorem zpow {a : K} (ha : a ≠ 0) (k : ℤ) : ord (a ^ k) = k * ord a := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, ho.pow ha]
    push_cast
    ring
  · rw [zpow_neg, zpow_natCast, ho.inv (pow_ne_zero _ ha), ho.pow ha]
    push_cast
    ring

theorem ge_natCast (n : ℕ) : OrdGe ord (n : K) 0 := by
  induction n with
  | zero => simpa using OrdGe.zero (ord := ord) (0 : ℚ)
  | succ k ih =>
    push_cast
    exact ho.ge_add ih (OrdGe.of_eq ho.one)

/-- A polynomial expression is Lipschitz: `Σ cᵢ xᵉⁱ - Σ cᵢ yᵉⁱ` has order `≥ q + r` if the
coefficients have order `≥ q`, `x, y` order `≥ 0` and `x - y` order `≥ r`. -/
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

end IsOrder

variable [Algebra ℝ K] {D : K → K}

namespace IsRealDeriv

variable (hD : IsRealDeriv D)
include hD

theorem pow' (x : K) (i : ℕ) : D (x ^ i) = (i : K) * x ^ (i - 1) * D x := by
  rcases i with _ | i
  · simp [hD.one]
  · rw [hD.pow]
    simp

/-- The derivative of a polynomial expression `Σ cᵢ xⁱ`. -/
theorem sum_pow (s : Finset ℕ) (c : ℕ → K) (x : K) :
    D (∑ i ∈ s, c i * x ^ i) =
      ∑ i ∈ s, D (c i) * x ^ i + (∑ i ∈ s, (i : K) * c i * x ^ (i - 1)) * D x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hD.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, hD.add, ih, hD.mul,
      hD.pow' x i]
    ring

/-- The derivative of an integer power. -/
theorem zpow {τ : K} (hτ : τ ≠ 0) (k : ℤ) : D (τ ^ k) = k * τ ^ k / τ * D τ := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, hD.pow' τ n]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
  · rw [zpow_neg, zpow_natCast, hD.inv (pow_ne_zero _ hτ), hD.pow' τ n]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

end IsRealDeriv

/-- **The power rule from a uniformizer.** If the orders of `L` are multiples of `σ = ord τ > 0`
and `ord (D g) ≥ ord (D τ)` for every `g ∈ L` of order `0`, then `D f - (ord f) u f` has order
`≥ ord f - θ + σ` with `u = Dτ/(στ)` and `θ = σ - ord Dτ = -ord u`. -/
theorem powerRule_of_uniformizer [CharZero K] (hD : IsRealDeriv D) {ord : K → ℚ}
    (ho : IsOrder ord) {L : IntermediateField ℝ K} {τ : K} (hτL : τ ∈ L) (hτ0 : τ ≠ 0)
    (hσ : 0 < ord τ) (hDτ : D τ ≠ 0) (hσK : ord ((ord τ : ℚ) : K) = 0)
    (hdisc : ∀ f ∈ L, f ≠ 0 → ∃ k : ℤ, ord f = k * ord τ)
    (hcont : ∀ g ∈ L, g ≠ 0 → ord g = 0 → OrdGe ord (D g) (ord (D τ))) :
    0 < ord τ ∧ D τ / ((ord τ : K) * τ) ≠ 0 ∧
      ord (D τ / ((ord τ : K) * τ)) = -(ord τ - ord (D τ)) ∧
      ∀ f ∈ L, f ≠ 0 → OrdGe ord (D f - (ord f : K) * (D τ / ((ord τ : K) * τ)) * f)
        (ord f - (ord τ - ord (D τ)) + ord τ) := by
  have hσ0 : ((ord τ : ℚ) : K) ≠ 0 := Rat.cast_ne_zero.mpr hσ.ne'
  have hden : ((ord τ : ℚ) : K) * τ ≠ 0 := mul_ne_zero hσ0 hτ0
  refine ⟨hσ, div_ne_zero hDτ hden, ?_, ?_⟩
  · rw [ho.div hDτ hden, ho.mul _ _ hσ0 hτ0, hσK]
    ring
  intro f hf hf0
  obtain ⟨k, hk⟩ := hdisc f hf hf0
  have hτk : τ ^ k ≠ 0 := zpow_ne_zero k hτ0
  set g := f / τ ^ k with hg
  have hgL : g ∈ L := div_mem hf (zpow_mem hτL k)
  have hg0 : g ≠ 0 := div_ne_zero hf0 hτk
  have hgo : ord g = 0 := by
    rw [hg, ho.div hf0 hτk, ho.zpow hτ0, hk]
    ring
  have hfg : f = g * τ ^ k := by
    rw [hg]
    field_simp
  have key : D f - (ord f : K) * (D τ / ((ord τ : K) * τ)) * f = τ ^ k * D g := by
    rw [hfg, hD.mul, hD.zpow hτ0, ← hfg, hk]
    rw [hfg]
    push_cast
    field_simp
    ring
  rw [key]
  refine (ho.ge_mul (OrdGe.of_eq (ho.zpow hτ0 k)) (hcont g hgL hg0 hgo)).mono ?_
  rw [hk]
  linarith

/-- **Continuity of `D` at the place** (no completion). See the module docstring. -/
theorem ordGe_deriv_of_relation (hD : IsRealDeriv D) {ord : K → ℚ} (ho : IsOrder ord)
    {F : IntermediateField ℝ K} {σ δ : ℚ} (hσ : 0 < σ)
    (hF : ∀ a ∈ F, a ≠ 0 → OrdGe ord (D a) (ord a + δ - σ))
    (hF0 : ∀ a ∈ F, OrdGe ord a 0 → OrdGe ord (D a) δ) {g : K}
    (htr : ∀ N : ℕ, ∃ p ∈ F, OrdGe ord p 0 ∧ OrdGe ord (g - p) (N * σ))
    {n : ℕ} {a : ℕ → K} (haF : ∀ i, a i ∈ F) (ha0 : ∀ i, OrdGe ord (a i) 0)
    (hP : ∑ i ∈ range n, a i * g ^ i = 0)
    (hP' : ∑ i ∈ range n, (i : K) * a i * g ^ (i - 1) ≠ 0) :
    OrdGe ord (D g) δ := by
  set s := ∑ i ∈ range n, (i : K) * a i * g ^ (i - 1) with hs
  have hca : ∀ i ∈ range n, OrdGe ord ((i : K) * a i) 0 := fun i _ =>
    (ho.ge_mul (ho.ge_natCast i) (ha0 i)).mono (by simp)
  -- the precision
  set N : ℕ := ⌈ord s / σ⌉₊ + 1 with hNdef
  have hN : ord s + σ ≤ N * σ := by
    have h1 : ord s / σ ≤ ⌈ord s / σ⌉₊ := Nat.le_ceil _
    have h2 : ord s ≤ ⌈ord s / σ⌉₊ * σ := (div_le_iff₀ hσ).mp h1
    rw [hNdef]
    push_cast
    linarith
  obtain ⟨p, hpF, hp0, hgp⟩ := htr N
  have hNσ : (0 : ℚ) ≤ N * σ := by positivity
  have hg0 : OrdGe ord g 0 := by
    have := ho.ge_add hp0 (hgp.mono hNσ)
    rwa [add_sub_cancel] at this
  have hpg : OrdGe ord (p - g) (N * σ) := by
    have := ho.ge_neg hgp
    rwa [neg_sub] at this
  -- `P(p)` is small
  set Pp := ∑ i ∈ range n, a i * p ^ i with hPp
  have hPpF : Pp ∈ F := sum_mem fun i _ => mul_mem (haF i) (pow_mem hpF i)
  have hPpo : OrdGe ord Pp (N * σ) := by
    have := ho.ge_sum_pow_sub (range n) a (fun i => i) (fun i _ => ha0 i) hp0 hg0 hpg
    rw [hP, sub_zero, zero_add] at this
    exact this
  have b1 : OrdGe ord (D Pp) (N * σ + δ - σ) := by
    by_cases h0 : Pp = 0
    · rw [h0, hD.zero]
      exact OrdGe.zero _
    · refine (hF Pp hPpF h0).mono ?_
      rcases hPpo with h | h
      · exact absurd h h0
      · linarith
  -- `P'(p) - P'(g)` is small
  set sp := ∑ i ∈ range n, (i : K) * a i * p ^ (i - 1) with hsp
  have b2 : OrdGe ord ((sp - s) * D p) (N * σ + δ - σ) := by
    have h := ho.ge_sum_pow_sub (range n) (fun i => (i : K) * a i) (fun i => i - 1) hca hp0 hg0
      hpg
    exact (ho.ge_mul h (hF0 p hpF hp0)).mono (by linarith)
  -- `P^D(g) - P^D(p)` is small
  set PDg := ∑ i ∈ range n, D (a i) * g ^ i with hPDg
  set PDp := ∑ i ∈ range n, D (a i) * p ^ i with hPDp
  have b3 : OrdGe ord (PDg - PDp) (N * σ + δ - σ) :=
    (ho.ge_sum_pow_sub (range n) (fun i => D (a i)) (fun i => i)
      (fun i _ => hF0 (a i) (haF i) (ha0 i)) hg0 hp0 hgp).mono (by linarith)
  -- the identity
  have e1 : (0 : K) = PDg + s * D g := by
    have := hD.sum_pow (range n) a g
    rw [hP, hD.zero] at this
    exact this
  have e2 : D Pp = PDp + sp * D p := hD.sum_pow (range n) a p
  have key : s * (D g - D p) = -(D Pp) + (sp - s) * D p - (PDg - PDp) := by
    linear_combination e2 - e1
  have hs0 : s ≠ 0 := hP'
  have hrhs : OrdGe ord (-(D Pp) + (sp - s) * D p - (PDg - PDp)) (N * σ + δ - σ) :=
    ho.ge_sub (ho.ge_add (ho.ge_neg b1) b2) b3
  have hdiff : OrdGe ord (D g - D p) (N * σ + δ - σ - ord s) := by
    have e3 : D g - D p = (-(D Pp) + (sp - s) * D p - (PDg - PDp)) / s := by
      rw [← key]
      field_simp
    rw [e3]
    exact ho.ge_div hrhs hs0
  have := ho.ge_add (hF0 p hpF hp0) (hdiff.mono (by linarith))
  rwa [add_sub_cancel] at this

/-- **Approximation from residues.** If every element of `L` of order `≥ 0` is congruent modulo
`τ` to an element of `F ≤ L` of order `≥ 0`, it is congruent modulo `τᴺ` to one, for every `N`. -/
theorem exists_trunc {ord : K → ℚ} (ho : IsOrder ord) {L F : IntermediateField ℝ K}
    (hFL : F ≤ L) {τ : K} (hτF : τ ∈ F) (hτ0 : τ ≠ 0) (hσ : 0 < ord τ)
    (hres : ∀ g ∈ L, OrdGe ord g 0 → ∃ c ∈ F, OrdGe ord c 0 ∧ OrdGe ord (g - c) (ord τ)) :
    ∀ N : ℕ, ∀ g ∈ L, OrdGe ord g 0 →
      ∃ p ∈ F, OrdGe ord p 0 ∧ OrdGe ord (g - p) (N * ord τ) := by
  intro N
  induction N with
  | zero =>
    intro g _ hg
    exact ⟨0, zero_mem F, OrdGe.zero _, by simpa using hg⟩
  | succ N ih =>
    intro g hg hg0
    obtain ⟨c, hcF, hc0, hgc⟩ := hres g hg hg0
    set g1 := (g - c) / τ with hg1
    have hg1L : g1 ∈ L := div_mem (sub_mem hg (hFL hcF)) (hFL hτF)
    have hg10 : OrdGe ord g1 0 := by
      have := ho.ge_div hgc hτ0
      rwa [sub_self] at this
    obtain ⟨p1, hp1F, hp10, hgp1⟩ := ih g1 hg1L hg10
    refine ⟨c + τ * p1, add_mem hcF (mul_mem hτF hp1F), ?_, ?_⟩
    · exact ho.ge_add hc0 ((ho.ge_mul (OrdGe.of_eq rfl) hp10).mono (by linarith))
    · have e : g - (c + τ * p1) = τ * (g1 - p1) := by
        rw [hg1]
        field_simp
        ring
      rw [e]
      refine (ho.ge_mul (OrdGe.of_eq rfl) hgp1).mono ?_
      push_cast
      linarith

end QS.MomentField
