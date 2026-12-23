module

public import QS.Lib.MomentFieldOrder
public import QS.Lib.MomentFieldPuiseuxPlace
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import QS.Lib.MomentFieldPuiseuxExtend
import QS.Lib.MomentFieldPuiseuxLocal
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Newton–Puiseux at a place over `z = ∞`: the unramified root

For `exists_puiseux_coef` (`MomentFieldDependenceSeries`, via `MomentFieldCoefData`).

* `exists_primitive`: finitely many elements algebraic over `L` lie in `L(h)` for one `h`. This
  uses Mathlib's primitive element theorem in characteristic zero.
* `ordGe_pow_sub`, `ordGe_binom`: for `a, c, ρ, d` of order `≥ 0`, `(c + ρ)ⁿ - cⁿ` has order
  `≥ ord ρ`, and `(a + d)ⁿ⁺¹ - aⁿ⁺¹ - (n + 1) aⁿ d` has order `≥ 2 ord d`.
* `newton_step`, `newton_iter`: Newton's iteration for `Xⁿ⁺¹ = u` with the fixed derivative
  `(n + 1) cⁿ`, where `c` is a unit with `cⁿ⁺¹ ≡ u` to order `σ > 0`. It takes place in any field
  `E₀ ∋ c, u` and reaches every order `(m + 1) σ`.
* `ordGe_root_sub`: if `vⁿ⁺¹ = u` and `v ≡ c`, every such approximation `a` satisfies `v ≡ a`
  to the same order.
* `exists_ord_eq_aeval`: if `v` is approximated to every order by elements of `E₀`, then each
  nonzero `p(v)`, `p ∈ E₀[X]`, has the order of a nonzero element of `E₀`.
* `exists_unramified_root`: the argument works in `E₀ = k̄(z, h₀)`, with a uniformizer `π`
  (`ord π = 1/e`) and residues. Take an `e`-th root `t` of `1/z` and `v = t/π`, whose residue
  is `c ∈ k̄`. Newton approximates `v` by elements of `E₀`, so every element of
  `E₀(v) ⊇ k̄(t, S)` has order in `(1/e) ℤ`.
-/

@[expose] public section

namespace QS.MomentField.CoefSeries

open Polynomial Puiseux

section Primitive

variable {Ω : Type*} [Field Ω]

/-- A finite extension `M` of a perfect field `L` inside `Ω` is `L(α)` for an `α` algebraic over
`L`. -/
theorem exists_primitive_aux {L : Type*} [Field L] [PerfectField L] [Algebra L Ω]
    (M : IntermediateField L Ω) [hfd : FiniteDimensional L M] :
    ∃ α : Ω, IsAlgebraic L α ∧ IntermediateField.adjoin L {α} = M := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L M
  have e := congrArg IntermediateField.lift hα
  rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] at e
  exact ⟨α, (isAlgebraic_algHom_iff M.val Subtype.val_injective).mpr (IsAlgebraic.of_finite L α),
    e⟩

/-- **Primitive element.** Finitely many elements algebraic over `L` lie in one `L(h)`. -/
theorem exists_primitive [Algebra ℝ Ω] [CharZero Ω] {L : IntermediateField ℝ Ω} {S : Set Ω}
    (hS : S.Finite) (halg : ∀ s ∈ S, IsAlgebraic L s) :
    ∃ h, IsAlgebraic L h ∧ S ⊆ IntermediateField.adjoin ℝ (insert h (L : Set Ω)) := by
  obtain ⟨α, hαalg, hα⟩ := exists_primitive_aux (IntermediateField.adjoin L S)
    (hfd := @IntermediateField.finiteDimensional_adjoin L _ Ω _ _ S hS.to_subtype
      fun x hx => (halg x hx).isIntegral)
  refine ⟨α, hαalg, fun s hs => ?_⟩
  have hsM : s ∈ IntermediateField.adjoin L ({α} : Set Ω) := by
    rw [hα]
    exact IntermediateField.subset_adjoin _ _ hs
  have e : IntermediateField.adjoin ℝ (insert α (L : Set Ω)) =
      (IntermediateField.adjoin L ({α} : Set Ω)).restrictScalars ℝ := by
    rw [IntermediateField.restrictScalars_adjoin, Set.union_singleton]
  rw [e]
  exact hsM

end Primitive

section Calculus

variable {Ω : Type*} [Field Ω] {ord : Ω → ℚ} (ho : IsOrder ord)
include ho

theorem ordGe_pow_sub {c ρ : Ω} (hc : OrdGe ord c 0) {q : ℚ} (hq : 0 ≤ q) (hρ : OrdGe ord ρ q)
    (n : ℕ) : OrdGe ord ((c + ρ) ^ n - c ^ n) q := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sub_self]; exact OrdGe.zero q
  | succ n ih =>
    have e : (c + ρ) ^ (n + 1) - c ^ (n + 1) = ((c + ρ) ^ n - c ^ n) * (c + ρ) + c ^ n * ρ := by
      ring
    rw [e]
    have hcρ : OrdGe ord (c + ρ) 0 := ho.ge_add hc (hρ.mono hq)
    have hcn : OrdGe ord (c ^ n) 0 := by simpa using ho.ge_pow hc n
    exact ho.ge_add ((ho.ge_mul ih hcρ).mono (by linarith))
      ((ho.ge_mul hcn hρ).mono (by linarith))

theorem ordGe_binom {a d : Ω} (ha : OrdGe ord a 0) {q : ℚ} (hq : 0 ≤ q) (hd : OrdGe ord d q)
    (n : ℕ) : OrdGe ord ((a + d) ^ (n + 1) - a ^ (n + 1) - ((n : Ω) + 1) * a ^ n * d) (2 * q) := by
  induction n with
  | zero =>
    have e : (a + d) ^ (0 + 1) - a ^ (0 + 1) - (((0 : ℕ) : Ω) + 1) * a ^ 0 * d = 0 := by
      push_cast
      ring
    rw [e]
    exact OrdGe.zero _
  | succ n ih =>
    have e : (a + d) ^ (n + 1 + 1) - a ^ (n + 1 + 1) - (((n + 1 : ℕ) : Ω) + 1) * a ^ (n + 1) * d =
        ((a + d) ^ (n + 1) - a ^ (n + 1) - ((n : Ω) + 1) * a ^ n * d) * (a + d) +
          ((n : Ω) + 1) * a ^ n * d ^ 2 := by
      push_cast
      ring
    rw [e]
    have had : OrdGe ord (a + d) 0 := ho.ge_add ha (hd.mono hq)
    have hn : OrdGe ord ((n : Ω) + 1) 0 := by
      have := ge_natCast ho (n + 1)
      push_cast at this
      exact this
    have han : OrdGe ord (a ^ n) 0 := by simpa using ho.ge_pow ha n
    have hd2 : OrdGe ord (d ^ 2) (2 * q) := by simpa using ho.ge_pow hd 2
    refine ho.ge_add ((ho.ge_mul ih had).mono (by linarith)) ?_
    exact ((ho.ge_mul (ho.ge_mul hn han) hd2).mono (by linarith))

/-- **One Newton step** for `Xⁿ⁺¹ = u` with the fixed derivative `(n + 1) cⁿ`, `c` a unit:
if `a ≡ c` to order `σ > 0` and `aⁿ⁺¹ - u` has order `≥ q ≥ σ`, the corrected `a` is still `≡ c`
and its defect has order `≥ q + σ`. -/
theorem newton_step {n : ℕ} (hn0 : ((n : Ω) + 1) ≠ 0) (hn : ord ((n : Ω) + 1) = 0) {c : Ω}
    (hc0 : c ≠ 0) (hc : ord c = 0) {σ q : ℚ} (hσ : 0 < σ) (hq : σ ≤ q) {u a : Ω}
    (ha : OrdGe ord (a - c) σ) (hD : OrdGe ord (a ^ (n + 1) - u) q) :
    OrdGe ord (a - (a ^ (n + 1) - u) * (((n : Ω) + 1) * c ^ n)⁻¹ - c) σ ∧
      OrdGe ord ((a - (a ^ (n + 1) - u) * (((n : Ω) + 1) * c ^ n)⁻¹) ^ (n + 1) - u) (q + σ) := by
  have hw0 : ((n : Ω) + 1) * c ^ n ≠ 0 := mul_ne_zero hn0 (pow_ne_zero _ hc0)
  have hw : ord (((n : Ω) + 1) * c ^ n) = 0 := by
    rw [ho.mul _ _ hn0 (pow_ne_zero _ hc0), ho.pow hc0, hn, hc]
    ring
  have hwi : ord (((n : Ω) + 1) * c ^ n)⁻¹ = 0 := by rw [ho.inv hw0, hw, neg_zero]
  have hwinv : ((n : Ω) + 1) * c ^ n * (((n : Ω) + 1) * c ^ n)⁻¹ = 1 := mul_inv_cancel₀ hw0
  have hc' : OrdGe ord c 0 := OrdGe.of_eq hc
  have haO : OrdGe ord a 0 := by
    have e : a = c + (a - c) := by ring
    rw [e]
    exact ho.ge_add hc' (ha.mono hσ.le)
  have hd : OrdGe ord (-((a ^ (n + 1) - u) * (((n : Ω) + 1) * c ^ n)⁻¹)) q := by
    refine ho.ge_neg ((ho.ge_mul hD (OrdGe.of_eq hwi)).mono ?_)
    linarith
  refine ⟨?_, ?_⟩
  · have e : a - (a ^ (n + 1) - u) * (((n : Ω) + 1) * c ^ n)⁻¹ - c =
        (a - c) + -((a ^ (n + 1) - u) * (((n : Ω) + 1) * c ^ n)⁻¹) := by ring
    rw [e]
    exact ho.ge_add ha (hd.mono hq)
  · have hR := ordGe_binom ho haO (hσ.le.trans hq) hd n
    have hP := ordGe_pow_sub ho hc' hσ.le ha n
    have e : (a - (a ^ (n + 1) - u) * (((n : Ω) + 1) * c ^ n)⁻¹) ^ (n + 1) - u =
        ((a + -((a ^ (n + 1) - u) * (((n : Ω) + 1) * c ^ n)⁻¹)) ^ (n + 1) - a ^ (n + 1) -
            ((n : Ω) + 1) * a ^ n * -((a ^ (n + 1) - u) * (((n : Ω) + 1) * c ^ n)⁻¹)) +
          (a ^ (n + 1) - u) * (-(((n : Ω) + 1) * ((c + (a - c)) ^ n - c ^ n)) *
            (((n : Ω) + 1) * c ^ n)⁻¹) := by
      linear_combination (-(a ^ (n + 1) - u)) * hwinv
    rw [e]
    refine ho.ge_add (hR.mono (by linarith)) ?_
    have h2 := ho.ge_mul hD (ho.ge_mul (ho.ge_neg (ho.ge_mul (OrdGe.of_eq hn) hP))
      (OrdGe.of_eq hwi))
    exact h2.mono (by linarith)

/-- **Newton's iteration.** If `cⁿ⁺¹ ≡ u` to order `σ > 0` in a field `E₀ ∋ c, u`, then for every
`m` some `a ∈ E₀` with `a ≡ c` to order `σ` has `aⁿ⁺¹ ≡ u` to order `(m + 1) σ`. -/
theorem newton_iter [Algebra ℝ Ω] {E₀ : IntermediateField ℝ Ω} {n : ℕ} (hn0 : ((n : Ω) + 1) ≠ 0)
    (hn : ord ((n : Ω) + 1) = 0) {c u : Ω} (hcE : c ∈ E₀) (huE : u ∈ E₀) (hc0 : c ≠ 0)
    (hc : ord c = 0) {σ : ℚ} (hσ : 0 < σ) (hcu : OrdGe ord (c ^ (n + 1) - u) σ) (m : ℕ) :
    ∃ a ∈ E₀, OrdGe ord (a - c) σ ∧ OrdGe ord (a ^ (n + 1) - u) ((m + 1) * σ) := by
  induction m with
  | zero =>
    refine ⟨c, hcE, by rw [sub_self]; exact OrdGe.zero σ, ?_⟩
    simpa using hcu
  | succ m ih =>
    obtain ⟨a, haE, ha, hD⟩ := ih
    have hq : σ ≤ (m + 1) * σ := by
      have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
      nlinarith
    obtain ⟨h1, h2⟩ := newton_step ho hn0 hn hc0 hc hσ hq ha hD
    refine ⟨_, ?_, h1, h2.mono (by push_cast; linarith)⟩
    have hn1 : ((n : Ω) + 1) ∈ E₀ := E₀.add_mem (E₀.natCast_mem n) E₀.one_mem
    exact E₀.sub_mem haE (E₀.mul_mem (E₀.sub_mem (pow_mem haE _) huE)
      (E₀.inv_mem (E₀.mul_mem hn1 (pow_mem hcE _))))

/-- **The root is approximated.** If `vⁿ⁺¹ = u`, `v ≡ c` to some positive order, `c` a unit and
`aⁿ⁺¹ ≡ u` to order `q`, `a ≡ c` to order `σ > 0`, then `v ≡ a` to order `q`. -/
theorem ordGe_root_sub {n : ℕ} (hn0 : ((n : Ω) + 1) ≠ 0) (hn : ord ((n : Ω) + 1) = 0) {c : Ω}
    (hc0 : c ≠ 0) (hc : ord c = 0) {v u : Ω} (hvu : v ^ (n + 1) = u) {r : ℚ} (hr : 0 < r)
    (hv : OrdGe ord (v - c) r) {σ q : ℚ} (hσ : 0 < σ) {a : Ω} (ha : OrdGe ord (a - c) σ)
    (hD : OrdGe ord (a ^ (n + 1) - u) q) : OrdGe ord (v - a) q := by
  by_cases hd0 : v - a = 0
  · exact Or.inl hd0
  refine Or.inr ?_
  by_contra hlt
  push Not at hlt
  have hdpos : 0 < ord (v - a) := by
    have e : v - a = (v - c) + -(a - c) := by ring
    have h := ho.ge_add (hv.mono (min_le_left r σ)) (ho.ge_neg (ha.mono (min_le_right r σ)))
    rw [← e] at h
    rcases h with h | h
    · exact absurd h hd0
    · exact lt_of_lt_of_le (lt_min hr hσ) h
  obtain ⟨ha0, haord⟩ : a ≠ 0 ∧ ord a = 0 := by
    have := ho.add_exact hc0 hc ha hσ
    rwa [add_sub_cancel] at this
  have haO : OrdGe ord a 0 := OrdGe.of_eq haord
  have hR := ordGe_binom ho haO hdpos.le (OrdGe.of_eq rfl : OrdGe ord (v - a) (ord (v - a))) n
  have e : ((n : Ω) + 1) * a ^ n * (v - a) =
      -(a ^ (n + 1) - u) + -((a + (v - a)) ^ (n + 1) - a ^ (n + 1) -
        ((n : Ω) + 1) * a ^ n * (v - a)) := by
    rw [← hvu]
    ring
  have hsum := ho.ge_add ((ho.ge_neg hD).mono (min_le_left q (2 * ord (v - a))))
    ((ho.ge_neg hR).mono (min_le_right q (2 * ord (v - a))))
  rw [← e] at hsum
  have hne : ((n : Ω) + 1) * a ^ n * (v - a) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hn0 (pow_ne_zero _ ha0)) hd0
  have hord : ord (((n : Ω) + 1) * a ^ n * (v - a)) = ord (v - a) := by
    rw [ho.mul _ _ (mul_ne_zero hn0 (pow_ne_zero _ ha0)) hd0, ho.mul _ _ hn0 (pow_ne_zero _ ha0),
      ho.pow ha0, hn, haord]
    ring
  exact hsum.false_of_exact hne hord (lt_min hlt (by linarith))

end Calculus

section Approx

variable {Ω : Type*} [Field Ω] [Algebra ℝ Ω] {ord : Ω → ℚ} (ho : IsOrder ord)
include ho

/-- If `v` (of order `≥ 0`) is approximated to every order by elements `a ∈ E₀` of order `≥ 0`, then
each nonzero `p(v)`, `p ∈ E₀[X]`, has the order of a nonzero element of `E₀`. -/
theorem exists_ord_eq_aeval {E₀ : IntermediateField ℝ Ω} {σ : ℚ} (hσ : 0 < σ) {v : Ω}
    (hv : OrdGe ord v 0)
    (happrox : ∀ m : ℕ, ∃ a ∈ E₀, OrdGe ord a 0 ∧ OrdGe ord (v - a) ((m + 1) * σ))
    (p : E₀[X]) (hp : aeval v p ≠ 0) : ∃ x ∈ E₀, x ≠ 0 ∧ ord x = ord (aeval v p) := by
  set s := Finset.range (p.natDegree + 1)
  set q₀ : ℚ := -∑ i ∈ s, |ord (p.coeff i : Ω)|
  have hcoef : ∀ i ∈ s, OrdGe ord (p.coeff i : Ω) q₀ := by
    intro i hi
    refine Or.inr ?_
    have h1 : |ord (p.coeff i : Ω)| ≤ ∑ i ∈ s, |ord (p.coeff i : Ω)| :=
      Finset.single_le_sum (f := fun i => |ord (p.coeff i : Ω)|) (fun j _ => abs_nonneg _) hi
    have h2 := neg_abs_le (ord (p.coeff i : Ω))
    simp only [q₀]
    linarith
  have hsum : ∀ x : Ω, aeval x p = ∑ i ∈ s, (p.coeff i : Ω) * x ^ i := by
    intro x
    rw [aeval_eq_sum_range]
    rfl
  obtain ⟨m, hm⟩ := exists_nat_gt ((ord (aeval v p) - q₀) / σ)
  obtain ⟨a, haE, ha, hva⟩ := happrox m
  have hdiff := ge_sum_pow_sub ho s (fun i => (p.coeff i : Ω)) (fun i => i) hcoef hv ha hva
  rw [← hsum, ← hsum] at hdiff
  have hgt : ord (aeval v p) < q₀ + (m + 1) * σ := by
    rw [div_lt_iff₀ hσ] at hm
    nlinarith
  obtain ⟨hne, hord⟩ := ho.add_exact hp rfl (ho.ge_neg hdiff) hgt
  have e : aeval v p + -(aeval v p - aeval a p) = aeval a p := by ring
  rw [e] at hne hord
  refine ⟨aeval a p, ?_, hne, hord⟩
  rw [hsum]
  exact E₀.sum_mem fun i _ => E₀.mul_mem (p.coeff i).2 (pow_mem haE i)

end Approx

section Main

variable {Ω : Type*} [Field Ω] [Algebra ℝ Ω]

/-- **Newton–Puiseux at the place: an unramified root.** Let `Ω` be algebraically closed of
characteristic zero, `ord` an order of `Ω` trivial on `k`, `z ≠ 0` with `ord z = -1`, and `S`
finite with every element algebraic over `k(z)`. Then for some `e ≥ 1` and some `t` with
`t^e z = 1` every nonzero element of `k̄(t, S)` has order in `(1/e) ℤ`: after adjoining an `e`-th
root of `1/z` the place is unramified over `k̄(t)`.

Proof. A primitive element `h₀` gives `S ⊆ E₀ = k̄(z, h₀)`; `exists_uniformizer_core` gives
`π ∈ E₀` with `ord π = 1/e` and all orders on `E₀` in `(1/e) ℤ`. Take `tᵉ = 1/z`; `v = t/π` is
a unit with `vᵉ = u ∈ E₀`, and `exists_residue_core` (on `k̄(z, h₁) ∋ h₀, t`) gives its
residue `c ∈ k̄`, `c ≠ 0`. Newton's iteration (`newton_iter`, using `ord e = 0`) approximates
`v` to every order by elements of `E₀` (`ordGe_root_sub`), so each `p(v)`, `p ∈ E₀[X]`, has
the order of an element of `E₀` (`exists_ord_eq_aeval`), and `k̄(t, S) ⊆ E₀(v)`. -/
theorem exists_unramified_root [IsAlgClosed Ω] [CharZero Ω]
    {k : IntermediateField ℝ Ω} {z : Ω} {S : Set Ω} (hS : S.Finite)
    (halg : ∀ s ∈ S, IsAlgebraic (IntermediateField.adjoin ℝ (insert z (k : Set Ω))) s)
    {ord : Ω → ℚ} (ho : IsOrder ord) (hk : ∀ c ∈ k, c ≠ 0 → ord c = 0) (hz : ord z = -1)
    (hz0 : z ≠ 0) :
    ∃ (e : ℕ) (t : Ω), 0 < e ∧ t ^ e * z = 1 ∧
      ∀ g ∈ IntermediateField.adjoin ℝ (S ∪ insert t (algClosure k : Set Ω)), g ≠ 0 →
        ∃ j : ℤ, ord g = j / e := by
  set B := IntermediateField.adjoin ℝ (insert z (k : Set Ω)) with hBdef
  have hzB : z ∈ B := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  -- `k̄(z, h) ⊇ B(h)`
  have hBle : ∀ h : Ω, IntermediateField.adjoin ℝ (insert h (B : Set Ω)) ≤
      IntermediateField.adjoin ℝ (insert h (insert z (algClosure k : Set Ω))) := by
    intro h
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with hx | hx
    · rw [hx]
      exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    · have hB : B ≤ IntermediateField.adjoin ℝ (insert h (insert z (algClosure k : Set Ω))) := by
        rw [hBdef, IntermediateField.adjoin_le_iff]
        intro y hy
        rcases hy with hy | hy
        · rw [hy]
          exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        · exact IntermediateField.subset_adjoin _ _
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (le_algClosure k hy)))
      exact hB hx
  -- `E₀ = k̄(z, h₀) ⊇ S` with its uniformizer `π`
  obtain ⟨h₀, hh₀, hSh₀⟩ := exists_primitive hS halg
  have hSE₀ : S ⊆ IntermediateField.adjoin ℝ (insert h₀ (insert z (algClosure k : Set Ω))) :=
    fun s hs => hBle h₀ (hSh₀ hs)
  have hkbE₀ : ∀ c ∈ algClosure k,
      c ∈ IntermediateField.adjoin ℝ (insert h₀ (insert z (algClosure k : Set Ω))) := fun c hc =>
    IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc))
  have hzE₀ : z ∈ IntermediateField.adjoin ℝ (insert h₀ (insert z (algClosure k : Set Ω))) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨π, hπE, hπ0, e, he, hπ, hE₀⟩ := exists_uniformizer_core hh₀ ho hk hz hz0
  -- `tᵉ = 1/z`
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq z⁻¹ he
  have hte : t ^ e * z = 1 := by rw [ht, inv_mul_cancel₀ hz0]
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow he.ne', zero_mul] at hte
    exact zero_ne_one hte
  have heQ : (0 : ℚ) < e := by exact_mod_cast he
  have htord : ord t = 1 / e := by
    have h1 := ho.pow ht0 e
    rw [ht, ho.inv hz0, hz] at h1
    rw [eq_div_iff heQ.ne']
    linarith
  -- `v = t/π` is a unit with `vᵉ = u ∈ E₀`
  have hv0 : t * π⁻¹ ≠ 0 := mul_ne_zero ht0 (inv_ne_zero hπ0)
  have hvord : ord (t * π⁻¹) = 0 := by
    rw [ho.mul _ _ ht0 (inv_ne_zero hπ0), ho.inv hπ0, htord, hπ]
    ring
  have hvu : (t * π⁻¹) ^ e = z⁻¹ * (π ^ e)⁻¹ := by rw [mul_pow, ht, inv_pow]
  have huE : z⁻¹ * (π ^ e)⁻¹ ∈
      IntermediateField.adjoin ℝ (insert h₀ (insert z (algClosure k : Set Ω))) :=
    mul_mem (inv_mem hzE₀) (inv_mem (pow_mem hπE e))
  -- the residue `c ∈ k̄` of `v`, in `E₁ = k̄(z, h₁) ∋ h₀, t`
  have htalg : IsAlgebraic B t := by
    refine ⟨X ^ e - C ⟨z⁻¹, inv_mem hzB⟩, X_pow_sub_C_ne_zero he _, ?_⟩
    simp [ht]
  obtain ⟨h₁, hh₁, hh₁sub⟩ := exists_primitive (S := {h₀, t}) (Set.toFinite _) (by
    intro x hx
    rcases hx with hx | hx
    · rw [hx]
      exact hh₀
    · rw [Set.mem_singleton_iff.mp hx]
      exact htalg)
  have hE₀E₁ : IntermediateField.adjoin ℝ (insert h₀ (insert z (algClosure k : Set Ω))) ≤
      IntermediateField.adjoin ℝ (insert h₁ (insert z (algClosure k : Set Ω))) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with hx | hx | hx
    · rw [hx]
      exact hBle h₁ (hh₁sub (Set.mem_insert _ _))
    · rw [hx]
      exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact IntermediateField.subset_adjoin _ _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx))
  have hvE₁ : t * π⁻¹ ∈ IntermediateField.adjoin ℝ (insert h₁ (insert z (algClosure k : Set Ω))) :=
    mul_mem (hBle h₁ (hh₁sub (Set.mem_insert_of_mem _ (Set.mem_singleton t))))
      (inv_mem (hE₀E₁ hπE))
  obtain ⟨c, hckb, hvc⟩ := exists_residue_core hh₁ ho hk hz hz0 _ hvE₁ (OrdGe.of_eq hvord)
  obtain ⟨r, hr, hvcr⟩ : ∃ r : ℚ, 0 < r ∧ OrdGe ord (t * π⁻¹ - c) r := by
    rcases hvc with h | h
    · exact ⟨1, one_pos, Or.inl h⟩
    · exact ⟨ord (t * π⁻¹ - c), h, Or.inr le_rfl⟩
  obtain ⟨hc0, hcord⟩ : c ≠ 0 ∧ ord c = 0 := by
    have := ho.add_exact hv0 hvord (ho.ge_neg hvcr) hr
    rwa [show t * π⁻¹ + -(t * π⁻¹ - c) = c by ring] at this
  -- Newton in `E₀`
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
  have hn0 : ((n : Ω) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hn : ord ((n : Ω) + 1) = 0 := hk _ (add_mem (natCast_mem k n) (one_mem k)) hn0
  have hσ : (0 : ℚ) < 1 / ((n + 1 : ℕ) : ℚ) := by positivity
  have hcu : OrdGe ord (c ^ (n + 1) - z⁻¹ * (π ^ (n + 1))⁻¹) (1 / ((n + 1 : ℕ) : ℚ)) := by
    have h1 := ordGe_pow_sub ho (OrdGe.of_eq hcord) hr.le hvcr (n + 1)
    rw [show c + (t * π⁻¹ - c) = t * π⁻¹ by ring, hvu] at h1
    have h2 : c ^ (n + 1) - z⁻¹ * (π ^ (n + 1))⁻¹ = -(z⁻¹ * (π ^ (n + 1))⁻¹ - c ^ (n + 1)) := by
      ring
    by_cases h0 : z⁻¹ * (π ^ (n + 1))⁻¹ - c ^ (n + 1) = 0
    · rw [h2, h0, neg_zero]
      exact OrdGe.zero _
    rcases h1 with h1 | h1
    · exact absurd h1 h0
    obtain ⟨j, hj⟩ := hE₀ _ (sub_mem huE (pow_mem (hkbE₀ c hckb) _)) h0
    rw [hπ] at hj
    refine Or.inr ?_
    rw [h2, ho.neg h0, hj]
    have hjσ : 0 < (j : ℚ) * (1 / ((n + 1 : ℕ) : ℚ)) := by
      rw [← hj]
      linarith
    have hjpos : (0 : ℚ) < j := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hj1 : (1 : ℤ) ≤ j := by
      have : (0 : ℤ) < j := by exact_mod_cast hjpos
      omega
    exact le_mul_of_one_le_left hσ.le (by exact_mod_cast hj1)
  have happrox : ∀ m : ℕ, ∃ a ∈ IntermediateField.adjoin ℝ
      (insert h₀ (insert z (algClosure k : Set Ω))), OrdGe ord a 0 ∧
      OrdGe ord (t * π⁻¹ - a) ((m + 1) * (1 / ((n + 1 : ℕ) : ℚ))) := by
    intro m
    obtain ⟨a, haE, ha, hD⟩ := newton_iter ho hn0 hn (hkbE₀ c hckb) huE hc0 hcord hσ hcu m
    refine ⟨a, haE, ?_, ordGe_root_sub ho hn0 hn hc0 hcord hvu hr hvcr hσ ha hD⟩
    have e : a = c + (a - c) := by ring
    rw [e]
    exact ho.ge_add (OrdGe.of_eq hcord) (ha.mono hσ.le)
  -- `k̄(t, S) ⊆ E₀(v)`
  refine ⟨n + 1, t, Nat.succ_pos n, hte, ?_⟩
  intro g hg hg0
  have hE₀E₂ : ∀ x ∈ IntermediateField.adjoin ℝ (insert h₀ (insert z (algClosure k : Set Ω))),
      x ∈ IntermediateField.adjoin ℝ (insert (t * π⁻¹)
        (IntermediateField.adjoin ℝ (insert h₀ (insert z (algClosure k : Set Ω))) : Set Ω)) :=
    fun x hx => IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hx)
  have hle : IntermediateField.adjoin ℝ (S ∪ insert t (algClosure k : Set Ω)) ≤
      IntermediateField.adjoin ℝ (insert (t * π⁻¹)
        (IntermediateField.adjoin ℝ (insert h₀ (insert z (algClosure k : Set Ω))) : Set Ω)) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with hx | hx | hx
    · exact hE₀E₂ x (hSE₀ hx)
    · have e : x = t * π⁻¹ * π := by rw [hx, mul_assoc, inv_mul_cancel₀ hπ0, mul_one]
      rw [e]
      exact mul_mem (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)) (hE₀E₂ π hπE)
    · exact hE₀E₂ x (hkbE₀ x hx)
  obtain ⟨p, q, hq0, hgpq⟩ := exists_rep_of_mem_adjoin_insert (hle hg)
  have hp0 : aeval (t * π⁻¹) p ≠ 0 := by
    intro h
    rw [h, zero_div] at hgpq
    exact hg0 hgpq
  have hvO : OrdGe ord (t * π⁻¹) 0 := OrdGe.of_eq hvord
  obtain ⟨x₁, hx₁E, hx₁0, hx₁⟩ := exists_ord_eq_aeval ho hσ hvO happrox p hp0
  obtain ⟨x₂, hx₂E, hx₂0, hx₂⟩ := exists_ord_eq_aeval ho hσ hvO happrox q hq0
  obtain ⟨j₁, hj₁⟩ := hE₀ x₁ hx₁E hx₁0
  obtain ⟨j₂, hj₂⟩ := hE₀ x₂ hx₂E hx₂0
  refine ⟨j₁ - j₂, ?_⟩
  rw [hgpq, ho.div hp0 hq0, ← hx₁, ← hx₂, hj₁, hj₂, hπ]
  push_cast
  ring

end Main

end QS.MomentField.CoefSeries
