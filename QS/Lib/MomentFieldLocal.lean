module

public import QS.Lib.MomentFieldOrder
public import QS.Lib.MomentFieldDeriv
public import Mathlib.RingTheory.Algebraic.Basic
import QS.Lib.MomentFieldPowerPlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The power rule at a place of a function field of one variable

`IsPowerRule ord D L u θ σ`: on the intermediate field `L`, the derivation `D` acts on leading
terms by the power rule `D f = (ord f) u f + (order ≥ ord f - θ + σ)`, where `ord u = -θ` and
`σ > 0`. At a place of a function field of one variable over `ℂ` with local parameter `τ`
(`ord τ = σ`), `u = Dτ/(σ τ)`: writing `f = Σ a_k τ^k` (residue field `ℂ`), `D = Dτ · d/dτ`.

* `exists_power_rule` (`MomentFieldPower*`): such data exist for any order of
  `K` trivial on `ℝ(i)` and nontrivial on a finitely generated field `L ∋ i` closed under `D`,
  algebraic over `ℝ(i, z)` with `D z ≠ 0`.
* Consequences: `IsPowerRule.ord_deriv` (exact order `ord f - θ` if `ord f ≠ 0`),
  `IsPowerRule.ordGe_deriv` (`D` lowers lower bounds by `θ`), `IsPowerRule.ordGe_deriv_unit`.
-/

@[expose] public section

namespace QS.MomentField

variable {K : Type*} [Field K] [Algebra ℝ K]

/-- The power rule for `D` on `L` at the order `ord`. -/
structure IsPowerRule (ord : K → ℚ) (D : K → K) (L : IntermediateField ℝ K) (u : K) (θ σ : ℚ) :
    Prop where
  closed : ∀ f ∈ L, D f ∈ L
  sigma_pos : 0 < σ
  u_ne : u ≠ 0
  u_ord : ord u = -θ
  rule : ∀ f ∈ L, f ≠ 0 → OrdGe ord (D f - (ord f : K) * u * f) (ord f - θ + σ)

/-- **Power rule at a place.** Let `L ∋ i` be finitely generated and closed under `D`, with every
element algebraic over `ℝ(i, z)`, `D z ≠ 0`, and let `ord` be trivial on `ℝ(i)` and nontrivial
on `L`. Then `ord` restricts to a place of the function field `L` of one variable over `ℂ`,
and with a local parameter `τ`, `σ = ord τ`, `u = Dτ/(στ)`, `θ = -ord u` the power rule holds:
expansion in `ℂ((τ))` and `D = Dτ · d/dτ` (both sides are derivations of `L` agreeing on
`ℂ(τ)`).

Finite generation is needed: on the Puiseux field `⋃ₙ ℂ(z^{1/n})` with `D = d/dz` at `z = 0`,
`f = z^a + z^{a + 1/n}` gives `D f - a f/z` of order `ord f - 1 + 1/n`, so no `σ > 0` is uniform.

The proof (`exists_power_rule_data` in `MomentFieldPowerPlace`) avoids completions. It uses
discreteness from the degree bound `[L : ℝ(i, t)] < ∞`, residue field `ℂ`, and the continuity
`ord (D g) ≥ ord (D τ)` for `ord g = 0` from a separable relation of `g` over `ℝ(i, τ)` and
approximations of `g` by polynomials in `τ` (`ordGe_deriv_of_relation`). Closure of `L` under `D`
enters only as the field `closed`. -/
theorem exists_power_rule [CharZero K] {D : K → K} (hD : IsRealDeriv D) {I : K} (hI : I ^ 2 = -1)
    (hDI : D I = 0) {L : IntermediateField ℝ K} (hIL : I ∈ L)
    (hfg : ∃ S : Set K, S.Finite ∧ L = IntermediateField.adjoin ℝ S) (hcl : ∀ f ∈ L, D f ∈ L)
    {z : K}
    (hzL : z ∈ L) (hDz : D z ≠ 0)
    (halg : ∀ f ∈ L, IsAlgebraic (IntermediateField.adjoin ℝ ({I, z} : Set K)) f)
    {ord : K → ℚ} (ho : IsOrder ord)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({I} : Set K), c ≠ 0 → ord c = 0)
    (hnt : ∃ f ∈ L, f ≠ 0 ∧ ord f ≠ 0) :
    ∃ (u : K) (θ σ : ℚ), IsPowerRule ord D L u θ σ := by
  obtain ⟨u, θ, σ, h1, h2, h3, h4⟩ :=
    exists_power_rule_data hD hI hDI hIL hfg hzL hDz halg ho hk hnt
  exact ⟨u, θ, σ, hcl, h1, h2, h3, h4⟩

namespace IsPowerRule

variable {ord : K → ℚ} {D : K → K} {L : IntermediateField ℝ K} {u I : K} {θ σ : ℚ}

/-- Rational numbers have order `0`. -/
theorem ord_ratCast (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({I} : Set K), c ≠ 0 → ord c = 0)
    [CharZero K] {q : ℚ} (hq : q ≠ 0) : (q : K) ≠ 0 ∧ ord (q : K) = 0 := by
  have e : (q : K) = algebraMap ℝ K (q : ℝ) := by rw [map_ratCast]
  have h0 : (q : K) ≠ 0 := Rat.cast_ne_zero.mpr hq
  exact ⟨h0, hk _ (by rw [e]; exact IntermediateField.algebraMap_mem _ _) h0⟩

/-- A non-unit has a derivative of exact order `ord f - θ`. -/
theorem ord_deriv [CharZero K] (hp : IsPowerRule ord D L u θ σ) (ho : IsOrder ord)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({I} : Set K), c ≠ 0 → ord c = 0) {f : K}
    (hf : f ∈ L) (hf0 : f ≠ 0) (hq : ord f ≠ 0) : D f ≠ 0 ∧ ord (D f) = ord f - θ := by
  obtain ⟨hc0, hco⟩ := ord_ratCast hk hq
  have hlead : (ord f : K) * u * f ≠ 0 := mul_ne_zero (mul_ne_zero hc0 hp.u_ne) hf0
  have hleado : ord ((ord f : K) * u * f) = ord f - θ := by
    rw [ho.mul _ _ (mul_ne_zero hc0 hp.u_ne) hf0, ho.mul _ _ hc0 hp.u_ne, hco, hp.u_ord]
    ring
  have := ho.add_exact hlead hleado (hp.rule f hf hf0) (by linarith [hp.sigma_pos])
  rwa [add_sub_cancel] at this

/-- `D` lowers lower bounds of orders by `θ`. -/
theorem ordGe_deriv [CharZero K] (hp : IsPowerRule ord D L u θ σ) (ho : IsOrder ord)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({I} : Set K), c ≠ 0 → ord c = 0) (hD0 : D 0 = 0)
    {f : K} (hf : f ∈ L) {q : ℚ} (hfq : OrdGe ord f q) : OrdGe ord (D f) (q - θ) := by
  by_cases hf0 : f = 0
  · rw [hf0, hD0]
    exact OrdGe.zero _
  rcases hfq with h | hfq
  · exact absurd h hf0
  have e : D f = (ord f : K) * u * f + (D f - (ord f : K) * u * f) := by ring
  rw [e]
  refine ho.ge_add ?_ ((hp.rule f hf hf0).mono (by linarith [hp.sigma_pos]))
  by_cases hq : ord f = 0
  · rw [hq, Rat.cast_zero, zero_mul, zero_mul]
    exact OrdGe.zero _
  · obtain ⟨hc0, hco⟩ := ord_ratCast hk hq
    exact Or.inr (by
      rw [ho.mul _ _ (mul_ne_zero hc0 hp.u_ne) hf0, ho.mul _ _ hc0 hp.u_ne, hco, hp.u_ord]
      linarith)

/-- The derivative of a unit has order `≥ σ - θ`. -/
theorem ordGe_deriv_unit (hp : IsPowerRule ord D L u θ σ) {f : K} (hf : f ∈ L) (hf0 : f ≠ 0)
    (hq : ord f = 0) : OrdGe ord (D f) (-θ + σ) := by
  have := hp.rule f hf hf0
  rw [hq, Rat.cast_zero, zero_mul, zero_mul, sub_zero] at this
  simpa using this

end IsPowerRule

end QS.MomentField
