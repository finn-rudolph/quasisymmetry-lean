module

public import QS.Lib.MomentFieldOrder
public import QS.Lib.MomentFieldDeriv
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import QS.Lib.MomentFieldCoefData
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Puiseux coefficients with a coefficient derivation

The periodic moment argument compares **leading coefficients**, algebraic functions of `r`, of
Puiseux expansions at a place over `z = ∞` (`z = m`), and uses that `d/dr` acts on them by
termwise differentiation. This file states that structure abstractly and derives its calculus.

* `IsSeriesCoef ord coef`: `coef q f ∈ κ` is the coefficient of `z^{-q}` (order `q`) of `f`:
  additive, the coefficient of a product at the sum of two lower bounds is the product of the
  coefficients, nonzero at the order of `f ≠ 0`, zero below it, `coef 0 c = c` on `ℝ`.
* `exists_puiseux_coef` (general): Newton–Puiseux at `z = ∞` (`z ≠ 0`, `ord z = -1`)
  over the algebraic closure `κ` of `ℂ(r)`, with `∂_r` acting termwise
  (`coef q (∂_r f) = δ (coef q f)`), `∂_z` raising orders by one, and the chain rule
  `D = D r · ∂_r + D z · ∂_z` on `F`. See the `MomentFieldCoef*` modules.
* `IsSeriesCoef` calculus: `coef_zero`, `coef_neg`, `coef_sub`, `ord_eq_of_coef`, ….
* `IsDotCoef`: a derivation `d` of the field that does not lower orders and acts at every lower
  bound by `δ` (for `d = D / D r` with `D z / D r` of order `≥ 0` it follows from the chain rule,
  `MomentFieldDependenceState`).
-/

@[expose] public section

namespace QS.MomentField

section Coef

variable {L κ : Type*} [Field L] [Algebra ℝ L] [Field κ] [Algebra ℝ κ]

/-- `coef q f` is the coefficient of order `q` of `f` in a Puiseux expansion at the place `ord`
(the coefficient of `z^{-q}` when `ord z = -1`). -/
structure IsSeriesCoef (ord : L → ℚ) (coef : ℚ → L → κ) : Prop where
  add : ∀ q f g, coef q (f + g) = coef q f + coef q g
  mul : ∀ a b f g, OrdGe ord f a → OrdGe ord g b → coef (a + b) (f * g) = coef a f * coef b g
  lead : ∀ f, f ≠ 0 → coef (ord f) f ≠ 0
  low : ∀ q f, f ≠ 0 → q < ord f → coef q f = 0
  const : ∀ c : ℝ, coef 0 (algebraMap ℝ L c) = algebraMap ℝ κ c

namespace IsSeriesCoef

variable {ord : L → ℚ} {coef : ℚ → L → κ} (hc : IsSeriesCoef ord coef)
include hc

theorem coef_zero (q : ℚ) : coef q 0 = 0 := by
  have := hc.add q 0 0
  rw [add_zero] at this
  linear_combination -this

theorem coef_neg (q : ℚ) (f : L) : coef q (-f) = -coef q f := by
  have := hc.add q f (-f)
  rw [add_neg_cancel, hc.coef_zero] at this
  linear_combination -this

theorem coef_sub (q : ℚ) (f g : L) : coef q (f - g) = coef q f - coef q g := by
  rw [sub_eq_add_neg, hc.add, hc.coef_neg, ← sub_eq_add_neg]

/-- A lower bound strictly above `q` kills the coefficient at `q`. -/
theorem coef_eq_zero_of_ordGe {q q' : ℚ} {f : L} (hf : OrdGe ord f q') (hlt : q < q') :
    coef q f = 0 := by
  rcases hf with hf | hf
  · rw [hf, hc.coef_zero]
  · by_cases hf0 : f = 0
    · rw [hf0, hc.coef_zero]
    · exact hc.low q f hf0 (lt_of_lt_of_le hlt hf)

/-- A nonzero coefficient at a lower bound is the leading one: `f ≠ 0` and `ord f = q`. -/
theorem ord_eq_of_coef {q : ℚ} {f : L} (hf : OrdGe ord f q) (hq : coef q f ≠ 0) :
    f ≠ 0 ∧ ord f = q := by
  have hf0 : f ≠ 0 := fun h => hq (by rw [h, hc.coef_zero])
  refine ⟨hf0, ?_⟩
  rcases hf with hf | hf
  · exact absurd hf hf0
  · by_contra hne
    exact hq (hc.low q f hf0 (lt_of_le_of_ne hf (Ne.symm hne)))

/-- The product rule at lower bounds, with the target order rewritten. -/
theorem coef_mul_of {a b c : ℚ} {f g : L} (hf : OrdGe ord f a) (hg : OrdGe ord g b)
    (h : a + b = c) : coef c (f * g) = coef a f * coef b g := by
  rw [← h]
  exact hc.mul a b f g hf hg

theorem coef_mul_const {a : ℚ} {c f : L} (hc0 : OrdGe ord c 0) (hf : OrdGe ord f a) :
    coef a (c * f) = coef 0 c * coef a f := by
  have := hc.mul 0 a c f hc0 hf
  rwa [zero_add] at this

theorem coef_algebraMap_mul (hR : ∀ c : ℝ, c ≠ 0 → ord (algebraMap ℝ L c) = 0) {a : ℚ} (c : ℝ)
    {f : L} (hf : OrdGe ord f a) : coef a (algebraMap ℝ L c * f) = algebraMap ℝ κ c * coef a f := by
  have hc0 : OrdGe ord (algebraMap ℝ L c) 0 := by
    by_cases h : c = 0
    · exact Or.inl (by rw [h, map_zero])
    · exact Or.inr (hR c h).ge
  rw [hc.coef_mul_const hc0 hf, hc.const]

theorem coef_ofNat (n : ℕ) [n.AtLeastTwo] : coef 0 (OfNat.ofNat n : L) = OfNat.ofNat n := by
  have := hc.const (OfNat.ofNat n)
  rwa [map_ofNat, map_ofNat] at this

theorem coef_one : coef 0 (1 : L) = 1 := by
  have := hc.const 1
  rwa [map_one, map_one] at this

variable (ho : IsOrder ord)
include ho

/-- The leading coefficient of a polynomial of degree `≤ 3` in `m` (`ord m = -1`,
`coef (-1) m = 1`) with coefficients of order `≥ 0`: the coefficient of `m^j` in order `-j`
when the higher coefficients vanish. -/
theorem coef_cubic {m c3 c2 c1 c0 : L} (hm : OrdGe ord m (-1)) (hm1 : coef (-1) m = 1)
    (h3 : OrdGe ord c3 0) (h2 : OrdGe ord c2 0) (h1 : OrdGe ord c1 0) (h0 : OrdGe ord c0 0) :
    (OrdGe ord (c3 * m ^ 3 + c2 * m ^ 2 + c1 * m + c0) (-3) ∧
      coef (-3) (c3 * m ^ 3 + c2 * m ^ 2 + c1 * m + c0) = coef 0 c3) ∧
    (c3 = 0 → OrdGe ord (c3 * m ^ 3 + c2 * m ^ 2 + c1 * m + c0) (-2) ∧
      coef (-2) (c3 * m ^ 3 + c2 * m ^ 2 + c1 * m + c0) = coef 0 c2) ∧
    (c3 = 0 → c2 = 0 → OrdGe ord (c3 * m ^ 3 + c2 * m ^ 2 + c1 * m + c0) (-1) ∧
      coef (-1) (c3 * m ^ 3 + c2 * m ^ 2 + c1 * m + c0) = coef 0 c1) := by
  have hm2 : OrdGe ord (m ^ 2) (-2) := (ho.ge_pow hm 2).mono (by norm_num)
  have hm3 : OrdGe ord (m ^ 3) (-3) := (ho.ge_pow hm 3).mono (by norm_num)
  have cm2 : coef (-2) (m ^ 2) = 1 := by
    rw [pow_two, hc.coef_mul_of hm hm (by norm_num), hm1, one_mul]
  have cm3 : coef (-3) (m ^ 3) = 1 := by
    rw [pow_succ, hc.coef_mul_of hm2 hm (by norm_num), cm2, hm1, one_mul]
  have t3 : OrdGe ord (c3 * m ^ 3) (-3) := (ho.ge_mul h3 hm3).mono (by norm_num)
  have t2 : OrdGe ord (c2 * m ^ 2) (-2) := (ho.ge_mul h2 hm2).mono (by norm_num)
  have t1 : OrdGe ord (c1 * m) (-1) := (ho.ge_mul h1 hm).mono (by norm_num)
  have z3 : OrdGe ord (0 * m ^ 3) 0 := by rw [zero_mul]; exact OrdGe.zero 0
  refine ⟨⟨ho.ge_add (ho.ge_add (ho.ge_add t3 (t2.mono (by norm_num))) (t1.mono (by norm_num)))
      (h0.mono (by norm_num)), ?_⟩, fun e3 => ⟨?_, ?_⟩, fun e3 e2 => ⟨?_, ?_⟩⟩
  · rw [hc.add, hc.add, hc.add, hc.coef_mul_of h3 hm3 (by norm_num), cm3,
      hc.coef_eq_zero_of_ordGe t2 (by norm_num), hc.coef_eq_zero_of_ordGe t1 (by norm_num),
      hc.coef_eq_zero_of_ordGe h0 (by norm_num)]
    ring
  · rw [e3, zero_mul, zero_add]
    exact ho.ge_add (ho.ge_add t2 (t1.mono (by norm_num))) (h0.mono (by norm_num))
  · rw [e3, zero_mul, zero_add, hc.add, hc.add, hc.coef_mul_of h2 hm2 (by norm_num), cm2,
      hc.coef_eq_zero_of_ordGe t1 (by norm_num), hc.coef_eq_zero_of_ordGe h0 (by norm_num)]
    ring
  · rw [e3, e2, zero_mul, zero_mul, zero_add, zero_add]
    exact ho.ge_add t1 (h0.mono (by norm_num))
  · rw [e3, e2, zero_mul, zero_mul, zero_add, zero_add, hc.add,
      hc.coef_mul_of h1 hm (by norm_num), hm1, hc.coef_eq_zero_of_ordGe h0 (by norm_num)]
    ring

end IsSeriesCoef

end Coef

section Open

variable {K : Type*} [Field K] [Algebra ℝ K]

/-- **Newton–Puiseux at `z = ∞` with the coefficient derivation.** Let `F` be finitely
generated over `ℝ`, containing `i` (`i² = -1`), `r` (transcendental over `ℝ`) and `z ≠ 0`, with
every element algebraic over `ℝ(i, r, z)`. Let `ord` be an order of `K`, trivial on the nonzero
elements of `ℝ(i, r)`, with `ord z = -1`. Then there are a field `κ ⊇ ℝ` with a derivation `δ`
and coefficient maps `coef : ℚ → F → κ` (`IsSeriesCoef`), normalized by `coef (-1) z = 1`, with
`δ (coef 0 r) = 1` and every coefficient algebraic over `ℝ(coef 0 i, coef 0 r)`, and maps
`∂_r, ∂_z : F → F` with

* the chain rule `D f = D r · ∂_r f + D z · ∂_z f` on `F` for every derivation `D` of `K`
  killing `ℝ` and `i`;
* termwise differentiation of coefficients: `coef q (∂_r f) = δ (coef q f)`;
* `∂_z` raises orders by at least one (`∂_z f = 0` allowed).

`z ≠ 0` is needed: `IsOrder` constrains only nonzero arguments, so `ord 0 = -1` is possible, and
for `z = 0` the normalization contradicts `coef (-1) 0 = 0`.

Here is the argument using completions, with `k = ℝ(i, r) ≅ ℂ(r)`.

1. `z` is transcendental over `k`: a nonzero element algebraic over `k` has order `0`
   (`IsOrder.ord_eq_zero_of_isAlgebraic_of_mem`). So `k(z) = ℝ(i, r, z)` is a rational function
   field in `r, z` over `ℂ`, and `F/k(z)` is finite (finitely generated and algebraic) and
   separable (characteristic zero): `F` is a function field of one variable over `k`.
2. On `F` the order is a valuation trivial on `k` and nontrivial, hence discrete with value group
   `(1/e)ℤ` for some `e ≥ 1` (it contains `ord z = -1`). The completion is `k_v((π))`, with the
   finite extension `k_v` of `k` as coefficient field over `k` (characteristic zero). Writing
   `z⁻¹ = u π^e` with a unit `u`, an `e`-th root of `u` in `k̄[[π]]` gives `t` with `t^e = z⁻¹`
   and an embedding of `F` over `k` into `k̄((t))`, in which `ord f` is the `t`-adic order
   divided by `e`.
3. `κ = k̄`; `coef q f` is the coefficient of `t^{eq} = z^{-q}` (zero unless `eq ∈ ℤ`). This
   gives `IsSeriesCoef`, `coef (-1) z = 1`, `coef 0 i = i`, `coef 0 r = r`, and the
   algebraicity. `δ` is the unique extension of `d/dr` from `k` to `k̄`, so
   `δ (coef 0 r) = 1`.
4. The coordinate derivations `∂_r, ∂_z` of `k(z)` (killing `i`) extend uniquely to the finite
   separable extension `F`. Termwise `δ` on `k̄((t))` and `d/dz = -(1/e) t^{e+1} d/dt` are
   derivations of `k̄((t))` that agree with `∂_r, ∂_z` on `i, r, z`, hence on `F` (two
   derivations of `F` into a field extension that agree on `k(z)` agree on `F`, by separability).
   This gives the coefficient formula for `∂_r` and the order bound for `∂_z` (`d/dz` raises the
   `t`-adic order by at least `e`).
5. For `D` as above, `D|_F` and `D r · ∂_r + D z · ∂_z` are derivations `F → K` that agree on
   `i, r, z` and `ℝ`, hence on `k(z)` and then on `F`: the chain rule.

The formal proof (`CoefSeries.puiseux_coef_unfolded` in `MomentFieldCoefData`) avoids
completions and series rings. It works in `Ω = AlgebraicClosure K` with an extension of `ord`.
`exists_unramified_root` (`MomentFieldCoefHensel`) gives `e` and `t` with `tᵉ z = 1` such that
all orders on `E = k̄(t, F)` lie in `(1/e) ℤ`. Its proof uses Newton's iteration for `vᵉ = u`,
where `v = t/π` and `π` is a uniformizer. The residues of `E` lie in `k̄`. `coef q f` is the
coefficient of `t^{eq}` of `f`. It is defined by approximating `f` with Laurent polynomials in
`t` over `k̄` (`MomentFieldCoefSeries`), and `κ = Shrink k̄`. The derivations `∂_r = D_r` and
`∂_z = θ / z` are built on `E` from the derivation extension lemmas. `D_r` kills `i` and `t`
and maps `r ↦ 1`, while `θ` kills `k̄` and maps `t ↦ -t/e`. The chain rule comes from
uniqueness of extension, and the order bounds from `ordGe_derivOn_core`. -/
theorem exists_puiseux_coef [CharZero K] {I r z : K} (hI : I ^ 2 = -1)
    {F : IntermediateField ℝ K} (hfg : ∃ S : Set K, S.Finite ∧ F = IntermediateField.adjoin ℝ S)
    (hIF : I ∈ F) (hrF : r ∈ F) (hzF : z ∈ F) (hr : Transcendental ℝ r)
    (halg : ∀ f ∈ F, IsAlgebraic (IntermediateField.adjoin ℝ ({I, r, z} : Set K)) f)
    {ord : K → ℚ} (ho : IsOrder ord)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({I, r} : Set K), c ≠ 0 → ord c = 0)
    (hz0 : z ≠ 0) (hz : ord z = -1) :
    ∃ (κ : Type) (_ : Field κ) (_ : Algebra ℝ κ) (δ : κ → κ) (coef : ℚ → F → κ)
      (dr dz : F → F),
      IsRealDeriv δ ∧ IsSeriesCoef (fun f : F => ord f) coef ∧
      coef (-1) ⟨z, hzF⟩ = 1 ∧ δ (coef 0 ⟨r, hrF⟩) = 1 ∧
      (∀ q f, IsAlgebraic (IntermediateField.adjoin ℝ ({coef 0 ⟨I, hIF⟩, coef 0 ⟨r, hrF⟩} : Set κ))
        (coef q f)) ∧
      (∀ D : K → K, IsRealDeriv D → D I = 0 → ∀ f : F,
        D f = D r * (dr f : K) + D z * (dz f : K)) ∧
      (∀ q f, coef q (dr f) = δ (coef q f)) ∧
      (∀ f : F, f ≠ 0 → OrdGe ord (dz f : K) (ord f + 1)) := by
  obtain ⟨κ, i₁, i₂, δ, coef, dr, dz, hδ, ⟨hadd, hmul, hlead, hlow, hconst⟩, hrest⟩ :=
    CoefSeries.puiseux_coef_unfolded hI hfg hIF hrF hzF hr halg ho hk hz0 hz
  exact ⟨κ, i₁, i₂, δ, coef, dr, dz, hδ, ⟨hadd, hmul, hlead, hlow, hconst⟩, hrest⟩

end Open

section Dot

variable {L κ : Type*} [Field L] [Algebra ℝ L] [Field κ] [Algebra ℝ κ]

/-- A derivation `d` of `L` that does not lower orders and acts on the coefficient at every lower
bound by the coefficient derivation `δ`. In particular this gives ordinary differentiation in `r`
at the leading degree. -/
structure IsDotCoef (ord : L → ℚ) (coef : ℚ → L → κ) (δ : κ → κ) (d : L → L) : Prop where
  deriv : IsRealDeriv d
  ge : ∀ f q, OrdGe ord f q → OrdGe ord (d f) q
  top : ∀ f q, OrdGe ord f q → coef q (d f) = δ (coef q f)

/-- A map that acts termwise on coefficients does not lower orders. -/
theorem ordGe_of_coef_termwise {ord : L → ℚ} {coef : ℚ → L → κ} (hc : IsSeriesCoef ord coef)
    {δ : κ → κ} (hδ0 : δ 0 = 0) {f g : L} (h : ∀ q, coef q g = δ (coef q f)) {q : ℚ}
    (hf : OrdGe ord f q) : OrdGe ord g q := by
  by_cases hg0 : g = 0
  · exact Or.inl hg0
  by_contra hlt
  have hlt' : ord g < q := by
    rcases not_or.mp hlt with ⟨_, h2⟩
    exact lt_of_not_ge h2
  have := hc.lead g hg0
  rw [h, hc.coef_eq_zero_of_ordGe hf hlt', hδ0] at this
  exact this rfl

end Dot

end QS.MomentField
