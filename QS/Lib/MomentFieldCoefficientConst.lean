module

public import QS.Lib.MomentFieldCoefficient
import QS.Lib.MomentFieldPlace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Constants, change of base and leading coefficients

Setting as in `MomentFieldCoefficientRational`. The constant of each coefficient equation is
only known to have derivative zero ("`A_{2ℓ}` is constant"); it need not lie in the chosen
constant field `k` (for `k = ℝ(i)` that would need `ℝ(i)` to be algebraically closed in the
coefficient field). This file removes that hypothesis:

* `IsRealDeriv.isAlgebraic_of_deriv_eq_zero`: an element algebraic over `k(r)` with derivative
  `0` is algebraic over `k` (otherwise `r` would be algebraic over the constants `k(g)`);
* `isAlgebraic_adjoin_mono`, `isAlgebraic_adjoin_of_le`: change of the base field (enlarge `k`;
  pass from `ℝ(S)` to `k(r)`), e.g. `isAlgebraic_adjoin_I` from the library's `ℝ(i, r)`;
* the three claims with constants given by `D c = 0`: (i) `sq_eq_of_deriv_eq_zero`, (ii)
  `mul_deriv_eq_zero_of_isAlgebraic` and its consequence `deriv_eq_zero_of_deriv_mul_deriv`
  (`(r B')' = 0` forces `B' = 0`);
* the leading coefficients in the equation `r G G'' = c`, given by
  `affine_of_mul_deriv_deriv_eq_zero` (`c = 0`: `G = s + t r`,
  `J = s t`) and `coeff_of_sq_eq` (`G² = -4 c r`: `r G G'' = c`, `J = 0`), combined in
  `leading_coeff_alternatives`; `sq_ne_mul_of_mem_adjoin`: the square-root shape is not in
  `k(r)`.
-/

@[expose] public section

namespace QS.MomentField

open Polynomial

variable {F : Type*} [Field F] [Algebra ℝ F] {D : F → F} {k : IntermediateField ℝ F}

/-- Algebraic over an `ℝ`-subfield `M ≤ k(r)` implies algebraic over `k(r)`. -/
theorem isAlgebraic_adjoin_of_le {M : IntermediateField ℝ F} {r : F}
    (hM : M ≤ (IntermediateField.adjoin k {r}).restrictScalars ℝ) {f : F}
    (hf : IsAlgebraic M f) : IsAlgebraic (IntermediateField.adjoin k {r}) f := by
  have : IsAlgebraic ((IntermediateField.adjoin k {r}).restrictScalars ℝ) f :=
    hf.tower_top_of_subalgebra_le hM
  exact this

/-- `k(r) ⊆ k'(r)` for `k ≤ k'`. -/
theorem adjoin_subset_adjoin {k' : IntermediateField ℝ F} (hkk : k ≤ k') {r x : F}
    (hx : x ∈ IntermediateField.adjoin k {r}) : x ∈ IntermediateField.adjoin k' {r} := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    exact IntermediateField.mem_adjoin_simple_self _ _
  | algebraMap x =>
    have := IntermediateField.algebraMap_mem (IntermediateField.adjoin k' {r})
      (⟨x, hkk x.2⟩ : k')
    simpa using this
  | add x y _ _ hx hy => exact add_mem hx hy
  | inv x _ hx => exact inv_mem hx
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- Enlarging the constants keeps algebraicity over `k(r)`. -/
theorem isAlgebraic_adjoin_mono {k' : IntermediateField ℝ F} (hkk : k ≤ k') {r f : F}
    (hf : IsAlgebraic (IntermediateField.adjoin k {r}) f) :
    IsAlgebraic (IntermediateField.adjoin k' {r}) f := by
  have hf' : IsAlgebraic ((IntermediateField.adjoin k {r}).restrictScalars ℝ) f := hf
  exact isAlgebraic_adjoin_of_le (fun x hx => adjoin_subset_adjoin hkk hx) hf'

/-- From the library's form `ℝ(i, r)` to `k(r)` with `k = ℝ(i)`. -/
theorem isAlgebraic_adjoin_I {I r f : F}
    (hf : IsAlgebraic (IntermediateField.adjoin ℝ ({I, r} : Set F)) f) :
    IsAlgebraic (IntermediateField.adjoin (IntermediateField.adjoin ℝ ({I} : Set F)) {r}) f := by
  refine isAlgebraic_adjoin_of_le ?_ hf
  rw [IntermediateField.adjoin_le_iff]
  intro x hx
  rcases hx with hx | hx
  · rw [hx]
    have := IntermediateField.algebraMap_mem
      (IntermediateField.adjoin (IntermediateField.adjoin ℝ ({I} : Set F)) {r})
      (⟨I, IntermediateField.subset_adjoin ℝ _ rfl⟩ : IntermediateField.adjoin ℝ ({I} : Set F))
    simpa using this
  · rw [Set.mem_singleton_iff.mp hx]
    exact IntermediateField.mem_adjoin_simple_self _ _

/-- `ℝ(i)` is killed by `D` if `D i = 0`. -/
theorem IsRealDeriv.forall_mem_adjoin_I (hD : IsRealDeriv D) {I : F} (hI : D I = 0) :
    ∀ c ∈ IntermediateField.adjoin ℝ ({I} : Set F), D c = 0 := fun _ hc =>
  hD.eq_zero_of_mem_adjoin (fun s hs => by rw [Set.mem_singleton_iff.mp hs]; exact hI) hc

/-- The algebraic closure of `k` in `F`, as an intermediate field over `ℝ`, is killed by `D`. -/
theorem IsRealDeriv.forall_mem_algebraicClosure [hK : CharZero F] (hD : IsRealDeriv D)
    (hk : ∀ c ∈ k, D c = 0) : ∀ c ∈ (algebraicClosure k F).restrictScalars ℝ, D c = 0 :=
  fun _ hc => hD.deriv_eq_zero_of_isAlgebraic hk (mem_algebraicClosure_iff.mp hc)

theorem le_algebraicClosure_restrictScalars : k ≤ (algebraicClosure k F).restrictScalars ℝ :=
  fun c hc => by simpa using IntermediateField.algebraMap_mem (algebraicClosure k F) (⟨c, hc⟩ : k)

/-- **Constants are algebraic over `k`.** If `g` is algebraic over `k(r)` and `D g = 0`, then `g`
is algebraic over `k`. Otherwise `r` is algebraic over `k(g)` (exchange), whose elements are
constants, so `D r = 0`. -/
theorem IsRealDeriv.isAlgebraic_of_deriv_eq_zero [hK : CharZero F] (hD : IsRealDeriv D)
    (hk : ∀ c ∈ k, D c = 0) {r : F} (hr : D r = 1) {g : F}
    (hg : IsAlgebraic (IntermediateField.adjoin k {r}) g) (hDg : D g = 0) : IsAlgebraic k g := by
  by_contra hgt
  have hrg := isAlgebraic_adjoin_swap hgt hg
  have hkg : ∀ c ∈ (IntermediateField.adjoin k {g}).restrictScalars ℝ, D c = 0 := by
    intro c hc
    rw [IntermediateField.mem_restrictScalars, IntermediateField.mem_adjoin_simple_iff] at hc
    obtain ⟨p, q, rfl⟩ := hc
    by_cases hq : aeval g q = 0
    · rw [hq, div_zero, hD.zero]
    rw [hD.div hq, hD.aeval_of_const hk, hD.aeval_of_const hk, hDg]
    simp
  have hrg' : IsAlgebraic ((IntermediateField.adjoin k {g}).restrictScalars ℝ) r := hrg
  have := hD.deriv_eq_zero_of_isAlgebraic hkg hrg'
  rw [hr] at this
  exact one_ne_zero this

/-- A constant algebraic over `k(r)` lies in the algebraic closure of `k`. -/
theorem IsRealDeriv.mem_algebraicClosure_of_deriv_eq_zero [hK : CharZero F] (hD : IsRealDeriv D)
    (hk : ∀ c ∈ k, D c = 0) {r : F} (hr : D r = 1) {g : F}
    (hg : g ∈ algebraicClosure (IntermediateField.adjoin k {r}) F) (hDg : D g = 0) :
    g ∈ (algebraicClosure k F).restrictScalars ℝ :=
  mem_algebraicClosure_iff.mpr
    (hD.isAlgebraic_of_deriv_eq_zero hk hr (mem_algebraicClosure_iff.mp hg) hDg)

/-- **(ii), constant form.** If `f` is algebraic over `k(r)` and `(r f')' = 0`, then `r f' = 0`. -/
theorem IsRealDeriv.mul_deriv_eq_zero_of_isAlgebraic [hK : CharZero F] (hD : IsRealDeriv D)
    (hk : ∀ c ∈ k, D c = 0) {r : F} (hr : D r = 1) {f : F}
    (hf : IsAlgebraic (IntermediateField.adjoin k {r}) f) (h : D (r * D f) = 0) :
    r * D f = 0 := by
  obtain ⟨hL, hrL, _⟩ := hD.algebraicClosure_data hk hr
  have hc := hD.mem_algebraicClosure_of_deriv_eq_zero hk hr
    (mul_mem hrL (hL _ (mem_algebraicClosure_iff.mpr hf))) h
  exact hD.const_eq_zero_of_isAlgebraic (hD.forall_mem_algebraicClosure hk) hr
    (isAlgebraic_adjoin_mono le_algebraicClosure_restrictScalars hf) hc rfl

/-- In both affine cases, `(r B')' = 0` with `B` algebraic forces `B' = 0` (an algebraic
function has no derivative `c/r`, `c ≠ 0`). -/
theorem IsRealDeriv.deriv_eq_zero_of_deriv_mul_deriv [hK : CharZero F] (hD : IsRealDeriv D)
    (hk : ∀ c ∈ k, D c = 0) {r : F} (hr : D r = 1) {B : F}
    (hB : IsAlgebraic (IntermediateField.adjoin k {r}) B) (h : D (r * D B) = 0) : D B = 0 := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [hD.zero] at hr
    exact zero_ne_one hr
  exact (mul_eq_zero.mp (hD.mul_deriv_eq_zero_of_isAlgebraic hk hr hB h)).resolve_left hr0

/-- **(i), constant form.** If `G` is algebraic over `k(r)` and `c = r G G''` has `c' = 0`, then
`c = 0` or `G² = -4 c r`. -/
theorem IsRealDeriv.sq_eq_of_deriv_eq_zero [hK : CharZero F] (hD : IsRealDeriv D)
    (hk : ∀ c ∈ k, D c = 0) {r : F} (hr : D r = 1) {G : F}
    (hG : IsAlgebraic (IntermediateField.adjoin k {r}) G) (h : D (r * G * D (D G)) = 0) :
    r * G * D (D G) = 0 ∨ G ^ 2 = -4 * (r * G * D (D G)) * r := by
  obtain ⟨hL, hrL, _⟩ := hD.algebraicClosure_data hk hr
  have hGL := mem_algebraicClosure_iff.mpr hG
  have hc := hD.mem_algebraicClosure_of_deriv_eq_zero hk hr
    (mul_mem (mul_mem hrL hGL) (hL _ (hL _ hGL))) h
  exact hD.sq_eq_of_mul_deriv_deriv (hD.forall_mem_algebraicClosure hk) hr
    (isAlgebraic_adjoin_mono le_algebraicClosure_restrictScalars hG) hc rfl

/-- If `G ≠ 0`, `r ≠ 0` and `r G G'' = 0`, then `G = s + t r` with constants
`t = G'`, `s = G - r G'`, and `J = r G G'' + G'(G - r G') = s t`. -/
theorem IsRealDeriv.affine_of_mul_deriv_deriv_eq_zero (hD : IsRealDeriv D) {r G : F}
    (hr : D r = 1) (hr0 : r ≠ 0) (hG0 : G ≠ 0) (h : r * G * D (D G) = 0) :
    D (D G) = 0 ∧ D (G - r * D G) = 0 ∧ G = (G - r * D G) + D G * r ∧
      r * G * D (D G) + D G * (G - r * D G) = (G - r * D G) * D G := by
  have h2 : D (D G) = 0 := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hr0 hG0)
  refine ⟨h2, ?_, by ring, by rw [h]; ring⟩
  rw [hD.sub, hD.mul, hr, h2]
  ring

/-- For `G² = -4 c r` (`G = d √r`, `d² = -4c`), `r G G'' = c` and
`J = r G G'' + G'(G - r G') = 0`. -/
theorem IsRealDeriv.coeff_of_sq_eq [hK : CharZero F] (hD : IsRealDeriv D) {r G c : F} (hr : D r = 1)
    (hc : D c = 0) (hc0 : c ≠ 0) (h : G ^ 2 = -4 * c * r) :
    r * G * D (D G) = c ∧ r * G * D (D G) + D G * (G - r * D G) = 0 := by
  have e1 : 2 * G * D G = -4 * c := by
    have := congrArg D h
    rw [hD.sq, hD.mul, hD.mul, hc, hr, hD.neg, hD.ofNat] at this
    linear_combination this
  have e2 : D G * D G + G * D (D G) = 0 := by
    have := congrArg D e1
    rw [hD.mul, hD.mul, hD.ofNat, hD.mul, hD.neg, hD.ofNat, hc] at this
    linear_combination this / 2
  -- `G'² G² = 4 c²` and `G² = -4 c r` give `-r G'² = c`
  have e3 : -(r * (D G) ^ 2) = c := by
    have h4 : (D G) ^ 2 * (-4 * c * r) = 4 * c ^ 2 := by
      rw [← h]
      linear_combination (G * D G - 2 * c) * e1 / 2
    have h5 : c * (-(r * (D G) ^ 2) - c) = 0 := by linear_combination h4 / 4
    exact sub_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left hc0)
  have e4 : r * G * D (D G) = c := by linear_combination r * e2 + e3
  refine ⟨e4, ?_⟩
  linear_combination e4 + e1 / 2 + e3

/-- The square-root shape is not rational: no `g ∈ k(r)` has `g² = c r` with `c ∈ k`, `c ≠ 0`
(otherwise `r g' = g/2`, and `1/2` would be an integer by `exists_int_of_mul_deriv_eq_mul`). -/
theorem IsRealDeriv.sq_ne_mul_of_mem_adjoin [hK : CharZero F] (hD : IsRealDeriv D)
    (hk : ∀ c ∈ k, D c = 0) {r : F} (hr : D r = 1) {g : F}
    (hg : g ∈ IntermediateField.adjoin k {r}) {c : F} (hc : c ∈ k) (hc0 : c ≠ 0) :
    g ^ 2 ≠ c * r := by
  intro h
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [hD.zero] at hr
    exact zero_ne_one hr
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hc0 hr0 (by rw [← h]; ring)
  have e1 : 2 * g * D g = c := by
    have := congrArg D h
    rw [hD.sq, hD.mul, hk c hc, hr] at this
    linear_combination this
  have e2 : r * D g = (2 : F)⁻¹ * g := by
    have h3 : g * (2 * (r * D g)) = g * g := by linear_combination r * e1 - h
    have h4 := mul_left_cancel₀ hg0 h3
    linear_combination h4 / 2
  have hhalf : (2 : F)⁻¹ ∈ k := inv_mem (by simp)
  obtain ⟨m, hm⟩ := hD.exists_int_of_mul_deriv_eq_mul hk hr hg hg0 (β := ⟨_, hhalf⟩) e2
  have hm' : (2 : F)⁻¹ = m := by simpa using congrArg Subtype.val hm
  have h1 : ((2 * m : ℤ) : F) = ((1 : ℤ) : F) := by
    push_cast
    rw [← hm']
    norm_num
  have h2 : (2 * m : ℤ) = 1 := Int.cast_injective h1
  omega

/-- **The two leading shapes.** Let `G ≠ 0` be algebraic over `k(r)` (`G = D(r)`, the
leading coefficient of `Y`) with `(r G G'')' = 0` (`A_{2ℓ}` constant), and
`J = r G G'' + G'(G - r G')` (`J_{2ℓ}`). Either `G'' = 0`, so `G = s + t r` with constants
`s = G - r G'`, `t = G'`, and `J = s t`; or `c = r G G'' ≠ 0`, `G² = -4 c r` and `J = 0`. -/
theorem IsRealDeriv.leading_coeff_alternatives [hK : CharZero F] (hD : IsRealDeriv D)
    (hk : ∀ c ∈ k, D c = 0) {r : F} (hr : D r = 1) {G : F}
    (hG : IsAlgebraic (IntermediateField.adjoin k {r}) G) (hG0 : G ≠ 0)
    (h : D (r * G * D (D G)) = 0) :
    (D (D G) = 0 ∧ D (G - r * D G) = 0 ∧ G = (G - r * D G) + D G * r ∧
        r * G * D (D G) + D G * (G - r * D G) = (G - r * D G) * D G) ∨
      (r * G * D (D G) ≠ 0 ∧ G ^ 2 = -4 * (r * G * D (D G)) * r ∧
        r * G * D (D G) + D G * (G - r * D G) = 0) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [hD.zero] at hr
    exact zero_ne_one hr
  rcases hD.sq_eq_of_deriv_eq_zero hk hr hG h with h0 | hsq
  · exact Or.inl (hD.affine_of_mul_deriv_deriv_eq_zero hr hr0 hG0 h0)
  · by_cases h0 : r * G * D (D G) = 0
    · exact Or.inl (hD.affine_of_mul_deriv_deriv_eq_zero hr hr0 hG0 h0)
    · exact Or.inr ⟨h0, hsq, (hD.coeff_of_sq_eq hr h h0 hsq).2⟩
