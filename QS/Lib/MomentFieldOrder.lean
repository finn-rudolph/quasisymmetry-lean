module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Orders of a rank-one valuation and derivations on an intermediate field

* `IsOrder ord`: `ord : K → ℚ` is the order function of a valuation of `K` with values in `ℚ`
  (`ord (ab) = ord a + ord b`, `ord (a + b) ≥ min`); its value at `0` (which would be `∞`) is
  never used. `OrdGe ord f q` says that `f` has order at least `q` (true for `f = 0`).
* The calculus of `OrdGe`: sums, products, powers, quotients, and the strict comparison
  `add_exact` (a sum whose terms have one strictly smallest order has that order).
* `IsDerivOn F d`: `d` is a derivation of the intermediate field `F` vanishing on `ℝ`, with its
  rules for inverses and quotients.
-/

@[expose] public section

namespace QS.MomentField

variable {K : Type*} [Field K]

/-- `ord` is the order function of a rank-one valuation of `K` with values in `ℚ`. -/
structure IsOrder (ord : K → ℚ) : Prop where
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → ord (a * b) = ord a + ord b
  add : ∀ a b, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (ord a) (ord b) ≤ ord (a + b)

/-- `f` has order at least `q`; `0` has every order. -/
def OrdGe (ord : K → ℚ) (f : K) (q : ℚ) : Prop := f = 0 ∨ q ≤ ord f

theorem OrdGe.zero {ord : K → ℚ} (q : ℚ) : OrdGe ord 0 q := Or.inl rfl

theorem OrdGe.of_eq {ord : K → ℚ} {a : K} {q : ℚ} (h : ord a = q) : OrdGe ord a q := Or.inr h.ge

theorem OrdGe.mono {ord : K → ℚ} {a : K} {q q' : ℚ} (ha : OrdGe ord a q) (h : q' ≤ q) :
    OrdGe ord a q' := by
  rcases ha with ha | ha
  · exact Or.inl ha
  · exact Or.inr (h.trans ha)

/-- An element of exact order `q` has no order above `q`. -/
theorem OrdGe.false_of_exact {ord : K → ℚ} {a : K} {q q' : ℚ} (hb : OrdGe ord a q') (ha : a ≠ 0)
    (hq : ord a = q) (hlt : q < q') : False := by
  rcases hb with hb | hb
  · exact ha hb
  · linarith

namespace IsOrder

variable {ord : K → ℚ} (ho : IsOrder ord)
include ho

theorem one : ord 1 = 0 := by
  have := ho.mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this
  linarith

theorem neg_one : ord (-1) = 0 := by
  have := ho.mul (-1) (-1) (by simp) (by simp)
  rw [neg_one_mul, neg_neg, ho.one] at this
  linarith

theorem neg {a : K} (ha : a ≠ 0) : ord (-a) = ord a := by
  rw [← neg_one_mul, ho.mul _ _ (by simp) ha, ho.neg_one, zero_add]

theorem inv {a : K} (ha : a ≠ 0) : ord a⁻¹ = -ord a := by
  have := ho.mul a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, ho.one] at this
  linarith

theorem div {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : ord (a / b) = ord a - ord b := by
  rw [div_eq_mul_inv, ho.mul _ _ ha (inv_ne_zero hb), ho.inv hb]
  ring

theorem pow {a : K} (ha : a ≠ 0) (n : ℕ) : ord (a ^ n) = n * ord a := by
  induction n with
  | zero => simp [ho.one]
  | succ k ih =>
    rw [pow_succ, ho.mul _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem ge_neg {a : K} {q : ℚ} (ha : OrdGe ord a q) : OrdGe ord (-a) q := by
  by_cases ha0 : a = 0
  · exact Or.inl (by rw [ha0, neg_zero])
  rcases ha with ha | ha
  · exact absurd ha ha0
  · exact Or.inr (by rw [ho.neg ha0]; exact ha)

theorem ge_add {a b : K} {q : ℚ} (ha : OrdGe ord a q) (hb : OrdGe ord b q) :
    OrdGe ord (a + b) q := by
  by_cases ha0 : a = 0
  · rwa [ha0, zero_add]
  by_cases hb0 : b = 0
  · rwa [hb0, add_zero]
  by_cases hab : a + b = 0
  · exact Or.inl hab
  rcases ha with ha | ha
  · exact absurd ha ha0
  rcases hb with hb | hb
  · exact absurd hb hb0
  exact Or.inr ((le_min ha hb).trans (ho.add a b ha0 hb0 hab))

theorem ge_sub {a b : K} {q : ℚ} (ha : OrdGe ord a q) (hb : OrdGe ord b q) :
    OrdGe ord (a - b) q := by
  rw [sub_eq_add_neg]
  exact ho.ge_add ha (ho.ge_neg hb)

theorem ge_mul {a b : K} {qa qb : ℚ} (ha : OrdGe ord a qa) (hb : OrdGe ord b qb) :
    OrdGe ord (a * b) (qa + qb) := by
  by_cases ha0 : a = 0
  · exact Or.inl (by rw [ha0, zero_mul])
  by_cases hb0 : b = 0
  · exact Or.inl (by rw [hb0, mul_zero])
  rcases ha with ha | ha
  · exact absurd ha ha0
  rcases hb with hb | hb
  · exact absurd hb hb0
  exact Or.inr (by rw [ho.mul a b ha0 hb0]; linarith)

theorem ge_pow {a : K} {q : ℚ} (ha : OrdGe ord a q) (n : ℕ) : OrdGe ord (a ^ n) (n * q) := by
  induction n with
  | zero => exact Or.inr (by simp [ho.one])
  | succ k ih =>
    rw [pow_succ]
    refine (ho.ge_mul ih ha).mono ?_
    push_cast
    linarith

theorem ge_div {a b : K} {q : ℚ} (ha : OrdGe ord a q) (hb : b ≠ 0) :
    OrdGe ord (a / b) (q - ord b) := by
  by_cases ha0 : a = 0
  · exact Or.inl (by rw [ha0, zero_div])
  rcases ha with ha | ha
  · exact absurd ha ha0
  exact Or.inr (by rw [ho.div ha0 hb]; linarith)

/-- A sum with one term of strictly smallest order has that order. -/
theorem add_exact {a b : K} {q q' : ℚ} (ha : a ≠ 0) (hq : ord a = q) (hb : OrdGe ord b q')
    (hlt : q < q') : a + b ≠ 0 ∧ ord (a + b) = q := by
  by_cases hb0 : b = 0
  · rw [hb0, add_zero]
    exact ⟨ha, hq⟩
  rcases hb with hb | hb
  · exact absurd hb hb0
  have hab : a + b ≠ 0 := by
    intro h0
    have e : b = -a := by linear_combination h0
    rw [e, ho.neg ha] at hb
    linarith
  refine ⟨hab, le_antisymm ?_ ?_⟩
  · have h1 := ho.add (a + b) (-b) hab (neg_ne_zero.mpr hb0) (by simpa using ha)
    rw [add_neg_cancel_right, ho.neg hb0] at h1
    by_contra hcon
    have := lt_min (hq ▸ not_le.mp hcon : ord a < ord (a + b)) (by linarith : ord a < ord b)
    linarith
  · have h2 := ho.add a b ha hb0 hab
    rw [hq] at h2
    exact (le_min le_rfl (by linarith)).trans h2

end IsOrder

variable [Algebra ℝ K]

/-- `d` is a derivation of the intermediate field `F` (values in `F`) that kills `ℝ`. -/
structure IsDerivOn (F : IntermediateField ℝ K) (d : K → K) : Prop where
  mem : ∀ a ∈ F, d a ∈ F
  add : ∀ a ∈ F, ∀ b ∈ F, d (a + b) = d a + d b
  mul : ∀ a ∈ F, ∀ b ∈ F, d (a * b) = d a * b + a * d b
  const : ∀ c : ℝ, d (algebraMap ℝ K c) = 0

namespace IsDerivOn

variable {F : IntermediateField ℝ K} {d : K → K} (hd : IsDerivOn F d)
include hd

theorem zero : d 0 = 0 := by
  have := hd.const 0
  rwa [map_zero] at this

theorem one : d 1 = 0 := by
  have := hd.const 1
  rwa [map_one] at this

theorem ofNat (n : ℕ) [n.AtLeastTwo] : d (OfNat.ofNat n : K) = 0 := by
  have := hd.const (OfNat.ofNat n)
  rwa [map_ofNat] at this

theorem neg {a : K} (ha : a ∈ F) : d (-a) = -d a := by
  have := hd.add a ha (-a) (neg_mem ha)
  rw [add_neg_cancel, hd.zero] at this
  linear_combination -this

theorem sub {a b : K} (ha : a ∈ F) (hb : b ∈ F) : d (a - b) = d a - d b := by
  rw [sub_eq_add_neg, hd.add _ ha _ (neg_mem hb), hd.neg hb, ← sub_eq_add_neg]

theorem const_mul (c : ℝ) {a : K} (ha : a ∈ F) :
    d (algebraMap ℝ K c * a) = algebraMap ℝ K c * d a := by
  rw [hd.mul _ (F.algebraMap_mem c) _ ha, hd.const, zero_mul, zero_add]

theorem sq {a : K} (ha : a ∈ F) : d (a ^ 2) = 2 * a * d a := by
  rw [pow_two, hd.mul _ ha _ ha]
  ring

theorem cube {a : K} (ha : a ∈ F) : d (a ^ 3) = 3 * a ^ 2 * d a := by
  rw [show a ^ 3 = a ^ 2 * a by ring, hd.mul _ (pow_mem ha 2) _ ha, hd.sq ha]
  ring

theorem inv {a : K} (ha : a ∈ F) (ha0 : a ≠ 0) : d a⁻¹ = -d a * a⁻¹ ^ 2 := by
  have h1 := hd.mul a ha a⁻¹ (inv_mem ha)
  rw [mul_inv_cancel₀ ha0, hd.one] at h1
  have e : d a⁻¹ = a⁻¹ * (a * d a⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
  rw [e]
  linear_combination (-a⁻¹) * h1

theorem div {a b : K} (ha : a ∈ F) (hb : b ∈ F) (hb0 : b ≠ 0) :
    d (a / b) = (d a * b - a * d b) / b ^ 2 := by
  rw [div_eq_mul_inv, hd.mul _ ha _ (inv_mem hb), hd.inv hb hb0]
  field_simp
  ring

theorem pow {a : K} (ha : a ∈ F) (n : ℕ) : d (a ^ (n + 1)) = (n + 1) * a ^ n * d a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, hd.mul _ (pow_mem ha _) _ ha, ih]
    push_cast
    ring

end IsDerivOn

end QS.MomentField

namespace QS.MomentField

variable {K : Type*} [Field K] [Algebra ℝ K]

/-- A derivation of `F` that kills a set `S` with `ℝ(S) ≤ F` kills `ℝ(S)`. -/
theorem IsDerivOn.eq_zero_of_mem_adjoin {F : IntermediateField ℝ K} {d : K → K}
    (hd : IsDerivOn F d) {S : Set K} (hSF : IntermediateField.adjoin ℝ S ≤ F)
    (hS : ∀ s ∈ S, d s = 0) {f : K} (hf : f ∈ IntermediateField.adjoin ℝ S) : d f = 0 := by
  induction hf using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x => exact hd.const x
  | add x y hx hy ihx ihy => rw [hd.add x (hSF hx) y (hSF hy), ihx, ihy, add_zero]
  | inv x hx ihx =>
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero, hd.zero]
    · rw [hd.inv (hSF hx) hx0, ihx, neg_zero, zero_mul]
  | mul x y hx hy ihx ihy => rw [hd.mul x (hSF hx) y (hSF hy), ihx, ihy, zero_mul, mul_zero,
      add_zero]

end QS.MomentField
