module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Formal Lie series of matrix fields.

A sequence of matrix fields `Xₖ` on an open set `U ⊆ ℝ³` is a *Lie series* along a vector field
`B` if `X₀ = I` and `(k+1) Xₖ₊₁ = L Xₖ + Xₖ X₁` on `U`, with `L f = Df · B`. Formally
`P(t) = Σ tᵏ Xₖ` solves `∂ₜP = L P + P X₁`, as `DΦₜ` does for the flow `Φ` of `B` when
`X₁ = DB`.

* `formal_det`: if `tr X₁ = 0` then `det P(t) = 1` to all orders, in the solved form
  `tr Xₙ = −Σ σ₂(Xᵢ, Xₙ₋ᵢ) − Σ mixed(Xᵢ, Xⱼ, Xₙ₋ᵢ₋ⱼ)` (`n ≥ 1`). Proof: `d(t) = det P(t)`
  satisfies `∂ₜd = L d + tr(X₁) d`, coefficientwise `(n+1) dₙ₊₁ = L dₙ`, and `d₀ = 1`.
* `formal_skew`: if `Ω = X₁ − X₁ᵀ` satisfies `L Ω + Ω X₁ + X₁ᵀ Ω = 0` then `PᵀP' − P'ᵀP = Ω`
  to all orders, in the solved form `n (Xₙ − Xₙᵀ) = −Σ (n−i)(XᵢᵀXₙ₋ᵢ − Xₙ₋ᵢᵀXᵢ)` (`n ≥ 2`).
  Proof: `V = PᵀP' − P'ᵀP` satisfies `∂ₜV = L V + V X₁ + X₁ᵀ V` (from `∂ₜ²P = L P' + P' X₁`).

Both are proved here, by induction on the coefficients of `d` and `V`. -/

public section

namespace QS.MagneticTime

open Finset
open scoped ContDiff

/-- The polarized second invariant `σ₂(X, Y) = (tr X · tr Y − tr(XY)) / 2`. -/
@[expose] noncomputable def sigma2 (X Y : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ((∑ a, ∑ b, X a a * Y b b) - ∑ a, ∑ c, X a c * Y c a) / 2

/-- The mixed determinant with row 0 from `X`, row 1 from `Y`, row 2 from `Z`. Summed over all
ordered triples of indices adding to `n` it is the `tⁿ` coefficient of `det (Σ tᵏ Xₖ)`. -/
@[expose] def mixedDet (X Y Z : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) * (X 0 (σ 0) * Y 1 (σ 1) * Z 2 (σ 2))

/-- `Xₖ` is the formal Lie series of `X₁` along `B` on the open set `U`:
`X₀ = I`, `(k+1) Xₖ₊₁ = L Xₖ + Xₖ X₁` with `L f (y) = Df(y) (B y)`. -/
structure IsLieSeries (U : Set E3) (B : E3 → E3) (X : ℕ → E3 → Fin 3 → Fin 3 → ℝ) : Prop where
  isOpen : IsOpen U
  smooth : ∀ k a b, ContDiffOn ℝ ∞ (fun y => X k y a b) U
  zero : ∀ y ∈ U, ∀ a b, X 0 y a b = if a = b then 1 else 0
  succ : ∀ k, ∀ y ∈ U, ∀ a b, ((k + 1 : ℕ) : ℝ) * X (k + 1) y a b =
    fderiv ℝ (fun z => X k z a b) y (B y) + ∑ c, X k y a c * X 1 y c b

/-! ### The vorticity invariant -/

/-- `(XᵀY)_{ab} = Σ_c X_{ca} Y_{cb}`. -/
private def gram (X Y : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : ℝ := ∑ c, X c a * Y c b

/-- The `tᵐ` coefficient of `PᵀP' − P'ᵀP` for `P = Σ tᵏ xₖ`, written as
`Σ_{i+k=m+1} (k − i) xᵢᵀ xₖ`. -/
private def skewCoeff (x : ℕ → Fin 3 → Fin 3 → ℝ) (m : ℕ) (a b : Fin 3) : ℝ :=
  ∑ p ∈ antidiagonal (m + 1), ((p.2 : ℝ) - p.1) * gram (x p.1) (x p.2) a b

/-- Reindexing: `(m+1) Vₘ₊₁ = Σ_{i+k=m+1} (k−i) ((i+1) xᵢ₊₁ᵀxₖ + (k+1) xᵢᵀxₖ₊₁)`, from
`(m+1)(v−u) = u(v−u+1) + v(v−u−1)` on `u + v = m + 2`. -/
private theorem skewCoeff_reindex (x : ℕ → Fin 3 → Fin 3 → ℝ) (m : ℕ) (a b : Fin 3) :
    ((m + 1 : ℕ) : ℝ) * skewCoeff x (m + 1) a b =
      ∑ p ∈ antidiagonal (m + 1), ((p.2 : ℝ) - p.1) *
        (((p.1 + 1 : ℕ) : ℝ) * gram (x (p.1 + 1)) (x p.2) a b +
          ((p.2 + 1 : ℕ) : ℝ) * gram (x p.1) (x (p.2 + 1)) a b) := by
  have h0 : ((m + 1 : ℕ) : ℝ) * skewCoeff x (m + 1) a b =
      ∑ p ∈ antidiagonal (m + 1 + 1),
        ((p.1 : ℝ) * ((p.2 : ℝ) - p.1 + 1) * gram (x p.1) (x p.2) a b +
          (p.2 : ℝ) * ((p.2 : ℝ) - p.1 - 1) * gram (x p.1) (x p.2) a b) := by
    rw [skewCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h := mem_antidiagonal.mp hp
    have hs : ((p.1 + p.2 : ℕ) : ℝ) = ((m + 1 + 1 : ℕ) : ℝ) := by rw [h]
    push_cast at hs ⊢
    linear_combination ((p.1 : ℝ) - p.2) * gram (x p.1) (x p.2) a b * hs
  have hA : ∑ p ∈ antidiagonal (m + 1 + 1),
      (p.1 : ℝ) * ((p.2 : ℝ) - p.1 + 1) * gram (x p.1) (x p.2) a b =
      ∑ p ∈ antidiagonal (m + 1),
        ((p.2 : ℝ) - p.1) * (((p.1 + 1 : ℕ) : ℝ) * gram (x (p.1 + 1)) (x p.2) a b) := by
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast
    ring
  have hB : ∑ p ∈ antidiagonal (m + 1 + 1),
      (p.2 : ℝ) * ((p.2 : ℝ) - p.1 - 1) * gram (x p.1) (x p.2) a b =
      ∑ p ∈ antidiagonal (m + 1),
        ((p.2 : ℝ) - p.1) * (((p.2 + 1 : ℕ) : ℝ) * gram (x p.1) (x (p.2 + 1)) a b) := by
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast
    ring
  rw [h0, Finset.sum_add_distrib, hA, hB, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- The coefficient form of `∂ₜV = L V + V X₁ + X₁ᵀ V`, with `dₖ` standing for `L xₖ`. -/
private theorem skewCoeff_succ (x d : ℕ → Fin 3 → Fin 3 → ℝ)
    (hd : ∀ k a b, d k a b = ((k + 1 : ℕ) : ℝ) * x (k + 1) a b - ∑ e, x k a e * x 1 e b)
    (m : ℕ) (a b : Fin 3) :
    ((m + 1 : ℕ) : ℝ) * skewCoeff x (m + 1) a b =
      (∑ p ∈ antidiagonal (m + 1), ((p.2 : ℝ) - p.1) *
          ∑ c, (d p.1 c a * x p.2 c b + x p.1 c a * d p.2 c b)) +
        ∑ c, (skewCoeff x m a c * x 1 c b + x 1 c a * skewCoeff x m c b) := by
  rw [skewCoeff_reindex]
  simp only [skewCoeff, gram, hd, Fin.sum_univ_three, Finset.mul_sum, Finset.sum_mul]
  rw [← sub_eq_zero]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun p _ => by ring

private theorem hasFDerivAt_entry {U : Set E3} {B : E3 → E3} {X : ℕ → E3 → Fin 3 → Fin 3 → ℝ}
    (hX : IsLieSeries U B X) {y : E3} (hy : y ∈ U) (k : ℕ) (a b : Fin 3) :
    HasFDerivAt (fun z => X k z a b) (fderiv ℝ (fun z => X k z a b) y) y :=
  (((hX.smooth k a b).contDiffAt (hX.isOpen.mem_nhds hy)).differentiableAt
    (by simp)).hasFDerivAt

/-- `L Vₘ` by the product rule. -/
private theorem lie_skewCoeff {U : Set E3} {B : E3 → E3} {X : ℕ → E3 → Fin 3 → Fin 3 → ℝ}
    (hX : IsLieSeries U B X) (m : ℕ) {y : E3} (hy : y ∈ U) (a b : Fin 3) :
    fderiv ℝ (fun z => skewCoeff (fun k => X k z) m a b) y (B y) =
      ∑ p ∈ antidiagonal (m + 1), ((p.2 : ℝ) - p.1) *
        ∑ c, (fderiv ℝ (fun z => X p.1 z c a) y (B y) * X p.2 y c b +
          X p.1 y c a * fderiv ℝ (fun z => X p.2 z c b) y (B y)) := by
  have hd := hasFDerivAt_entry hX hy
  have h : HasFDerivAt (fun z => skewCoeff (fun k => X k z) m a b)
      (∑ p ∈ antidiagonal (m + 1), ((p.2 : ℝ) - p.1) • ∑ c,
        (X p.1 y c a • fderiv ℝ (fun z => X p.2 z c b) y +
          X p.2 y c b • fderiv ℝ (fun z => X p.1 z c a) y)) y :=
    HasFDerivAt.fun_sum fun p _ =>
      (HasFDerivAt.fun_sum fun c _ => (hd p.1 c a).fun_mul (hd p.2 c b)).const_mul _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun c _ => by ring

private theorem gram_one_left (X : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    gram (fun a b => if a = b then 1 else 0) X a b = X a b := by
  simp [gram]

private theorem gram_one_right (X : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    gram X (fun a b => if a = b then 1 else 0) a b = X b a := by
  simp [gram]

private theorem sum_range_split (f : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1), f k = f 0 + ∑ i ∈ Ioo 0 n, f i + f n := by
  rw [Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n), Finset.Ico_add_one_left_eq_Ioo]

/-- `Vₙ₋₁ = 0` in the solved form for `Xₙ − Xₙᵀ`. -/
private theorem skew_extract (x : ℕ → Fin 3 → Fin 3 → ℝ)
    (hx0 : x 0 = fun a b => if a = b then 1 else 0) {n : ℕ} (hn : 1 ≤ n) (a b : Fin 3)
    (h : ∑ p ∈ antidiagonal n, ((p.2 : ℝ) - p.1) * gram (x p.1) (x p.2) a b = 0) :
    (n : ℝ) * (x n a b - x n b a) =
      -∑ i ∈ Ioo 0 n, ((n - i : ℕ) : ℝ) *
        ∑ c, (x i c a * x (n - i) c b - x (n - i) c a * x i c b) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_split (fun k => (((n - k : ℕ) : ℝ) - k) * gram (x k) (x (n - k)) a b) hn] at h
  simp only [Nat.sub_zero, Nat.sub_self, hx0, gram_one_left, gram_one_right, Nat.cast_zero,
    sub_zero, zero_sub] at h
  have hrefl : ∑ i ∈ Ioo 0 n, ((n - i : ℕ) : ℝ) * gram (x (n - i)) (x i) a b =
      ∑ i ∈ Ioo 0 n, (i : ℝ) * gram (x i) (x (n - i)) a b := by
    refine Finset.sum_nbij' (fun i => n - i) (fun i => n - i) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_Ioo] at hi ⊢
      omega
    · intro i hi
      simp only [mem_Ioo] at hi ⊢
      omega
    · intro i hi
      simp only [mem_Ioo] at hi
      omega
    · intro i hi
      simp only [mem_Ioo] at hi
      omega
    · intro i hi
      simp only [mem_Ioo] at hi
      have : n - (n - i) = i := by omega
      simp only [this]
  have e1 : ∑ i ∈ Ioo 0 n, ((n - i : ℕ) : ℝ) *
      ∑ c, (x i c a * x (n - i) c b - x (n - i) c a * x i c b) =
      ∑ i ∈ Ioo 0 n, ((n - i : ℕ) : ℝ) * gram (x i) (x (n - i)) a b -
        ∑ i ∈ Ioo 0 n, ((n - i : ℕ) : ℝ) * gram (x (n - i)) (x i) a b := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [gram, Finset.sum_sub_distrib]
    ring
  have e2 : ∑ i ∈ Ioo 0 n, (((n - i : ℕ) : ℝ) - i) * gram (x i) (x (n - i)) a b =
      ∑ i ∈ Ioo 0 n, ((n - i : ℕ) : ℝ) * gram (x i) (x (n - i)) a b -
        ∑ i ∈ Ioo 0 n, (i : ℝ) * gram (x i) (x (n - i)) a b := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, hrefl]
  rw [e2] at h
  linarith

/-- **Formal vorticity invariant**: transport of `Ω = X₁ − X₁ᵀ` gives
`PᵀP' − P'ᵀP = Ω` to all orders. -/
theorem formal_skew {U : Set E3} {B : E3 → E3} {X : ℕ → E3 → Fin 3 → Fin 3 → ℝ}
    (hX : IsLieSeries U B X)
    (hΩ : ∀ y ∈ U, ∀ a b, fderiv ℝ (fun z => X 1 z a b - X 1 z b a) y (B y) +
      ∑ c, ((X 1 y a c - X 1 y c a) * X 1 y c b + X 1 y c a * (X 1 y c b - X 1 y b c)) = 0)
    {n : ℕ} (hn : 2 ≤ n) {y : E3} (hy : y ∈ U) (a b : Fin 3) :
    (n : ℝ) * (X n y a b - X n y b a) =
      -∑ i ∈ Ioo 0 n, ((n - i : ℕ) : ℝ) *
        ∑ c, (X i y c a * X (n - i) y c b - X (n - i) y c a * X i y c b) := by
  have hU := hX.isOpen
  have hx0 : ∀ z ∈ U, X 0 z = fun a b => if a = b then 1 else 0 := fun z hz =>
    funext fun a => funext fun b => hX.zero z hz a b
  have hV0 : ∀ z ∈ U, ∀ a b, skewCoeff (fun k => X k z) 0 a b = X 1 z a b - X 1 z b a := by
    intro z hz a b
    rw [skewCoeff, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
    simp only [hx0 z hz, gram_one_left, gram_one_right]
    push_cast
    ring
  have hstep : ∀ m, ∀ y ∈ U, ∀ a b, ((m + 1 : ℕ) : ℝ) * skewCoeff (fun k => X k y) (m + 1) a b =
      fderiv ℝ (fun z => skewCoeff (fun k => X k z) m a b) y (B y) +
        ∑ c, (skewCoeff (fun k => X k y) m a c * X 1 y c b +
          X 1 y c a * skewCoeff (fun k => X k y) m c b) := by
    intro m y hy a b
    rw [lie_skewCoeff hX m hy a b]
    refine skewCoeff_succ (fun k => X k y) (fun k a b => fderiv ℝ (fun z => X k z a b) y (B y))
      ?_ m a b
    intro k a b
    have := hX.succ k y hy a b
    linarith
  have hzero : ∀ m, ∀ y ∈ U, ∀ a b, skewCoeff (fun k => X k y) (m + 1) a b = 0 := by
    intro m
    induction m with
    | zero =>
      intro y hy a b
      have h := hstep 0 y hy a b
      have hL : fderiv ℝ (fun z => skewCoeff (fun k => X k z) 0 a b) y =
          fderiv ℝ (fun z => X 1 z a b - X 1 z b a) y :=
        Filter.EventuallyEq.fderiv_eq
          (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => hV0 z hz a b)
      rw [hL] at h
      simp only [hV0 y hy, zero_add, Nat.cast_one, one_mul] at h ⊢
      have := hΩ y hy a b
      linarith
    | succ m ih =>
      intro y hy a b
      have h := hstep (m + 1) y hy a b
      have hL : fderiv ℝ (fun z => skewCoeff (fun k => X k z) (m + 1) a b) y = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq
          (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => ih z hz a b)]
        exact fderiv_const_apply 0
      simp only [hL, ih y hy, zero_mul, mul_zero, add_zero,
        Finset.sum_const_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (by positivity)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  exact skew_extract (fun k => X k y) (hx0 y hy) (by omega) a b (hzero m y hy a b)

/-! ### The determinant -/

private theorem mixedDet_eq (X Y Z : Fin 3 → Fin 3 → ℝ) :
    mixedDet X Y Z = X 0 0 * Y 1 1 * Z 2 2 - X 0 0 * Y 1 2 * Z 2 1 - X 0 1 * Y 1 0 * Z 2 2 +
      X 0 1 * Y 1 2 * Z 2 0 + X 0 2 * Y 1 0 * Z 2 1 - X 0 2 * Y 1 1 * Z 2 0 := by
  have h1 : mixedDet X Y Z = (Matrix.transpose (Matrix.of ![X 0, Y 1, Z 2])).det := by
    rw [Matrix.det_apply', mixedDet]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Fin.prod_univ_three]
  rw [h1, Matrix.det_transpose, Matrix.det_fin_three]
  simp

/-- The `tᵐ` coefficient of `det (Σ tᵏ xₖ)`. -/
private def detCoeff (x : ℕ → Fin 3 → Fin 3 → ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.2, mixedDet (x p.1) (x q.1) (x q.2)

private theorem sum_antidiagonal_weight (G : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ q ∈ antidiagonal (n + 1), ((q.1 : ℝ) + q.2) * G q.1 q.2 =
      ∑ q ∈ antidiagonal n,
        (((q.1 + 1 : ℕ) : ℝ) * G (q.1 + 1) q.2 + ((q.2 + 1 : ℕ) : ℝ) * G q.1 (q.2 + 1)) := by
  have hA : ∑ q ∈ antidiagonal (n + 1), (q.1 : ℝ) * G q.1 q.2 =
      ∑ q ∈ antidiagonal n, ((q.1 + 1 : ℕ) : ℝ) * G (q.1 + 1) q.2 := by
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp
  have hB : ∑ q ∈ antidiagonal (n + 1), (q.2 : ℝ) * G q.1 q.2 =
      ∑ q ∈ antidiagonal n, ((q.2 + 1 : ℕ) : ℝ) * G q.1 (q.2 + 1) := by
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp
  simp only [add_mul]
  rw [Finset.sum_add_distrib, hA, hB, ← Finset.sum_add_distrib]

/-- Reindexing of `(m+1) dₘ₊₁` over the triples `i + j + k = m + 1`. -/
private theorem detCoeff_reindex (F : ℕ → ℕ → ℕ → ℝ) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * ∑ p ∈ antidiagonal (m + 1), ∑ q ∈ antidiagonal p.2, F p.1 q.1 q.2 =
      ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.2,
        (((p.1 + 1 : ℕ) : ℝ) * F (p.1 + 1) q.1 q.2 + ((q.1 + 1 : ℕ) : ℝ) * F p.1 (q.1 + 1) q.2 +
          ((q.2 + 1 : ℕ) : ℝ) * F p.1 q.1 (q.2 + 1)) := by
  have h0 : ((m + 1 : ℕ) : ℝ) * ∑ p ∈ antidiagonal (m + 1), ∑ q ∈ antidiagonal p.2,
      F p.1 q.1 q.2 =
      ∑ p ∈ antidiagonal (m + 1), ((p.1 : ℝ) * ∑ q ∈ antidiagonal p.2, F p.1 q.1 q.2 +
        ∑ q ∈ antidiagonal p.2, ((q.1 : ℝ) + q.2) * F p.1 q.1 q.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have h1 := mem_antidiagonal.mp hp
    have h2 := mem_antidiagonal.mp hq
    have hs' : p.1 + q.1 + q.2 = m + 1 := by omega
    have hs : (p.1 : ℝ) + q.1 + q.2 = (m : ℝ) + 1 := by exact_mod_cast hs'
    push_cast
    linear_combination (-F p.1 q.1 q.2) * hs
  have hA : ∑ p ∈ antidiagonal (m + 1), (p.1 : ℝ) * ∑ q ∈ antidiagonal p.2, F p.1 q.1 q.2 =
      ∑ p ∈ antidiagonal m, ((p.1 + 1 : ℕ) : ℝ) * ∑ q ∈ antidiagonal p.2, F (p.1 + 1) q.1 q.2 := by
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp
  have hB : ∑ p ∈ antidiagonal (m + 1), ∑ q ∈ antidiagonal p.2, ((q.1 : ℝ) + q.2) * F p.1 q.1 q.2 =
      ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.2,
        (((q.1 + 1 : ℕ) : ℝ) * F p.1 (q.1 + 1) q.2 + ((q.2 + 1 : ℕ) : ℝ) * F p.1 q.1 (q.2 + 1)) := by
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Nat.cast_zero, add_zero,
      zero_mul, zero_add]
    exact Finset.sum_congr rfl fun p _ => sum_antidiagonal_weight (fun i j => F p.1 i j) p.2
  rw [h0, Finset.sum_add_distrib, hA, hB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- The coefficient form of `∂ₜd = L d + tr(X₁) d` with `tr X₁ = 0`; `dₖ` stands for `L xₖ`. -/
private theorem detCoeff_succ (x d : ℕ → Fin 3 → Fin 3 → ℝ)
    (hd : ∀ k a b, d k a b = ((k + 1 : ℕ) : ℝ) * x (k + 1) a b - ∑ e, x k a e * x 1 e b)
    (htr : x 1 0 0 + x 1 1 1 + x 1 2 2 = 0) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * detCoeff x (m + 1) =
      ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.2,
        (mixedDet (d p.1) (x q.1) (x q.2) + mixedDet (x p.1) (d q.1) (x q.2) +
          mixedDet (x p.1) (x q.1) (d q.2)) := by
  have hterm : ∀ i j k, mixedDet (d i) (x j) (x k) + mixedDet (x i) (d j) (x k) +
      mixedDet (x i) (x j) (d k) =
      ((i + 1 : ℕ) : ℝ) * mixedDet (x (i + 1)) (x j) (x k) +
        ((j + 1 : ℕ) : ℝ) * mixedDet (x i) (x (j + 1)) (x k) +
        ((k + 1 : ℕ) : ℝ) * mixedDet (x i) (x j) (x (k + 1)) -
        (x 1 0 0 + x 1 1 1 + x 1 2 2) * mixedDet (x i) (x j) (x k) := by
    intro i j k
    simp only [mixedDet_eq, hd, Fin.sum_univ_three]
    ring
  simp only [htr, zero_mul, sub_zero] at hterm
  rw [detCoeff, detCoeff_reindex (fun i j k => mixedDet (x i) (x j) (x k)) m]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => (hterm p.1 q.1 q.2).symm

/-- `L dₘ` by the product rule. -/
private theorem lie_detCoeff {U : Set E3} {B : E3 → E3} {X : ℕ → E3 → Fin 3 → Fin 3 → ℝ}
    (hX : IsLieSeries U B X) (m : ℕ) {y : E3} (hy : y ∈ U) :
    fderiv ℝ (fun z => detCoeff (fun k => X k z) m) y (B y) =
      ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.2,
        (mixedDet (fun a b => fderiv ℝ (fun z => X p.1 z a b) y (B y)) (X q.1 y) (X q.2 y) +
          mixedDet (X p.1 y) (fun a b => fderiv ℝ (fun z => X q.1 z a b) y (B y)) (X q.2 y) +
          mixedDet (X p.1 y) (X q.1 y) (fun a b => fderiv ℝ (fun z => X q.2 z a b) y (B y))) := by
  have hd := hasFDerivAt_entry hX hy
  have h : HasFDerivAt (fun z => detCoeff (fun k => X k z) m)
      (∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.2, ∑ σ : Equiv.Perm (Fin 3),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) •
          ((X p.1 y 0 (σ 0) * X q.1 y 1 (σ 1)) • fderiv ℝ (fun z => X q.2 z 2 (σ 2)) y +
            X q.2 y 2 (σ 2) • (X p.1 y 0 (σ 0) • fderiv ℝ (fun z => X q.1 z 1 (σ 1)) y +
              X q.1 y 1 (σ 1) • fderiv ℝ (fun z => X p.1 z 0 (σ 0)) y))) y :=
    HasFDerivAt.fun_sum fun p _ => HasFDerivAt.fun_sum fun q _ => HasFDerivAt.fun_sum fun σ _ =>
      (((hd p.1 0 (σ 0)).fun_mul (hd q.1 1 (σ 1))).fun_mul (hd q.2 2 (σ 2))).const_mul _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [mixedDet, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring

private theorem sum_Ioo_reflect (F : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Ioo 0 n, F (n - i) i = ∑ i ∈ Ioo 0 n, F i (n - i) := by
  refine Finset.sum_nbij' (fun i => n - i) (fun i => n - i) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_Ioo] at hi ⊢
    omega
  · intro i hi
    simp only [mem_Ioo] at hi ⊢
    omega
  · intro i hi
    simp only [mem_Ioo] at hi
    omega
  · intro i hi
    simp only [mem_Ioo] at hi
    omega
  · intro i hi
    simp only [mem_Ioo] at hi
    have : n - (n - i) = i := by omega
    simp only [this]

/-- `dₙ = 0` in the solved form for `tr Xₙ`. -/
private theorem det_extract (x : ℕ → Fin 3 → Fin 3 → ℝ)
    (hx0 : x 0 = fun a b => if a = b then 1 else 0) {n : ℕ} (hn : 1 ≤ n) (h : detCoeff x n = 0) :
    ∑ a, x n a a =
      -(∑ i ∈ Ioo 0 n, sigma2 (x i) (x (n - i))) -
        ∑ i ∈ Ioo 0 n, ∑ j ∈ Ioo 0 (n - i), mixedDet (x i) (x j) (x (n - i - j)) := by
  set I : Fin 3 → Fin 3 → ℝ := fun a b => if a = b then 1 else 0 with hI
  have hII : ∀ X, mixedDet I I X = X 2 2 := fun X => by simp [mixedDet_eq, hI]
  have hIX : ∀ X, mixedDet I X I = X 1 1 := fun X => by simp [mixedDet_eq, hI]
  have hXI : ∀ X, mixedDet X I I = X 0 0 := fun X => by simp [mixedDet_eq, hI]
  have hpol : ∀ X Y, mixedDet I X Y + mixedDet X I Y + mixedDet X Y I +
      (mixedDet I Y X + mixedDet Y I X + mixedDet Y X I) = 2 * sigma2 X Y := fun X Y => by
    simp [mixedDet_eq, sigma2, hI, Fin.sum_univ_three] <;> ring
  rw [detCoeff, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [sum_range_split _ hn] at h
  have hmid : ∑ i ∈ Ioo 0 n, ∑ j ∈ range (n - i + 1), mixedDet (x i) (x j) (x (n - i - j)) =
      ∑ i ∈ Ioo 0 n, (mixedDet (x i) I (x (n - i)) + mixedDet (x i) (x (n - i)) I) +
        ∑ i ∈ Ioo 0 n, ∑ j ∈ Ioo 0 (n - i), mixedDet (x i) (x j) (x (n - i - j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [mem_Ioo] at hi
    rw [sum_range_split _ (by omega : 1 ≤ n - i)]
    simp only [Nat.sub_zero, Nat.sub_self, hx0]
    ring
  rw [hmid] at h
  simp only [Nat.sub_zero, Nat.sub_self, Finset.sum_range_one, hx0] at h
  rw [sum_range_split _ hn] at h
  simp only [Nat.sub_zero, Nat.sub_self, hx0, hII, hIX, hXI] at h
  have hsym : ∑ i ∈ Ioo 0 n, mixedDet I (x i) (x (n - i)) +
      ∑ i ∈ Ioo 0 n, (mixedDet (x i) I (x (n - i)) + mixedDet (x i) (x (n - i)) I) =
      ∑ i ∈ Ioo 0 n, sigma2 (x i) (x (n - i)) := by
    have hr := sum_Ioo_reflect
      (fun i j => mixedDet I (x i) (x j) + mixedDet (x i) I (x j) + mixedDet (x i) (x j) I) n
    have h2 : ∑ i ∈ Ioo 0 n, 2 * sigma2 (x i) (x (n - i)) =
        ∑ i ∈ Ioo 0 n, (mixedDet I (x i) (x (n - i)) + mixedDet (x i) I (x (n - i)) +
          mixedDet (x i) (x (n - i)) I) +
        ∑ i ∈ Ioo 0 n, (mixedDet I (x (n - i)) (x i) + mixedDet (x (n - i)) I (x i) +
          mixedDet (x (n - i)) (x i) I) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (hpol _ _).symm
    rw [hr, ← Finset.mul_sum] at h2
    rw [← Finset.sum_add_distrib]
    have h3 : ∑ i ∈ Ioo 0 n, (mixedDet I (x i) (x (n - i)) +
        (mixedDet (x i) I (x (n - i)) + mixedDet (x i) (x (n - i)) I)) =
        ∑ i ∈ Ioo 0 n, (mixedDet I (x i) (x (n - i)) + mixedDet (x i) I (x (n - i)) +
          mixedDet (x i) (x (n - i)) I) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [h3]
    linarith
  rw [Fin.sum_univ_three]
  linarith

/-- **Formal Liouville theorem**: `tr X₁ = 0` gives `det (Σ tᵏ Xₖ) = 1` to all orders. -/
theorem formal_det {U : Set E3} {B : E3 → E3} {X : ℕ → E3 → Fin 3 → Fin 3 → ℝ}
    (hX : IsLieSeries U B X) (htr : ∀ y ∈ U, ∑ a, X 1 y a a = 0) {n : ℕ} (hn : 1 ≤ n)
    {y : E3} (hy : y ∈ U) :
    ∑ a, X n y a a =
      -(∑ i ∈ Ioo 0 n, sigma2 (X i y) (X (n - i) y)) -
        ∑ i ∈ Ioo 0 n, ∑ j ∈ Ioo 0 (n - i), mixedDet (X i y) (X j y) (X (n - i - j) y) := by
  have hU := hX.isOpen
  have hx0 : ∀ z ∈ U, X 0 z = fun a b => if a = b then 1 else 0 := fun z hz =>
    funext fun a => funext fun b => hX.zero z hz a b
  have hD0 : ∀ z ∈ U, detCoeff (fun k => X k z) 0 = 1 := by
    intro z hz
    simp [detCoeff, hx0 z hz, mixedDet_eq]
  have hstep : ∀ m, ∀ y ∈ U, ((m + 1 : ℕ) : ℝ) * detCoeff (fun k => X k y) (m + 1) =
      fderiv ℝ (fun z => detCoeff (fun k => X k z) m) y (B y) := by
    intro m y hy
    rw [lie_detCoeff hX m hy]
    refine detCoeff_succ (fun k => X k y) (fun k a b => fderiv ℝ (fun z => X k z a b) y (B y))
      ?_ ?_ m
    · intro k a b
      have := hX.succ k y hy a b
      linarith
    · have := htr y hy
      simpa [Fin.sum_univ_three] using this
  have hzero : ∀ m, ∀ y ∈ U, detCoeff (fun k => X k y) (m + 1) = 0 := by
    intro m
    induction m with
    | zero =>
      intro y hy
      have h := hstep 0 y hy
      have hL : fderiv ℝ (fun z => detCoeff (fun k => X k z) 0) y = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq
          (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => hD0 z hz)]
        exact fderiv_const_apply 1
      rw [hL] at h
      simpa using h
    | succ m ih =>
      intro y hy
      have h := hstep (m + 1) y hy
      have hL : fderiv ℝ (fun z => detCoeff (fun k => X k z) (m + 1)) y = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq
          (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => ih z hz)]
        exact fderiv_const_apply 0
      rw [hL, ContinuousLinearMap.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left (by positivity)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact det_extract (fun k => X k y) (hx0 y hy) (by omega) (hzero m y hy)

end QS.MagneticTime
