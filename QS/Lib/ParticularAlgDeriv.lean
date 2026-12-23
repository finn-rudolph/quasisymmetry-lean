module

public import QS.Lib.ParticularAlgTransfer
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Ring

/-! Algebraic dependence and differentiation inside the complex Laurent series
field. We keep the target of each derivative explicit. In particular, the
rational base field need not be closed under differentiation. -/

@[expose] public section

namespace QS.ParticularAlg

open LaurentSeries TaylorField Polynomial

noncomputable section

abbrev base (k : ℂ⸨X⸩) := IntermediateField.adjoin ℂ {k}
abbrev alg (k : ℂ⸨X⸩) := algebraicClosure (base k) ℂ⸨X⸩

variable {k f : ℂ⸨X⸩}

theorem of_base (h : f ∈ base k) : f ∈ alg k :=
  (alg k).algebraMap_mem (⟨f, h⟩ : base k)

theorem self_mem (k : ℂ⸨X⸩) : k ∈ alg k :=
  of_base (IntermediateField.subset_adjoin ℂ {k} (Set.mem_singleton _))

theorem const_mem (k : ℂ⸨X⸩) (c : ℂ) : algebraMap ℂ ℂ⸨X⸩ c ∈ alg k :=
  of_base ((base k).algebraMap_mem c)

theorem sq_mem (h : f ^ 2 ∈ alg k) : f ∈ alg k :=
  mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (by decide : 0 < 2)
    (mem_algebraicClosure_iff.mp h))

variable {D : Derivation ℂ ℂ⸨X⸩ ℂ⸨X⸩}

theorem deriv_base (hk : D k ∈ alg k) (hf : f ∈ base k) :
    D f ∈ alg k := by
  induction hf using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = k := hx
    exact hk
  | algebraMap c =>
    rw [D.map_algebraMap]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | inv x h hx =>
    rw [D.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem (of_base h)) _)) hx
  | mul x y hx hy ihx ihy =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (of_base hx) ihy) (mul_mem (of_base hy) ihx)

private theorem aeval_alg (hf : f ∈ alg k) (p : (base k)[X]) : aeval f p ∈ alg k := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact (alg k).algebraMap_mem a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n a _ =>
    rw [map_mul, aeval_C, map_pow, aeval_X]
    exact mul_mem ((alg k).algebraMap_mem _) (pow_mem hf _)

/-- Differentiate the coefficients of a polynomial without needing a
derivation whose codomain is the coefficient field. -/
private theorem deriv_aeval_sub (hk : D k ∈ alg k)
    (hf : f ∈ alg k) (p : (base k)[X]) :
    D (aeval f p) -
      aeval f (Polynomial.derivative p) * D f ∈ alg k := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, Polynomial.derivative_C, map_zero, zero_mul, sub_zero]
    exact deriv_base hk a.property
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, add_mul, add_sub_add_comm]
    exact add_mem hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, Polynomial.derivative_mul, derivative_X, mul_one, map_add,
      map_mul (aeval f) _ X, map_mul (aeval f) _ X, aeval_X, D.leibniz, smul_eq_mul, smul_eq_mul]
    convert mul_mem ih hf using 1
    ring

/-- Separability of the minimal polynomial makes the relative algebraic
closure differential once the derivative of the generator lies in it. -/
theorem derivation_mem (hk : D k ∈ alg k) (hf : f ∈ alg k) :
    D f ∈ alg k := by
  let p := minpoly (base k) f
  have h0 : aeval f p = 0 := minpoly.aeval _ _
  have hne : aeval f (Polynomial.derivative p) ≠ 0 :=
    (minpoly.irreducible (mem_algebraicClosure_iff'.mp hf)).separable.aeval_derivative_ne_zero h0
  have h := deriv_aeval_sub hk hf p
  rw [h0, map_zero, zero_sub] at h
  have hd := div_mem (neg_mem h) (aeval_alg hf (Polynomial.derivative p))
  rwa [neg_neg, mul_div_cancel_left₀ _ hne] at hd

/-- Arclength derivative scaled by w⁻¹. Setting w=p−X gives k d/dk. -/
def relative (w : ℂ⸨X⸩) : Derivation ℂ ℂ⸨X⸩ ℂ⸨X⸩ where
  toFun x := LaurentSeries.derivative ℂ x / w
  map_add' x y := by rw [map_add, add_div]
  map_smul' c x := by
    rw [Algebra.smul_def, RingHom.id_apply, LaurentSeries.algebraMap_apply,
      TaylorField.derivative_mul, TaylorField.derivative_C, zero_mul, zero_add, mul_div_assoc]
    exact HahnSeries.single_zero_mul_eq_smul
  map_one_eq_zero' := by
    change LaurentSeries.derivative ℂ 1 / w = 0
    rw [TaylorField.derivative_one, zero_div]
  leibniz' x y := by
    change LaurentSeries.derivative ℂ (x * y) / w =
      x * (LaurentSeries.derivative ℂ y / w) + y * (LaurentSeries.derivative ℂ x / w)
    rw [TaylorField.derivative_mul]
    ring

theorem relative_apply (w f : ℂ⸨X⸩) : relative w f = LaurentSeries.derivative ℂ f / w := rfl

theorem deriv_mem (hk : LaurentSeries.derivative ℂ k ∈ alg k) (hf : f ∈ alg k) :
    LaurentSeries.derivative ℂ f ∈ alg k := by
  have h : relative 1 k ∈ alg k := by simpa [relative_apply] using hk
  simpa [relative_apply] using derivation_mem h hf

end

end QS.ParticularAlg
