module

public import QS.Lib.TaylorFieldLaurent
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Algebraic.Defs
import QS.Lib.ActiveClockFieldTaylor
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Independence of two exponentials and the arclength parameter

In the second witness of `IndependentClockDimension`, the three Laurent series satisfy
`D k = k`, `D ξ = i ξ`, `D x = 1`. A monomial `k^a ξ^b` has eigenvalue
`a + i b` for `D`. Multiplication by a polynomial in `x` keeps it in
the corresponding generalized eigenspace. These spaces are independent.
-/

namespace QS.IndependentExample

open LaurentSeries TaylorField

private noncomputable abbrev D : Module.End ℂ ℂ⸨X⸩ := derivative ℂ

variable {x v k ξ : ℂ⸨X⸩} {μ : ℂ}

/-- For each power of x, applying D − μ lowers the degree by one. -/
private theorem pow_mul_mem (hx : D x = 1) (hv : D v = μ • v) (n : ℕ) :
    x ^ n * v ∈ D.maxGenEigenspace μ := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr hv)
  | succ n ih =>
    have step : (D - μ • 1) (x ^ (n + 1) * v) =
        ((n : ℂ) + 1) • (x ^ n * v) := by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        derivative_mul, derivative_pow, hx, hv]
      simp only [← HahnSeries.C_mul_eq_smul, map_add, map_natCast, map_one]
      ring
    obtain ⟨j, hj⟩ := (D.mem_maxGenEigenspace μ _).mp ih
    refine (D.mem_maxGenEigenspace μ _).mpr ⟨j + 1, ?_⟩
    rw [pow_succ, mul_apply_eq_comp, step, map_smul, hj, smul_zero]

private theorem poly_mul_mem (hx : D x = 1) (hv : D v = μ • v)
    (c : Algebra.adjoin ℂ {x}) : (c : ℂ⸨X⸩) * v ∈ D.maxGenEigenspace μ := by
  obtain ⟨p, hp⟩ := Algebra.adjoin_eq_exists_aeval ℂ x c
  rw [← hp]
  clear hp
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, add_mul]
    exact Submodule.add_mem _ hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial, mul_assoc, ActiveClock.algebraMap_C, HahnSeries.C_mul_eq_smul]
    exact Submodule.smul_mem _ a (pow_mul_mem hx hv n)

private theorem eigen_pow (hv : D v = μ • v) (n : ℕ) :
    D (v ^ n) = ((n : ℂ) * μ) • (v ^ n) := by
  cases n with
  | zero =>
    rw [pow_zero, derivative_one, Nat.cast_zero, zero_mul, ← HahnSeries.C_mul_eq_smul,
      map_zero, zero_mul]
  | succ n =>
    rw [derivative_pow, hv]
    simp only [← HahnSeries.C_mul_eq_smul, map_mul, map_natCast, Nat.cast_succ,
      map_add, map_one]
    ring

private theorem eigen_monomial (hk : D k = k) (hξ : D ξ = Complex.I • ξ)
    (a b : ℕ) : D (k ^ a * ξ ^ b) = ((a : ℂ) + b * Complex.I) • (k ^ a * ξ ^ b) := by
  have hk' : D k = (1 : ℂ) • k := by rw [hk, one_smul]
  rw [derivative_mul, eigen_pow hk', eigen_pow hξ, mul_one]
  simp only [← HahnSeries.C_mul_eq_smul, map_add]
  ring

private theorem weight_injective : Function.Injective
    (fun d : Fin 2 →₀ ℕ => (d 0 : ℂ) + d 1 * Complex.I) := by
  intro d e h
  have h₀ := congrArg Complex.re h
  have h₁ := congrArg Complex.im h
  simp at h₀ h₁
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

/-- Over ℂ[x], different monomials in k and ξ lie in independent spaces. -/
private theorem pair_independent (hx : D x = 1) (hk : D k = k) (hk₀ : k ≠ 0)
    (hξ : D ξ = Complex.I • ξ) (hξ₀ : ξ ≠ 0) :
    AlgebraicIndependent (Algebra.adjoin ℂ {x}) ![k, ξ] := by
  rw [algebraicIndependent_iff]
  intro p hp
  have he (d : Fin 2 →₀ ℕ) :
      (MvPolynomial.aeval ![k, ξ]) (MvPolynomial.monomial d (p.coeff d)) =
        (p.coeff d : ℂ⸨X⸩) * (k ^ d 0 * ξ ^ d 1) := by
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    rfl
  rw [p.as_sum, map_sum] at hp
  simp_rw [he] at hp
  have h := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    (D.independent_maxGenEigenspace.comp weight_injective) p.support
    (fun d => (p.coeff d : ℂ⸨X⸩) * (k ^ d 0 * ξ ^ d 1))
    (fun d _ => poly_mul_mem hx (eigen_monomial hk hξ (d 0) (d 1)) (p.coeff d)) hp
  ext d : 1
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hd
  have hz := h d (MvPolynomial.mem_support_iff.mpr hd)
  have hc : (p.coeff d : ℂ⸨X⸩) ≠ 0 := fun h0 => hd (Subtype.ext h0)
  exact mul_ne_zero hc (mul_ne_zero (pow_ne_zero _ hk₀) (pow_ne_zero _ hξ₀)) hz

private theorem parameter_transcendental (hx : D x = 1) : Transcendental ℂ x := by
  intro h
  have ha := mem_algebraicClosure_iff.mpr h
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ ℂ⸨X⸩),
    IntermediateField.mem_bot] at ha
  obtain ⟨c, hc⟩ := ha
  rw [← hc, ActiveClock.algebraMap_C, derivative_C] at hx
  exact zero_ne_one hx

/-- The two transcendence tests of `IndependentClockDimension`, for Laurent solutions of the
three differential equations. The exponential solutions need no normalization. -/
public theorem transcendental (hx : derivative ℂ x = 1)
    (hk : derivative ℂ k = k) (hk₀ : k ≠ 0)
    (hξ : derivative ℂ ξ = HahnSeries.C Complex.I * ξ) (hξ₀ : ξ ≠ 0) :
    Transcendental (IntermediateField.adjoin ℂ {ξ}) k ∧
    Transcendental (IntermediateField.adjoin ℂ {k, ξ}) x := by
  rw [HahnSeries.C_mul_eq_smul] at hξ
  have h₁ : AlgebraicIndependent ℂ (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr (parameter_transcendental hx)
  have h₂ : AlgebraicIndependent (Algebra.adjoin ℂ (Set.range fun _ : Unit => x)) ![k, ξ] := by
    rw [Set.range_const]
    exact pair_independent hx hk hk₀ hξ hξ₀
  have h := h₁.sumElim h₂
  constructor
  · have ht := h.transcendental_adjoin (i := Sum.inl 0) (s := {Sum.inl 1}) (by simp)
    rw [Set.image_singleton] at ht
    exact IntermediateField.transcendental_adjoin_iff.mpr ht
  · have ht := h.transcendental_adjoin (i := Sum.inr ()) (s := {Sum.inl 0, Sum.inl 1})
      (by simp)
    rw [Set.image_insert_eq, Set.image_singleton] at ht
    exact IntermediateField.transcendental_adjoin_iff.mpr ht

end QS.IndependentExample
