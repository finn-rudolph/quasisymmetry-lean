module

public import QS.Lib.AlgIsotropicEuler
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A logarithmic parameter for the positive spectral quotient. The
coefficient of weight n is a polynomial in the parameter with derivative
D−n. This uses the finite-jet nilpotence in `AlgIsotropicEuler`.
No dimension restriction on the local ring is required. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Fixed.Image

open PowerSeries Module

noncomputable section

variable {A K : Type} [CommRing A] [Algebra ℂ A] {p : Fixed A}
  [Field K] [Algebra ℂ K] [CharZero K]
  (g : Image p K) (h : p.IntegralRates)

def logs (n : ℕ) (x : A) : PowerSeries K :=
  PowerSeries.mk fun k => g.term n ((lower p.D n)^[k] x) / k.factorial

theorem logs_coeff (n k : ℕ) (x : A) :
    PowerSeries.coeff k (g.logs n x) = g.term n ((lower p.D n)^[k] x) / k.factorial :=
  PowerSeries.coeff_mk _ _

theorem logs_zero (n : ℕ) (x : A) : PowerSeries.coeff 0 (g.logs n x) = g.term n x := by
  simp [logs_coeff]

theorem logs_lower (n : ℕ) (x : A) :
    derivative (g.logs n x) = g.logs n (lower p.D n x) := by
  apply PowerSeries.ext
  intro k
  rw [coeff_derivative,logs_coeff,logs_coeff,Function.iterate_succ_apply,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_succ]
  have hk : (k : K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp

def logSlot (n k : ℕ) : A →ₗ[ℂ] K :=
  (k.factorial:K)⁻¹ • ((g.term n).comp (lower p.D n ^ k))

theorem logSlot_eq (n k : ℕ) (x : A) : g.logSlot n k x = PowerSeries.coeff k (g.logs n x) := by
  rw [logs_coeff,logSlot,LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply,
    pow_apply_eq_iterate,div_eq_inv_mul]

theorem logs_add (n : ℕ) (x y : A) :
    g.logs n (x+y) = g.logs n x + g.logs n y := by
  apply PowerSeries.ext
  intro k
  rw [map_add,← g.logSlot_eq,← g.logSlot_eq,← g.logSlot_eq,map_add]

theorem logs_sub (n : ℕ) (x y : A) :
    g.logs n (x-y) = g.logs n x - g.logs n y := by
  apply PowerSeries.ext
  intro k
  rw [map_sub,← g.logSlot_eq,← g.logSlot_eq,← g.logSlot_eq,map_sub]

theorem logs_smul (n : ℕ) (c : ℂ) (x : A) :
    g.logs n (c • x) = C (algebraMap ℂ K c) * g.logs n x := by
  apply PowerSeries.ext
  intro k
  rw [coeff_C_mul,← g.logSlot_eq,← g.logSlot_eq,map_smul,Algebra.smul_def]

theorem logs_deriv (n : ℕ) (x : A) :
    g.logs n (p.D x) = derivative (g.logs n x) + n*g.logs n x := by
  rw [g.logs_lower,lower_apply,g.logs_sub,g.logs_smul,map_natCast,map_natCast,sub_add_cancel]

include h in
theorem logs_mul (n : ℕ) (x y : A) :
    g.logs n (x*y) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, g.logs ij.1 x * g.logs ij.2 y := by
  apply PowerSeries.ext
  intro k
  induction k generalizing x y with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff,map_sum,map_mul]
    simp only [← coeff_zero_eq_constantCoeff,g.logs_zero,g.term_eq h,map_mul,coeff_mul]
  | succ k ih =>
    apply mul_right_cancel₀ (show (k : K)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero k)
    rw [← coeff_derivative,← coeff_derivative,g.logs_lower,lower_apply,
      p.D.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y (p.D x),g.logs_sub,g.logs_add,
      g.logs_smul,map_natCast,map_natCast,map_sub,map_add,ih,ih]
    rw [← map_natCast C n,coeff_C_mul,ih,← coeff_C_mul]
    rw [map_natCast,← map_add,← map_sub,← Finset.sum_add_distrib,Finset.mul_sum,
      ← Finset.sum_sub_distrib,map_sum derivative]
    apply congrArg (PowerSeries.coeff k)
    refine Finset.sum_congr rfl fun ij hij => ?_
    have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [g.logs_deriv,g.logs_deriv,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      ← e,Nat.cast_add]
    ring

include h in
theorem zero_weight (x : A) (k : ℕ) : PowerSeries.coeff (k+1) (g.logs 0 x) = 0 := by
  rw [logs_coeff,Function.iterate_succ_apply',lower_apply,Nat.cast_zero,zero_smul,sub_zero]
  let y := (lower p.D (0:ℂ))^[k] x
  obtain ⟨a,ha⟩ := p.residue y
  have hd := p.stable _ ha
  rw [map_sub,p.D.map_algebraMap,sub_zero] at hd
  change g.coeff (p.D y) 0 / _ = 0
  rw [g.constant h hd,zero_div]

include h in
theorem logs_scalar (c : ℂ) (n : ℕ) :
    g.logs n (algebraMap ℂ A c) = if n = 0 then C (algebraMap ℂ K c) else 0 := by
  have hc : ∀ k : ℕ, (lower p.D n)^[k] (algebraMap ℂ A c) =
      (-(n:ℂ))^k • algebraMap ℂ A c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,map_smul,lower_apply,p.D.map_algebraMap,
        zero_sub,← neg_smul,smul_smul,pow_succ]
  split
  · next hn =>
    subst n
    apply PowerSeries.ext
    intro k
    cases k with
    | zero => rw [g.logs_zero,coeff_C,ite_eq_left rfl]; exact (g.scalar c 0).trans (ite_eq_left rfl)
    | succ k => rw [g.zero_weight h,coeff_C,ite_eq_right (Nat.succ_ne_zero _)]
  · next hn =>
    have h₀ : g.term n (algebraMap ℂ A c) = 0 := (g.scalar c n).trans (ite_eq_right hn)
    apply PowerSeries.ext
    intro k
    rw [logs_coeff,hc,map_smul,h₀,smul_zero,zero_div,map_zero]

include h in
theorem logs_finite (n : ℕ) :
    ∃ b : ℕ, ∀ k ≥ b, ∀ x, g.logSlot n k x = 0 := by
  obtain ⟨b,hb⟩ := g.nil_term h n
  refine ⟨b,fun k hk x => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [g.logSlot_eq,logs_coeff,Function.iterate_add_apply,hb,zero_div]

end
end QS.ParticularAlg.Fast.Branch.Fixed.Image
